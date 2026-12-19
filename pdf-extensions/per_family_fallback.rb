# frozen_string_literal: true

# Per-family Noto CJK SC fallback router + CJK Kinsoku (避头尾) + fast fragment coalescing
# + fallback-aware Prawn::Table width measurement + convert_table bounds-leak guard
# for Asciidoctor PDF 2.3.x / Prawn 2.4.x.
#
# 1. Per-family fallback & weight preservation:
#    Preserves all original upstream RISC-V Latin fonts (Petrona, Montserrat,
#    JetBrainsMono, cmunbtl) while routing missing Chinese glyphs to the matching
#    Noto CJK SC family and weight (including :bold/:italic inherited from block
#    font context such as table headers, plus custom styles :light and :header_thin).
# 2. CJK Kinsoku (避头尾):
#    Replaces Asciidoctor PDF's naive CjkLineBreakRx so closing punctuation never
#    appears at line starts and opening brackets never orphan at line ends.
# 3. Performance & fragment coalescing:
#    - Zero-width space U+200B (inserted between CJK chars by `scripts=cjk` and
#      stripped by Prawn's Fragment#strip_zero_width_spaces before drawing) is kept
#      in the same font run as its neighboring character instead of switching back
#      to Petrona/Montserrat on every single Han character.
#    - Memoizes (primary_font, style, char) -> resolved_font on @document.
# 4. Fallback-aware Prawn::Table cell width measurement:
#    - Prawn::Table::Cell::Text#styled_width_of uses Prawn::Font#width_of, which
#      runs Arranger#finalize_line without fallback font resolution, causing CJK
#      cells in %autowidth tables (e.g. `tab:priv` header `*值*`) to be measured
#      using Petrona's narrower .notdef glyph and then fail with CannotFit.
#    - Resolving fallback fonts before Arranger#finalize_line and taking max("M", "汉")
#      in styled_width_of_single_character fixes %autowidth column sizing completely.
# 5. Defensive convert_table bounds guard:
#    - Guards against upstream asciidoctor-pdf 2.3.28 leaking centered/right-aligned
#      table bounds padding if CannotFit is ever rescued.

require 'set'
require 'asciidoctor-pdf' unless defined? ::Asciidoctor::PDF

module RiscvZhPerFamilyFallback
  FAMILY_MAP = {
    'body'          => 'NotoSerifCJKsc',
    'headings'      => 'NotoSansCJKsc',
    'sans-serif'    => 'NotoSansCJKsc',
    'code'          => 'NotoSansMonoCJKsc',
    'JetBrainsMono' => 'NotoSansMonoCJKsc',
    'M+ 1mn'        => 'NotoSansMonoCJKsc',
  }.freeze

  STYLE_FAMILY_MAP = {
    ['headings', :light]   => 'NotoSansCJKscLight',
    ['body', :header_thin] => 'NotoSerifCJKscThin',
  }.freeze

  CJK_WIDE_RX = /[\p{Han}\u3000-\u303f\uff00-\uffef]/

  def self.chain_for(primary_family, base_fallbacks, style = nil)
    preferred = (style && STYLE_FAMILY_MAP[[primary_family.to_s, style.to_sym]]) ||
                FAMILY_MAP[primary_family.to_s]
    return base_fallbacks.drop(0) unless preferred

    chain = [preferred]
    base_fallbacks.each do |fb|
      chain << fb unless fb == preferred
    end
    chain
  end

  def self.find_font_for_glyph(doc, char, current_font, current_font_opts, fallback_fonts_to_check, original_font, base_fallbacks, warn_logger = nil)
    return current_font if char == "\u0000"

    opts = current_font_opts
    if (style = opts[:style]) && (fam = doc.font_families[current_font]) && !fam.key?(style)
      opts = opts.merge(style: :normal)
    end
    doc.font(current_font, opts)
    if doc.font.glyph_present?(char)
      current_font
    elsif fallback_fonts_to_check.empty?
      if warn_logger && warn_logger.info? && !doc.scratch? && char != "\u000a"
        fonts_checked = [original_font].concat(chain_for(original_font, base_fallbacks, current_font_opts[:style]))
        missing_chars = doc.instance_variable_defined?(:@missing_chars) ?
          doc.instance_variable_get(:@missing_chars) : doc.instance_variable_set(:@missing_chars, {})
        previous_fonts_checked = (missing_chars[char] ||= [])
        if previous_fonts_checked.empty? && !previous_fonts_checked.include?(fonts_checked)
          warn_logger.warn %(Could not locate the character `#{char}' (#{char.unpack('U*').map { |it| "\\u#{(it.to_s 16).rjust 4, '0'}" }.join}) in the following fonts: #{fonts_checked.join ', '})
          previous_fonts_checked << fonts_checked
        end
      end
      original_font
    else
      find_font_for_glyph(doc, char, fallback_fonts_to_check.shift, current_font_opts, fallback_fonts_to_check, original_font, base_fallbacks, warn_logger)
    end
  end

  def self.resolve_fragment(doc, fragment_hash, base_fallbacks, warn_logger = nil)
    return [fragment_hash] if fragment_hash[:image_obj] || fragment_hash[:text].nil? || fragment_hash[:text].empty?

    original_font = nil
    if fragment_hash[:font]
      fragment_font = fragment_hash[:font]
      # Explicit <font name="..."> resets inherited block style in Prawn Arranger unless :styles is set
      effective_font_styles = Set.new
    else
      fragment_font = original_font = doc.font.family
      effective_font_styles = doc.font_styles.dup
    end

    fragment_font_opts = {}
    if (fragment_font_styles = fragment_hash[:styles])
      effective_font_styles.merge(fragment_font_styles)
      if effective_font_styles.include?(:bold)
        fragment_font_opts[:style] = effective_font_styles.include?(:italic) ? :bold_italic : :bold
      elsif effective_font_styles.include?(:italic)
        fragment_font_opts[:style] = :italic
      end
    elsif !effective_font_styles.empty?
      fragment_font_opts[:style] = doc.resolve_font_style(effective_font_styles)
    elsif original_font && (cur_doc_style = doc.font.options[:style]) && cur_doc_style != :normal
      fragment_font_opts[:style] = cur_doc_style
    end

    cur_style = fragment_font_opts[:style] || (original_font ? doc.font.options[:style] : nil)
    cache = doc.instance_variable_get(:@zh_glyph_font_cache) ||
            doc.instance_variable_set(:@zh_glyph_font_cache, {})
    char_cache = (cache[[fragment_font, cur_style]] ||= {})
    fallback_fonts = nil

    font_glyph_pairs = []
    prev_font = nil
    saved = nil
    begin
      fragment_hash[:text].each_char do |char|
        if char == "\u200b"
          # Invisible break marker (stripped before drawing): keep in same font run as previous char
          font_glyph_pairs << [(prev_font || fragment_font), char]
          next
        end
        resolved = char_cache[char]
        if resolved.nil?
          saved ||= [doc.font.family, doc.font_size, doc.font.options[:style]]
          fallback_fonts ||= chain_for(fragment_font, base_fallbacks, cur_style)
          resolved = find_font_for_glyph(doc, char, fragment_font, fragment_font_opts, fallback_fonts.drop(0), fragment_font, base_fallbacks, warn_logger)
          char_cache[char] = resolved unless char == "\u0000" || doc.scratch?
        end
        prev_font = resolved
        font_glyph_pairs << [resolved, char]
      end
    ensure
      doc.font(saved[0], size: saved[1], style: saved[2]) if saved
    end

    # If leading char was U+200B followed by a fallback run, align it to the next char's font
    if font_glyph_pairs.length >= 2 && font_glyph_pairs[0][1] == "\u200b"
      font_glyph_pairs[0][0] = font_glyph_pairs[1][0]
    end
    font_glyph_pairs.each { |pair| pair[0] = nil if pair[0] == original_font } if original_font

    # Preserve inherited :bold/:italic style on fallback fragments (Prawn Arranger resets to :normal when :font is set)
    extra_styles =
      if original_font
        case cur_style
        when :bold then [:bold]
        when :italic then [:italic]
        when :bold_italic then [:bold, :italic]
        end
      end

    fragments = []
    fragment = nil
    current_font = nil
    font_glyph_pairs.each do |font_name, char|
      if font_name != current_font || fragments.empty?
        current_font = font_name
        fragment = fragment_hash.dup
        fragment[:text] = +char
        if font_name
          fragment[:font] = font_name
          if extra_styles
            if (existing = fragment[:styles])
              fragment[:styles] = existing.is_a?(Set) ? existing.dup.merge(extra_styles) : (existing | extra_styles)
            else
              fragment[:styles] = extra_styles.dup
            end
          end
        end
        fragments << fragment
      else
        fragment[:text] << char
      end
    end
    fragments
  end

  def self.resolve_formatted_fragments(doc, formatted_text, base_fallbacks)
    out = []
    formatted_text.each do |hash|
      out.concat(resolve_fragment(doc, hash, base_fallbacks, nil))
    end
    out
  end
end

Asciidoctor::PDF::Converter.class_eval do
  remove_const :CjkLineBreakRx if const_defined?(:CjkLineBreakRx, false)
  NO_END = '\u3008\u300a\u300c\u300e\u3010\u3014\uff08\uff3b\uff5b\u201c\u2018'
  NO_START = '\u3001\u3002\u3009\u300b\u300d\u300f\u3011\u3015\uff01\uff09\uff0c\uff0e\uff1a\uff1b\uff1f\uff3d\uff5d\u201d\u2019\u00b7\u2026\u2014'
  CjkLineBreakRx = /(?<![#{NO_END}])(?=[\u3000\u30a0-\u30ff\u3040-\u309f\p{Han}#{NO_END}])|(?<=[#{NO_START}])(?![#{NO_START}\s])/
end

# 1. Hook text rendering fallback resolution (Prawn::Text::Formatted::Box)
Prawn::Text::Formatted::Box.prepend(Module.new do
  def analyze_glyphs_for_fallback_font_support(fragment_hash)
    RiscvZhPerFamilyFallback.resolve_fragment(@document, fragment_hash, @fallback_fonts, logger)
  end
end)

# 2. Hook single-character width measurement and defensive convert_table bounds restoration
Asciidoctor::PDF::Converter.prepend(Module.new do
  def rendered_width_of_char(char, opts = {})
    return 0.0 if char == "\u200b"
    unless @fallback_fonts.empty? || font.glyph_present?(char)
      cur_style = opts[:style] || font.options[:style]
      chain = RiscvZhPerFamilyFallback.chain_for(font.family, @fallback_fonts, cur_style)
      chain.each do |fallback_font|
        fb_opts = cur_style ? opts.merge(style: cur_style) : opts
        if (style = fb_opts[:style]) && (fam = font_families[fallback_font]) && !fam.key?(style)
          fb_opts = fb_opts.merge(style: :normal)
        end
        font(fallback_font, fb_opts) do
          return width_of_string(char, opts) if font.glyph_present?(char)
        end
      end
    end
    width_of_string(char, opts)
  end

  def convert_table(node)
    saved_left = bounds.total_left_padding
    saved_right = bounds.total_right_padding
    super
  ensure
    cur_b = bounds
    if (dl = cur_b.total_left_padding - saved_left) != 0
      cur_b.subtract_left_padding(dl)
    end
    if (dr = cur_b.total_right_padding - saved_right) != 0
      cur_b.subtract_right_padding(dr)
    end
  end
end)

# 3. Hook Prawn::Table::Cell::Text width measurement so %autowidth and min_width account for CJK fallback fonts
Prawn::Table::Cell::Text.prepend(Module.new do
  def styled_width_of(text)
    base_fallbacks = @pdf.instance_variable_get(:@fallback_fonts)
    return super if base_fallbacks.nil? || base_fallbacks.empty? || text.nil? || text.empty?

    options = @text_options.reject { |k| k == :style }
    width_of_images = 0.0
    inline_format = @text_options.key?(:inline_format)
    if inline_format && text.include?('<img ')
      placeholder_width = styled_width_of('M')
      text = text.gsub(Prawn::Table::Cell::Text::ImageTagRx) do
        if (pctidx = $1.index('%'))
          if pctidx == $1.length - 1
            next ''
          else
            width_of_images += (($1.slice(pctidx + 1, $1.length)).to_f - placeholder_width)
          end
        else
          width_of_images += ($1.to_f - placeholder_width)
        end
        'M'
      end
    end

    lines =
      if inline_format && (text.include?('<br>') || text.include?("\n"))
        text.split(/<br>|\n/)
      elsif text.include?("\n")
        text.split("\n")
      else
        [text]
      end

    max_w = 0.0
    with_font do
      measure_lines = lambda do
        p_opts = @text_options[:inline_format]
        p_opts = [] unless p_opts.is_a?(Array)
        lines.each do |line|
          line = line.strip if inline_format && lines.length > 1
          next if line.empty?

          frags =
            if inline_format
              @pdf.text_formatter.format(line, *p_opts)
            else
              [{ text: line }]
            end
          resolved = RiscvZhPerFamilyFallback.resolve_formatted_fragments(@pdf, frags, base_fallbacks)
          arranger = Prawn::Text::Formatted::Arranger.new(@pdf, options)
          arranger.consumed = resolved
          arranger.finalize_line
          w = arranger.line_width
          max_w = w if w > max_w
        end
      end

      if (cell_size = options[:size])
        @pdf.font_size(cell_size, &measure_lines)
      else
        measure_lines.call
      end
    end

    total = max_w + width_of_images
    # Tiny safety margin (> FPTolerance) prevents 1-ULP IEEE-754 underflow when
    # asciidoctor-pdf's draw_content passes bounds.width without + FPTolerance.
    total > 0 ? total + 0.05 : 0.0
  end

  def styled_width_of_single_character
    w = styled_width_of('M')
    if @content && RiscvZhPerFamilyFallback::CJK_WIDE_RX.match?(@content)
      cjk_w = styled_width_of("\u6c49")
      w = cjk_w if cjk_w > w
    end
    w
  end
end)
