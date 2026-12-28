//! Terminal Markdown renderer for `:doc` output within a target column width.
//!
//! Renders headings, paragraphs, bullet/numbered lists, inline code/emphasis,
//! and fenced code blocks (syntax-highlighted with Flick's lexer when ANSI
//! color is enabled). Emits zero ANSI escape codes when `options.color` is
//! `false`.

use std::fmt::Write as _;
use std::mem;

use super::value::PrintOptions;
use crate::source::FileId;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::lexer::lex;

const ANSI_RESET: &str = "\x1b[0m";
const ANSI_BOLD: &str = "\x1b[1m";
const ANSI_ITALIC: &str = "\x1b[3m";
const ANSI_DIM: &str = "\x1b[2m";
const ANSI_HEADING: &str = "\x1b[1;36m";
const ANSI_INLINE_CODE: &str = "\x1b[33m";
const ANSI_KEYWORD: &str = "\x1b[1;35m";
const ANSI_STRING: &str = "\x1b[32m";
const ANSI_NUMBER: &str = "\x1b[33m";
const ANSI_CONSTRUCTOR: &str = "\x1b[36m";
const ANSI_COMMENT: &str = "\x1b[2m";

/// Renders Markdown doc comment text for terminal display within
/// `options.width` columns, emitting ANSI styling only when `options.color` is
/// `true`.
#[must_use]
pub fn render_doc_markdown(markdown: &str, options: &PrintOptions) -> String {
    let width = options.width.max(20);
    let color = options.color;
    let mut blocks = Vec::new();
    let mut lines = markdown.lines().peekable();

    while let Some(line) = lines.next() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }

        // Fenced code block: ```lang ... ```
        if let Some(rest) = trimmed.strip_prefix("```") {
            let lang = rest.trim().to_ascii_lowercase();
            let mut code_lines = Vec::new();
            for next in lines.by_ref() {
                if next.trim_start().starts_with("```") {
                    break;
                }
                code_lines.push(next);
            }
            blocks.push(render_code_block(&code_lines, &lang, color));
            continue;
        }

        // Heading: # / ## / ### ...
        if let Some((level, title)) = parse_heading(trimmed) {
            blocks.push(render_heading(level, title, width, color));
            continue;
        }

        // Bullet or ordered list block.
        if parse_list_item(trimmed).is_some() {
            let mut items = Vec::new();
            let mut first = Some(trimmed);
            while let Some(item_line) = first.take().or_else(|| {
                lines
                    .peek()
                    .copied()
                    .filter(|l| parse_list_item(l.trim()).is_some())
                    .and_then(|_| lines.next().map(str::trim))
            }) {
                if let Some((marker, mut body)) = parse_list_item(item_line) {
                    let mut text = body.to_owned();
                    while let Some(cont) = lines.peek().copied() {
                        let cont_trim = cont.trim();
                        if cont_trim.is_empty()
                            || cont_trim.starts_with("```")
                            || parse_heading(cont_trim).is_some()
                            || parse_list_item(cont_trim).is_some()
                        {
                            break;
                        }
                        let _ = lines.next();
                        if !text.is_empty() {
                            text.push(' ');
                        }
                        body = cont_trim;
                        text.push_str(body);
                    }
                    let indent = " ".repeat(marker.len() + 3);
                    let prefix = format!("  {marker} ");
                    items.push(wrap_inline(&text, width, &prefix, &indent, color));
                }
            }
            blocks.push(items.join("\n"));
            continue;
        }

        // Regular paragraph: join consecutive plain lines.
        let mut para = trimmed.to_owned();
        while let Some(next) = lines.peek().copied() {
            let next_trim = next.trim();
            if next_trim.is_empty()
                || next_trim.starts_with("```")
                || parse_heading(next_trim).is_some()
                || parse_list_item(next_trim).is_some()
            {
                break;
            }
            let _ = lines.next();
            para.push(' ');
            para.push_str(next_trim);
        }
        blocks.push(wrap_inline(&para, width, "", "", color));
    }

    blocks.join("\n\n")
}

fn parse_heading(line: &str) -> Option<(usize, &str)> {
    let hashes = line.bytes().take_while(|&b| b == b'#').count();
    if hashes == 0 || hashes > 6 {
        return None;
    }
    let rest = line[hashes..].strip_prefix(' ')?;
    Some((hashes, rest.trim()))
}

fn parse_list_item(line: &str) -> Option<(String, &str)> {
    if let Some(rest) = line.strip_prefix("- ").or_else(|| line.strip_prefix("* ")) {
        return Some(("-".to_owned(), rest.trim()));
    }
    let digits = line.bytes().take_while(u8::is_ascii_digit).count();
    if digits > 0
        && let Some(rest) = line[digits..].strip_prefix(". ")
    {
        return Some((format!("{}.", &line[..digits]), rest.trim()));
    }
    None
}

fn render_heading(level: usize, title: &str, width: usize, color: bool) -> String {
    let wrapped = wrap_inline(title, width, "", "", false);
    if color {
        let mut out = String::new();
        for (idx, line) in wrapped.lines().enumerate() {
            if idx > 0 {
                out.push('\n');
            }
            let _ = write!(out, "{ANSI_HEADING}{line}{ANSI_RESET}");
        }
        out
    } else if level <= 2 {
        let rule_len = wrapped
            .lines()
            .map(|l| l.chars().count())
            .max()
            .unwrap_or(0)
            .min(width);
        let ch = if level == 1 { '=' } else { '-' };
        format!("{wrapped}\n{}", ch.to_string().repeat(rule_len))
    } else {
        format!("{} {wrapped}", "#".repeat(level))
    }
}

fn render_code_block(lines: &[&str], lang: &str, color: bool) -> String {
    let is_flick = lang.is_empty() || lang == "flick" || lang == "fl";
    let mut out = String::new();
    for (idx, line) in lines.iter().enumerate() {
        if idx > 0 {
            out.push('\n');
        }
        out.push_str("  ");
        if color && is_flick {
            out.push_str(&highlight_flick_line(line));
        } else if color {
            let _ = write!(out, "{ANSI_DIM}{line}{ANSI_RESET}");
        } else {
            out.push_str(line);
        }
    }
    out
}

fn highlight_flick_line(line: &str) -> String {
    let (tokens, _) = lex(line, FileId::new(0));
    let mut out = String::with_capacity(line.len() + 32);
    let mut cursor = 0usize;
    for tok in tokens {
        if tok.kind == K::Eof {
            break;
        }
        let start = tok.start as usize;
        let end = tok.end as usize;
        if start > cursor && start <= line.len() {
            out.push_str(&line[cursor..start]);
        }
        if end > line.len() || start > end {
            continue;
        }
        let slice = &line[start..end];
        let style = token_ansi(tok.kind);
        if let Some(code) = style {
            let _ = write!(out, "{code}{slice}{ANSI_RESET}");
        } else {
            out.push_str(slice);
        }
        cursor = end;
    }
    if cursor < line.len() {
        out.push_str(&line[cursor..]);
    }
    out
}

fn token_ansi(kind: K) -> Option<&'static str> {
    if kind.is_keyword() || kind == K::Backslash {
        return Some(ANSI_KEYWORD);
    }
    match kind {
        K::String | K::StringStart | K::StringMid | K::StringEnd => Some(ANSI_STRING),
        K::Number | K::BigInt => Some(ANSI_NUMBER),
        K::Con => Some(ANSI_CONSTRUCTOR),
        K::LineComment | K::DocComment | K::BlockComment => Some(ANSI_COMMENT),
        _ => None,
    }
}

#[derive(Debug, Clone)]
struct StyledWord {
    plain_len: usize,
    rendered: String,
}

fn wrap_inline(
    text: &str,
    width: usize,
    first_prefix: &str,
    cont_prefix: &str,
    color: bool,
) -> String {
    let words = tokenize_inline(text, color);
    let mut out = String::new();
    let mut current_prefix = first_prefix;
    let mut col = 0usize;

    for word in words {
        if col == 0 {
            out.push_str(current_prefix);
            col = current_prefix.chars().count();
            out.push_str(&word.rendered);
            col += word.plain_len;
            current_prefix = cont_prefix;
        } else if col + 1 + word.plain_len <= width {
            out.push(' ');
            out.push_str(&word.rendered);
            col += 1 + word.plain_len;
        } else {
            out.push('\n');
            out.push_str(current_prefix);
            col = current_prefix.chars().count();
            out.push_str(&word.rendered);
            col += word.plain_len;
        }
    }
    if out.is_empty() && !first_prefix.is_empty() {
        out.push_str(first_prefix.trim_end());
    }
    out
}

fn tokenize_inline(text: &str, color: bool) -> Vec<StyledWord> {
    let mut words = Vec::new();
    let mut cur_plain = 0usize;
    let mut cur_rendered = String::new();
    let bytes = text.as_bytes();
    let mut i = 0usize;

    let flush = |words: &mut Vec<StyledWord>, plain: &mut usize, rendered: &mut String| {
        if *plain > 0 {
            words.push(StyledWord {
                plain_len: *plain,
                rendered: mem::take(rendered),
            });
            *plain = 0;
        }
    };

    while i < bytes.len() {
        let rest = &text[i..];

        // Whitespace separates wrappable words.
        if let Some(ch) = rest.chars().next()
            && ch.is_whitespace()
        {
            flush(&mut words, &mut cur_plain, &mut cur_rendered);
            i += ch.len_utf8();
            continue;
        }

        // Inline code span: `...`
        if let Some(after_tick) = rest.strip_prefix('`')
            && let Some(end_rel) = after_tick.find('`')
        {
            let code = &after_tick[..end_rel];
            if color {
                let _ = write!(cur_rendered, "{ANSI_INLINE_CODE}{code}{ANSI_RESET}");
                cur_plain += code.chars().count();
            } else {
                let _ = write!(cur_rendered, "`{code}`");
                cur_plain += code.chars().count() + 2;
            }
            i += 1 + end_rel + 1;
            continue;
        }

        // Markdown link: [label](url)
        if let Some(after_open) = rest.strip_prefix('[')
            && let Some(close_bracket) = after_open.find("](")
            && let Some(close_paren) = after_open[close_bracket + 2..].find(')')
        {
            let label = &after_open[..close_bracket];
            cur_rendered.push_str(label);
            cur_plain += label.chars().count();
            i += 1 + close_bracket + 2 + close_paren + 1;
            continue;
        }

        // Bold: **text**
        if let Some(after_stars) = rest.strip_prefix("**")
            && let Some(end_rel) = after_stars.find("**")
            && end_rel > 0
        {
            let inner = &after_stars[..end_rel];
            push_styled_words(
                inner,
                ANSI_BOLD,
                color,
                &mut words,
                &mut cur_plain,
                &mut cur_rendered,
            );
            i += 2 + end_rel + 2;
            continue;
        }

        // Italic: *text*
        if let Some(after_star) = rest.strip_prefix('*')
            && !after_star.starts_with('*')
            && !after_star.starts_with(' ')
            && let Some(end_rel) = after_star.find('*')
            && end_rel > 0
        {
            let inner = &after_star[..end_rel];
            push_styled_words(
                inner,
                ANSI_ITALIC,
                color,
                &mut words,
                &mut cur_plain,
                &mut cur_rendered,
            );
            i += 1 + end_rel + 1;
            continue;
        }

        if let Some(ch) = rest.chars().next() {
            cur_rendered.push(ch);
            cur_plain += 1;
            i += ch.len_utf8();
        }
    }

    flush(&mut words, &mut cur_plain, &mut cur_rendered);
    words
}

fn push_styled_words(
    inner: &str,
    ansi: &str,
    color: bool,
    words: &mut Vec<StyledWord>,
    cur_plain: &mut usize,
    cur_rendered: &mut String,
) {
    let mut parts = inner.split_whitespace();
    if let Some(first) = parts.next() {
        if color {
            let _ = write!(cur_rendered, "{ansi}{first}{ANSI_RESET}");
        } else {
            cur_rendered.push_str(first);
        }
        *cur_plain += first.chars().count();
        for piece in parts {
            words.push(StyledWord {
                plain_len: *cur_plain,
                rendered: mem::take(cur_rendered),
            });
            *cur_plain = piece.chars().count();
            if color {
                let _ = write!(cur_rendered, "{ansi}{piece}{ANSI_RESET}");
            } else {
                cur_rendered.push_str(piece);
            }
        }
    }
}
