//! Styled instruction rows and lightweight operand tokenization.

use flick_vm::tier1::{DisasmFunction, DisasmInstr};
use ratatui::style::Style;
use ratatui::text::{Line, Span};

use super::render::{Palette, clean, select};

pub(super) fn instruction_line(
    function: &DisasmFunction,
    instr: &DisasmInstr,
    selected: bool,
    palette: Palette,
) -> Line<'static> {
    let index = if function.jump_targets.contains(&instr.pc) {
        '●'
    } else {
        ' '
    };
    let row = if selected { '›' } else { ' ' };
    let mut spans = vec![
        Span::raw(format!("{row}{index}{:04}  ", instr.pc)),
        Span::styled(format!("{:<15}", instr.opcode), palette.opcode(instr)),
    ];
    spans.extend(operands(&instr.operands, palette));
    if instr.opcode == "global"
        && let Some(target) = instr.target_fn
    {
        spans.push(Span::styled(format!("  → f{target}"), palette.amber));
    }
    if let Some(fused) = instr.fused {
        spans.push(Span::styled(format!("  · fused {fused}"), palette.violet));
    }
    if let Some(perceus) = instr.perceus {
        spans.push(Span::styled(format!("  · RC {perceus}"), palette.green));
    }
    if instr.loop_region {
        spans.push(Span::styled("  · native loop", palette.cobalt));
    }
    select(Line::from(spans), selected, palette)
}

fn operands(mut text: &str, palette: Palette) -> Vec<Span<'static>> {
    let mut spans = Vec::new();
    while let Some(first) = text.chars().next() {
        let (width, style) = if matches!(first, '\'' | '"') {
            (quoted_width(text, first), palette.green)
        } else if word_char(first) {
            let width = text.find(|ch: char| !word_char(ch)).unwrap_or(text.len());
            (width, word_style(&text[..width], palette))
        } else {
            (first.len_utf8(), Style::default())
        };
        let (token, rest) = text.split_at(width);
        spans.push(Span::styled(clean(token), style));
        text = rest;
    }
    spans
}

fn word_char(ch: char) -> bool {
    ch.is_alphanumeric() || matches!(ch, '_' | '.' | '-')
}

fn word_style(word: &str, palette: Palette) -> Style {
    if word.strip_prefix('r').is_some_and(digits) {
        palette.cobalt
    } else if word.strip_prefix('f').is_some_and(digits) {
        palette.violet
    } else if word
        .trim_start_matches('-')
        .starts_with(|ch: char| ch.is_ascii_digit())
        || matches!(word, "true" | "false" | "unit")
    {
        palette.amber
    } else {
        Style::default()
    }
}

fn digits(text: &str) -> bool {
    !text.is_empty() && text.bytes().all(|ch| ch.is_ascii_digit())
}

fn quoted_width(text: &str, quote: char) -> usize {
    let mut escape = false;
    for (offset, ch) in text.char_indices().skip(1) {
        if escape {
            escape = false;
        } else if ch == '\\' {
            escape = true;
        } else if ch == quote {
            return offset + ch.len_utf8();
        }
    }
    text.len()
}
