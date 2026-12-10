//! Styled instruction rows and lightweight operand tokenization.

use flick_vm::engine::{DisasmFunction, DisasmInstr};
use ratatui::style::{Modifier, Style};
use ratatui::text::{Line, Span};

use crate::repl::tui::kit::{Palette, clean, select};

pub(super) struct InstructionLine {
    pub(super) line: Line<'static>,
    pub(super) links: Vec<(usize, usize)>,
}

pub(super) fn instruction_line(
    function: &DisasmFunction,
    instr: &DisasmInstr,
    selected: bool,
    palette: Palette,
) -> InstructionLine {
    let index = if function.jump_targets.contains(&instr.pc) {
        "●"
    } else {
        " "
    };
    let row = if selected { "›" } else { " " };
    let mut row = InstructionLine {
        line: Line::from(vec![
            Span::styled(row, palette.amber),
            Span::styled(index, palette.cobalt),
            Span::styled(format!("{:04}  ", instr.pc), palette.dim),
            Span::styled(format!("{:<15}", instr.opcode), opcode(palette, instr)),
        ]),
        links: Vec::new(),
    };
    render_operands(&mut row, instr, palette);
    let spans = &mut row.line.spans;
    let note = palette.dim;
    if let Some(fused) = instr.fused {
        spans.push(Span::styled("  · fused ", note));
        spans.push(Span::styled(fused, palette.violet));
    }
    if let Some(perceus) = instr.perceus {
        spans.push(Span::styled("  · RC ", note));
        spans.push(Span::styled(perceus, palette.green));
    }
    if instr.loop_region {
        spans.push(Span::styled("  · native loop", palette.cobalt));
    }
    row.line = select(row.line, selected, palette);
    row
}

impl InstructionLine {
    fn link(&mut self, label: &str, reference: usize, style: Style) {
        self.links.push((self.line.spans.len(), reference));
        self.line.spans.push(Span::styled(clean(label), style));
    }
}

fn render_operands(row: &mut InstructionLine, instr: &DisasmInstr, palette: Palette) {
    let link = palette.amber.add_modifier(Modifier::UNDERLINED);
    let text = &instr.operands;
    if instr.opcode == "global"
        && let Some(target) = instr.target_fn
        && let Some((register, symbol)) = text.split_once(", ")
    {
        row.line.spans.extend(operands(register, palette));
        row.line.spans.push(Span::raw(", "));
        row.link(symbol, 0, link);
        row.line.spans.push(Span::raw("  "));
        row.link(&format!("→ f{target}"), 0, link);
    } else if let [then_pc, else_pc] = instr.jumps.as_slice()
        && let Some((before, else_label)) = text.rsplit_once(", else ")
        && let Some((prefix, then_label)) = before.rsplit_once("-> ")
        && then_label == format!("{then_pc:04}")
        && else_label == format!("{else_pc:04}")
    {
        row.line.spans.extend(operands(prefix, palette));
        row.line.spans.push(Span::raw("-> "));
        row.link(then_label, 0, link);
        row.line.spans.push(Span::raw(", else "));
        row.link(else_label, 1, link);
    } else {
        row.line.spans.extend(operands(text, palette));
        if let Some(target) = instr.target_fn {
            let label = format!("f{target}");
            if let Some((index, span)) = row
                .line
                .spans
                .iter_mut()
                .enumerate()
                .find(|(_, span)| span.content == label)
            {
                row.links.push((index, 0));
                span.style = span.style.add_modifier(Modifier::UNDERLINED);
            } else {
                row.line.spans.push(Span::raw("  "));
                row.link(&format!("→ {label}"), 0, link);
            }
        }
        for (reference, pc) in instr.jumps.iter().enumerate() {
            row.line.spans.push(Span::raw("  "));
            row.link(
                &format!("→ {pc:04}"),
                reference + usize::from(instr.target_fn.is_some()),
                link,
            );
        }
    }
}

pub(super) fn operands(mut text: &str, palette: Palette) -> Vec<Span<'static>> {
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

/// Fused instructions, then reuse, then control transfer and effects stand out.
fn opcode(palette: Palette, instr: &DisasmInstr) -> Style {
    if instr.fused.is_some() {
        palette.violet
    } else if instr.perceus == Some("reuse") {
        palette.green
    } else {
        match instr.family {
            "ctrl" | "call" => palette.cobalt,
            "eff" => palette.rose,
            _ => Style::default(),
        }
    }
}
