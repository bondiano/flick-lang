//! What the selected instruction does, where Enter takes it, and the frame
//! it belongs to.

use ratatui::Frame;
use ratatui::layout::Rect;
use ratatui::text::{Line, Span};
use ratatui::widgets::{Paragraph, Wrap};

use super::instruction::operands;
use super::model::{Model, Target};
use super::view::Areas;
use crate::repl::tui::kit::{Palette, pane};

/// What the instructions of a VM family do.
fn family(name: &str) -> &'static str {
    match name {
        "const" => "Loads a literal, a string, a label or a global.",
        "alu" => "Computes arithmetic, a comparison or a primitive.",
        "mem" => "Ownership: dup, drop, reuse, boxes and arenas.",
        "data" => "Builds or reads a constructor, a record or a dictionary.",
        "cell" => "Reads or writes a variable, a ref or a lazy cell.",
        "call" => "Makes a closure or calls a function.",
        "ctrl" => "Branches, matches, loops, returns or raises.",
        "eff" => "Performs, handles or resumes an effect, a task or a scope.",
        _ => "A VM instruction.",
    }
}

pub(super) fn details(
    frame: &mut Frame<'_>,
    area: Rect,
    model: &Model<'_>,
    palette: Palette,
    areas: &mut Areas,
) {
    let (Some(function), Some(instr)) = (model.function(), model.instruction()) else {
        pane(frame, area, "Details", false, palette);
        return;
    };
    let inner = pane(
        frame,
        area,
        &format!("{:04} {}", instr.pc, instr.opcode),
        false,
        palette,
    );
    let mut lines = vec![
        Line::styled(family(instr.family), palette.dim),
        Line::from(operands(&instr.operands, palette)),
    ];
    let notes = [
        instr.fused.map(|kind| ("fused", kind, palette.violet)),
        instr.perceus.map(|kind| ("RC", kind, palette.green)),
        instr
            .loop_region
            .then_some(("native", "loop", palette.cobalt)),
    ];
    for (label, value, style) in notes.into_iter().flatten() {
        lines.push(Line::from(vec![
            Span::styled(format!("{label} "), palette.dim),
            Span::styled(value, style),
        ]));
    }
    let targets = model.targets();
    if !targets.is_empty() {
        let chosen = model.reference.min(targets.len() - 1);
        lines.push(Line::default());
        lines.push(Line::styled("Enter follows", palette.violet));
        for (idx, target) in targets.iter().enumerate() {
            let kind = match target {
                Target::Function(_) => "function",
                Target::Instruction(_) => "instruction",
            };
            let marker = if idx == chosen { "›" } else { " " };
            lines.push(Line::from(vec![
                Span::styled(format!("{marker} → "), palette.amber),
                Span::styled(target.label(), palette.amber),
                Span::styled(format!("  {kind}"), palette.dim),
            ]));
        }
        if targets.len() > 1 {
            lines.push(Line::styled("[ ] choose", palette.dim));
        }
    }
    let params = (function.params.iter())
        .map(|slot| format!("r{slot}"))
        .collect::<Vec<_>>()
        .join(", ");
    let scope = if function.in_phrase {
        "phrase"
    } else {
        "session"
    };
    lines.extend([
        Line::default(),
        Line::styled(format!("Frame f{}", function.index), palette.violet),
        Line::raw(format!("params ({params}) · {} slots", function.slots)),
        Line::raw(format!("IR #{} · {scope}", function.ir_code)),
        Line::raw(match function.vm_only_reason {
            Some(reason) => format!("{} ({reason})", function.native_region),
            None => function.native_region.to_owned(),
        }),
    ]);
    frame.render_widget(Paragraph::new(lines).wrap(Wrap { trim: false }), inner);
    if !targets.is_empty() {
        let buffer = frame.buffer_mut();
        areas.detail_target = inner.rows().find(|row| {
            buffer
                .cell((row.x, row.y))
                .is_some_and(|cell| cell.symbol() == "›")
        });
    }
}
