//! The metrics of the image: frames, peephole fusion, Perceus RC and native
//! regions, with bars where a share says more than a count.

use flick_vm::engine::{DisasmFunction, DisasmStats};
use ratatui::Frame;
use ratatui::layout::Rect;
use ratatui::text::{Line, Span};

use super::model::Model;
use super::view::draw_rows;
use crate::repl::tui::kit::{Palette, pane};
use crate::repl::view::ViewScope;

pub(super) fn metrics(frame: &mut Frame<'_>, area: Rect, model: &mut Model<'_>, palette: Palette) {
    let area = pane(frame, area, "Metrics", true, palette);
    let lines = metric_lines(model, palette);
    let range = model.metrics.viewport(lines.len(), area.height, false);
    let selected = lines
        .into_iter()
        .skip(range.start)
        .take(range.len())
        .collect();
    draw_rows(frame, area, selected, model.metrics.column, "");
}

const BAR: usize = 20;

/// `part` of `whole` as a line of `BAR` cells and a percentage.
fn bar(part: usize, whole: usize, palette: Palette) -> Vec<Span<'static>> {
    let filled = (part * BAR).checked_div(whole).unwrap_or(0).min(BAR);
    let percent = (part * 100).checked_div(whole).unwrap_or(0);
    vec![
        Span::raw("  "),
        Span::styled("━".repeat(filled), palette.violet),
        Span::styled("─".repeat(BAR - filled), palette.dim),
        Span::styled(format!(" {percent:>3}%"), palette.dim),
    ]
}

fn metric_lines(model: &Model<'_>, palette: Palette) -> Vec<Line<'static>> {
    let stats = &model.report().stats;
    let all = model.scope == ViewScope::All;
    let (instructions, fused) = if all {
        (stats.total_instructions, stats.total_fused)
    } else {
        (stats.phrase_instructions, stats.phrase_fused)
    };
    let line = |name, value| Line::raw(format!("  {name:<18} {value}"));
    let gauge = |name, value: String, part, whole| {
        let mut spans = vec![Span::raw(format!("  {name:<18} {value:<20}"))];
        spans.extend(bar(part, whole, palette));
        Line::from(spans)
    };
    let heading = |name| Line::styled(name, palette.violet);
    let (dup, drop, reuse) = ownership_counts(model.report().functions.as_slice(), stats, all);
    vec![
        heading("Frames"),
        line(
            "Functions",
            format!(
                "{} phrase + {} session",
                stats.phrase_functions, stats.session_functions
            ),
        ),
        gauge(
            "Instructions",
            format!("{instructions} of {}", stats.total_instructions),
            instructions,
            stats.total_instructions,
        ),
        line("Register slots", format!("{} max", stats.max_slots)),
        Line::default(),
        heading("Peephole fusion"),
        gauge(
            "Fused instructions",
            format!("{fused} of {}", stats.total_fused),
            fused,
            stats.total_fused,
        ),
        line(
            "Image breakdown",
            format!(
                "compute {} · cmp+branch {} · match {}",
                stats.fused_compute, stats.fused_compare_branch, stats.fused_match,
            ),
        ),
        line(
            "",
            format!(
                "tail {} · cell {} · other {}",
                stats.fused_tail, stats.fused_cell, stats.fused_other
            ),
        ),
        Line::default(),
        heading("Perceus RC"),
        line(
            "Ownership",
            format!("dup {dup} · drop {drop} · reuse {reuse}"),
        ),
        Line::default(),
        heading("Native regions in image"),
        line(
            "Classification",
            format!(
                "candidate {} · loop {} · VM-only {}",
                stats.candidate_functions, stats.loop_candidate_functions, stats.vm_only_functions,
            ),
        ),
    ]
}

fn ownership_counts(
    functions: &[DisasmFunction],
    stats: &DisasmStats,
    all: bool,
) -> (usize, usize, usize) {
    if !all {
        return (
            stats.perceus_dups,
            stats.perceus_drops,
            stats.perceus_reuses,
        );
    }
    functions
        .iter()
        .flat_map(|function| &function.instructions)
        .fold((0, 0, 0), |(dup, drop, reuse), instr| match instr.perceus {
            Some("dup") => (dup + 1, drop, reuse),
            Some("drop") => (dup, drop + 1, reuse),
            Some("reuse") => (dup, drop, reuse + 1),
            _ => (dup, drop, reuse),
        })
}
