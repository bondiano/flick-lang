//! The function, instruction and detail panes of structured bytecode.

use std::fmt::Write as _;

use flick_vm::engine::DisasmFunction;
use ratatui::Frame;
use ratatui::layout::{Constraint, Layout, Rect};
use ratatui::style::Style;
use ratatui::text::{Line, Span};

use super::instruction::instruction_line;
use super::model::{Focus, Model};
use super::mouse::{Action, MouseMap, Pane, visible_offset};
use super::view::{Areas, draw_rows};
use super::view_detail::details;
use crate::repl::tui::kit::{Palette, clean, highlight, pane, scrollbar, select};

/// Narrower than this, one pane shows at a time.
pub(super) const FUNCTION_SPLIT: u16 = 84;
/// From this width, the selected instruction's details stand beside it.
pub(super) const DETAIL_SPLIT: u16 = 120;
const FUNCTION_WIDTH: u16 = 30;
const DETAIL_WIDTH: u16 = 36;

pub(super) fn code(
    frame: &mut Frame<'_>,
    area: Rect,
    model: &mut Model<'_>,
    palette: Palette,
    mouse: &mut MouseMap,
    areas: &mut Areas,
) {
    if area.width < FUNCTION_SPLIT {
        areas.code = area;
        match model.focus {
            Focus::Functions => functions(frame, area, model, palette, mouse, areas),
            Focus::Instructions => instructions(frame, area, model, palette, mouse, areas),
        }
        return;
    }
    let detail = if area.width >= DETAIL_SPLIT {
        DETAIL_WIDTH
    } else {
        0
    };
    let [sidebar, content, aside] = Layout::horizontal([
        Constraint::Length(FUNCTION_WIDTH),
        Constraint::Min(20),
        Constraint::Length(detail),
    ])
    .spacing(1)
    .areas(area);
    functions(frame, sidebar, model, palette, mouse, areas);
    instructions(frame, content, model, palette, mouse, areas);
    areas.code = content;
    if detail > 0 {
        details(frame, aside, model, palette, areas);
        areas.code = content.union(aside);
    }
}

fn functions(
    frame: &mut Frame<'_>,
    area: Rect,
    model: &mut Model<'_>,
    palette: Palette,
    mouse: &mut MouseMap,
    areas: &mut Areas,
) {
    let focused = model.focus == Focus::Functions;
    mouse.click(
        Rect::new(area.x, area.y, area.width, 1),
        Action::Focus(Focus::Functions),
    );
    mouse.scroll(area, Pane::Code(Focus::Functions));
    let inner = pane(frame, area, "Functions", focused, palette);
    let visible = &model.visible;
    let range = model.functions.viewport(visible.len(), inner.height, true);
    let top = range.start;
    let report = &model.view.report;
    let mut chosen = None;
    let lines = inner
        .rows()
        .zip(range)
        .map(|(line_area, row)| {
            mouse.click(line_area, Action::Function(row));
            let item = &report.functions[visible[row]];
            let selected = model.functions.row == row;
            if selected && focused {
                chosen = Some(line_area);
            }
            let marker = if selected { "›" } else { " " };
            let name = item.symbol.as_deref().map_or_else(
                || {
                    if item.in_phrase {
                        "anonymous"
                    } else {
                        "session"
                    }
                },
                short_symbol,
            );
            let style = if item.in_phrase {
                Style::default()
            } else {
                palette.dim
            };
            let mut spans = vec![
                Span::styled(marker, palette.amber),
                Span::styled(format!(" f{:<4} {}", item.index, clean(name)), style),
            ];
            if item.is_entry {
                spans.push(Span::styled("  entry", palette.cobalt));
            } else if item.is_root {
                spans.push(Span::styled("  root", palette.green));
            }
            select(Line::from(spans), selected && focused, palette)
        })
        .collect::<Vec<_>>();
    draw_rows(frame, inner, lines, model.functions.column, "No functions.");
    areas.selected_function = chosen;
    highlight(frame, chosen, palette);
    scrollbar(frame, area, (visible.len(), top, inner.height), palette);
}

fn instructions(
    frame: &mut Frame<'_>,
    area: Rect,
    model: &mut Model<'_>,
    palette: Palette,
    mouse: &mut MouseMap,
    areas: &mut Areas,
) {
    let Some(function) = model.function() else {
        let inner = pane(frame, area, "Instructions", true, palette);
        frame.render_widget(Line::raw("No instructions."), inner);
        return;
    };
    let focused = model.focus == Focus::Instructions;
    mouse.click(
        Rect::new(area.x, area.y, area.width, 1),
        Action::Focus(Focus::Instructions),
    );
    mouse.scroll(area, Pane::Code(Focus::Instructions));
    let name = function.symbol.as_deref().map_or("", short_symbol);
    let title = format!("f{}  {}", function.index, clean(name));
    let inner = pane(frame, area, title.trim_end(), focused, palette);
    let [metadata, body] =
        Layout::vertical([Constraint::Length(1), Constraint::Min(0)]).areas(inner);
    frame.render_widget(
        Line::styled(function_metadata(function), palette.dim),
        metadata,
    );
    let len = function.instructions.len();
    let range = model.instruction.viewport(len, body.height, true);
    let top = range.start;
    let lines = body
        .rows()
        .zip(range)
        .map(|(line_area, row)| {
            let selected = focused && model.instruction.row == row;
            if selected {
                areas.selected = Some(line_area);
            }
            let instruction =
                instruction_line(function, &function.instructions[row], selected, palette);
            mouse.click(
                line_area,
                Action::Instruction {
                    row,
                    reference: None,
                },
            );
            let offset = visible_offset(&instruction.line, model.instruction.column);
            for (index, reference) in instruction.links {
                let start = instruction.line.spans[..index]
                    .iter()
                    .map(Span::width)
                    .sum();
                let end = start + instruction.line.spans[index].width();
                mouse.text(
                    line_area,
                    start..end,
                    offset,
                    Action::Instruction {
                        row,
                        reference: Some(reference),
                    },
                );
            }
            instruction.line
        })
        .collect::<Vec<_>>();
    draw_rows(
        frame,
        body,
        lines,
        model.instruction.column,
        "No instructions.",
    );
    highlight(frame, areas.selected, palette);
    scrollbar(frame, area, (len, top, body.height), palette);
}

fn function_metadata(function: &DisasmFunction) -> String {
    let params = function
        .params
        .iter()
        .map(|slot| format!("r{slot}"))
        .collect::<Vec<_>>();
    let scope = if function.in_phrase {
        "phrase"
    } else {
        "session"
    };
    let mut line = format!(
        "({})  ·  {} slots  ·  IR #{}  ·  {}",
        params.join(","),
        function.slots,
        function.ir_code,
        scope,
    );
    let _ = write!(line, "  ·  {}", function.native_region);
    if let Some(reason) = function.vm_only_reason {
        let _ = write!(line, " ({reason})");
    }
    if function.fused_count > 0 {
        let _ = write!(line, "  ·  {} fused", function.fused_count);
    }
    line
}

pub(super) fn short_symbol(symbol: &str) -> &str {
    if let Some((module, name)) = symbol.rsplit_once('.')
        && module.starts_with("Repl.")
    {
        name
    } else {
        symbol
    }
}
