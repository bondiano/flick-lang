//! Function and instruction panes for structured bytecode.

use std::fmt::Write as _;

use flick_vm::tier1::DisasmFunction;
use ratatui::Frame;
use ratatui::layout::{Constraint, Layout, Rect};
use ratatui::text::{Line, Span};

use super::instruction::instruction_line;
use super::mouse::{Action, MouseMap, Pane, visible_offset};
use super::render::{Palette, clean, draw_rows, pane, select};
use super::state::{Explorer, Focus};

pub(super) const FUNCTION_SPLIT: u16 = 84;
const FUNCTION_WIDTH: u16 = 27;

pub(super) fn code(
    frame: &mut Frame<'_>,
    area: Rect,
    explorer: &mut Explorer<'_>,
    palette: Palette,
    mouse: &mut MouseMap,
) {
    if area.width < FUNCTION_SPLIT {
        match explorer.focus {
            Focus::Functions => functions(frame, area, explorer, palette, mouse),
            Focus::Instructions => instructions(frame, area, explorer, palette, mouse),
        }
        return;
    }
    let [sidebar, _, content] = Layout::horizontal([
        Constraint::Length(FUNCTION_WIDTH),
        Constraint::Length(2),
        Constraint::Min(20),
    ])
    .areas(area);
    functions(frame, sidebar, explorer, palette, mouse);
    instructions(frame, content, explorer, palette, mouse);
}

fn functions(
    frame: &mut Frame<'_>,
    area: Rect,
    explorer: &mut Explorer<'_>,
    palette: Palette,
    mouse: &mut MouseMap,
) {
    let focused = explorer.focus == Focus::Functions;
    mouse.click(
        Rect::new(area.x, area.y, area.width, 1),
        Action::Focus(Focus::Functions),
    );
    mouse.scroll(area, Pane::Code(Focus::Functions));
    let area = pane(frame, area, "Functions", focused, palette);
    let visible = &explorer.visible;
    let range = explorer
        .functions
        .viewport(visible.len(), area.height, true);
    let report = &explorer.view.report;
    let lines = area
        .rows()
        .zip(range)
        .map(|(line_area, row)| {
            mouse.click(line_area, Action::Function(row));
            let item = &report.functions[visible[row]];
            let selected = explorer.functions.row == row;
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
            let entry = if item.is_entry {
                "entry"
            } else if item.is_root {
                "root"
            } else {
                ""
            };
            let line = Line::raw(format!(
                "{marker} f{:<4} {}  {entry}",
                item.index,
                clean(name)
            ));
            select(line, selected && focused, palette)
        })
        .collect::<Vec<_>>();
    draw_rows(
        frame,
        area,
        lines,
        explorer.functions.column,
        "No functions.",
    );
}

fn instructions(
    frame: &mut Frame<'_>,
    area: Rect,
    explorer: &mut Explorer<'_>,
    palette: Palette,
    mouse: &mut MouseMap,
) {
    let Some(function) = explorer.function() else {
        let area = pane(frame, area, "Instructions", true, palette);
        frame.render_widget(Line::raw("No instructions."), area);
        return;
    };
    let focused = explorer.focus == Focus::Instructions;
    mouse.click(
        Rect::new(area.x, area.y, area.width, 1),
        Action::Focus(Focus::Instructions),
    );
    mouse.scroll(area, Pane::Code(Focus::Instructions));
    let name = function.symbol.as_deref().map_or("", short_symbol);
    let title = format!("f{}  {}", function.index, clean(name));
    let area = pane(frame, area, title.trim_end(), focused, palette);
    let [metadata, body] =
        Layout::vertical([Constraint::Length(1), Constraint::Min(0)]).areas(area);
    frame.render_widget(Line::raw(function_metadata(function)), metadata);
    let range = explorer
        .instruction
        .viewport(function.instructions.len(), body.height, true);
    let lines = body
        .rows()
        .zip(range)
        .map(|(line_area, row)| {
            let instruction = instruction_line(
                function,
                &function.instructions[row],
                focused && explorer.instruction.row == row,
                palette,
            );
            mouse.click(
                line_area,
                Action::Instruction {
                    row,
                    reference: None,
                },
            );
            if !instruction.links.is_empty() {
                let offset = visible_offset(&instruction.line, explorer.instruction.column);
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
            }
            instruction.line
        })
        .collect::<Vec<_>>();
    draw_rows(
        frame,
        body,
        lines,
        explorer.instruction.column,
        "No instructions.",
    );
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

fn short_symbol(symbol: &str) -> &str {
    if let Some((module, name)) = symbol.rsplit_once('.')
        && module.starts_with("Repl.")
    {
        name
    } else {
        symbol
    }
}
