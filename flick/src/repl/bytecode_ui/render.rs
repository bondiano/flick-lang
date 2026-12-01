//! Terminal layout and presentation for the bytecode inspector.

use std::fmt::Write as _;

use flick_vm::tier1::{DisasmFunction, DisasmInstr, DisasmStats};
use ratatui::Frame;
use ratatui::layout::{Constraint, Layout, Rect};
use ratatui::style::{Color, Modifier, Style};
use ratatui::text::{Line, Span};
use ratatui::widgets::{Block, Borders, Paragraph};

use super::instruction::instruction_line;
use super::state::{Explorer, Focus, Mode, Pool, Target};
use crate::repl::view::ViewScope;

const FUNCTION_SPLIT: u16 = 84;
const FUNCTION_WIDTH: u16 = 27;

#[derive(Clone, Copy)]
pub(super) struct Palette {
    pub(super) violet: Style,
    pub(super) amber: Style,
    pub(super) cobalt: Style,
    pub(super) green: Style,
    selected: Style,
}

impl Palette {
    fn new(color: bool) -> Self {
        let bold = Style::default().add_modifier(Modifier::BOLD);
        let shade = |r, g, b| {
            if color {
                bold.fg(Color::Rgb(r, g, b))
            } else {
                bold
            }
        };
        Self {
            violet: shade(183, 165, 255),
            amber: shade(255, 194, 14),
            cobalt: shade(91, 157, 255),
            green: shade(53, 201, 134),
            selected: Style::default().add_modifier(Modifier::REVERSED),
        }
    }

    pub(super) fn opcode(self, instr: &DisasmInstr) -> Style {
        if instr.fused.is_some() {
            self.violet
        } else if instr.perceus == Some("reuse") {
            self.green
        } else if matches!(instr.family, "effect" | "async" | "scope" | "control") {
            self.cobalt
        } else {
            Style::default()
        }
    }
}

pub(super) fn draw(frame: &mut Frame<'_>, explorer: &mut Explorer<'_>, color: bool) {
    let area = frame.area();
    let palette = Palette::new(color);
    let footer_height = match area.width {
        0..=36 => 4,
        37..=63 => 3,
        64..=87 => 2,
        _ => 1,
    };
    if area.height < 9 + footer_height {
        frame.render_widget(Line::raw("Bytecode  ·  Resize terminal  ·  q Quit"), area);
        return;
    }
    let [header, summary, body, notice, footer] = Layout::vertical([
        Constraint::Length(1),
        Constraint::Length(2),
        Constraint::Min(1),
        Constraint::Length(1),
        Constraint::Length(footer_height),
    ])
    .areas(area);

    header_line(frame, header, explorer, palette);
    summary_lines(frame, summary, explorer, palette);
    match explorer.mode {
        Mode::Code => code(frame, body, explorer, palette),
        Mode::Text => raw(frame, body, explorer, palette),
        Mode::Metrics => metrics(frame, body, explorer, palette),
        Mode::Pools => pools(frame, body, explorer, palette),
    }
    notice_line(frame, notice, explorer, palette);
    footer_line(frame, footer, explorer, palette);
}

fn header_line(frame: &mut Frame<'_>, area: Rect, explorer: &Explorer<'_>, palette: Palette) {
    let profile = if explorer.view.release {
        "Release"
    } else {
        "Debug"
    };
    let scope = match explorer.scope {
        ViewScope::PhraseOnly => "Phrase",
        ViewScope::All => "All",
    };
    let mode = match explorer.mode {
        Mode::Code => "Inspector",
        Mode::Pools => "Pools",
        Mode::Metrics => "Metrics",
        Mode::Text => "Text",
    };
    let task = if explorer.view.is_task {
        " · Task"
    } else {
        ""
    };
    frame.render_widget(
        Line::from(vec![
            Span::styled("●━━ Bytecode", palette.violet),
            Span::raw("  "),
            Span::styled(profile, palette.amber),
            Span::raw(format!(" · {scope} · {mode}{task}")),
        ]),
        area,
    );
}

fn summary_lines(frame: &mut Frame<'_>, area: Rect, explorer: &Explorer<'_>, palette: Palette) {
    let description = explorer
        .view
        .signature
        .as_deref()
        .unwrap_or(&explorer.view.phrase)
        .lines()
        .next()
        .unwrap_or_default();
    let stats = &explorer.report().stats;
    let shown = match explorer.scope {
        ViewScope::PhraseOnly => stats.phrase_instructions,
        ViewScope::All => stats.total_instructions,
    };
    let counts = format!(
        "{} functions  ·  {shown} instructions",
        explorer.visible.len()
    );
    let counts = if explorer.scope == ViewScope::PhraseOnly && stats.session_functions > 0 {
        format!(
            "{} session hidden  [a Show all]  ·  {counts}",
            stats.session_functions
        )
    } else {
        counts
    };
    frame.render_widget(
        Paragraph::new(vec![
            Line::styled(clean(description), palette.violet),
            Line::raw(counts),
        ]),
        area,
    );
}

fn code(frame: &mut Frame<'_>, area: Rect, explorer: &mut Explorer<'_>, palette: Palette) {
    if area.width < FUNCTION_SPLIT {
        match explorer.focus {
            Focus::Functions => functions(frame, area, explorer, palette),
            Focus::Instructions => instructions(frame, area, explorer, palette),
        }
        return;
    }
    let [sidebar, _, content] = Layout::horizontal([
        Constraint::Length(FUNCTION_WIDTH),
        Constraint::Length(2),
        Constraint::Min(20),
    ])
    .areas(area);
    functions(frame, sidebar, explorer, palette);
    instructions(frame, content, explorer, palette);
}

fn pane(frame: &mut Frame<'_>, area: Rect, title: &str, active: bool, palette: Palette) -> Rect {
    let style = if active {
        palette.violet
    } else {
        Style::default()
    };
    let marker = if active { "●" } else { "○" };
    let title = Line::styled(format!("{marker} {title} "), style);
    let block = Block::default().borders(Borders::TOP).title(title);
    let body = block.inner(area);
    frame.render_widget(block, area);
    body
}

fn functions(frame: &mut Frame<'_>, area: Rect, explorer: &mut Explorer<'_>, palette: Palette) {
    let focused = explorer.focus == Focus::Functions;
    let area = pane(frame, area, "Functions", focused, palette);
    let visible = &explorer.visible;
    let range = explorer
        .functions
        .viewport(visible.len(), area.height, true);
    let report = &explorer.view.report;
    let lines = range
        .map(|row| {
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

fn instructions(frame: &mut Frame<'_>, area: Rect, explorer: &mut Explorer<'_>, palette: Palette) {
    let Some(function) = explorer.function() else {
        let area = pane(frame, area, "Instructions", true, palette);
        frame.render_widget(Line::raw("No instructions."), area);
        return;
    };
    let focused = explorer.focus == Focus::Instructions;
    let name = function.symbol.as_deref().map_or("", short_symbol);
    let title = format!("f{}  {}", function.index, clean(name));
    let area = pane(frame, area, title.trim_end(), focused, palette);
    let [metadata, body] =
        Layout::vertical([Constraint::Length(1), Constraint::Min(0)]).areas(area);
    frame.render_widget(Line::raw(function_metadata(function)), metadata);
    let range = explorer
        .instruction
        .viewport(function.instructions.len(), body.height, true);
    let lines = range
        .map(|row| {
            instruction_line(
                function,
                &function.instructions[row],
                focused && explorer.instruction.row == row,
                palette,
            )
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

fn pools(frame: &mut Frame<'_>, area: Rect, explorer: &mut Explorer<'_>, palette: Palette) {
    let data = &explorer.view.report.pools;
    let pool = explorer.pool();
    let title = format!("VM image pools / {} ({})", pool.label(), pool.len(data));
    let area = pane(frame, area, &title, true, palette);
    let [tabs, body] = Layout::vertical([Constraint::Length(1), Constraint::Min(0)]).areas(area);
    let tabs_line = Pool::ALL
        .into_iter()
        .enumerate()
        .flat_map(|(idx, tab)| {
            let is_active = idx == explorer.pool_tab;
            let style = if is_active {
                palette.amber
            } else {
                Style::default()
            };
            [Span::styled(tab.label(), style), Span::raw("  ")]
        })
        .collect::<Vec<_>>();
    frame.render_widget(Line::from(tabs_line), tabs);
    let range = explorer
        .pool_items
        .viewport(pool.len(data), body.height, true);
    let lines = range
        .map(|index| {
            let selected = index == explorer.pool_items.row;
            let marker = if selected { "›" } else { " " };
            let row = pool.row(data, index);
            select(
                Line::raw(format!("{marker} {}", clean(&row))),
                selected,
                palette,
            )
        })
        .collect::<Vec<_>>();
    draw_rows(
        frame,
        body,
        lines,
        explorer.pool_items.column,
        "Pool is empty.",
    );
}

fn metrics(frame: &mut Frame<'_>, area: Rect, explorer: &mut Explorer<'_>, palette: Palette) {
    let area = pane(frame, area, "Metrics", true, palette);
    let lines = metric_lines(explorer, palette);
    let range = explorer.metrics.viewport(lines.len(), area.height, false);
    let selected = lines
        .into_iter()
        .skip(range.start)
        .take(range.len())
        .collect();
    draw_rows(frame, area, selected, explorer.metrics.column, "");
}

fn metric_lines(explorer: &Explorer<'_>, palette: Palette) -> Vec<Line<'static>> {
    let stats = &explorer.report().stats;
    let all = explorer.scope == ViewScope::All;
    let instructions = if all {
        stats.total_instructions
    } else {
        stats.phrase_instructions
    };
    let fused = if all {
        stats.total_fused
    } else {
        stats.phrase_fused
    };
    let line = |name, value| Line::raw(format!("{name:<18} {value}"));
    let heading = |name| Line::styled(name, palette.violet);
    let (dup, drop, reuse) = ownership_counts(explorer.report().functions.as_slice(), stats, all);
    vec![
        heading("Frames"),
        line(
            "Functions",
            format!(
                "{} phrase + {} session",
                stats.phrase_functions, stats.session_functions
            ),
        ),
        line(
            "Instructions",
            format!("{instructions} of {}", stats.total_instructions),
        ),
        line("Register slots", format!("{} max", stats.max_slots)),
        Line::default(),
        heading("Peephole fusion"),
        line(
            "Fused instructions",
            format!("{fused} of {}", stats.total_fused),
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

fn raw(frame: &mut Frame<'_>, area: Rect, explorer: &mut Explorer<'_>, palette: Palette) {
    let area = pane(frame, area, "Disassembly text", true, palette);
    let text = explorer.raw_text();
    let range = explorer
        .text
        .viewport(text.lines().count(), area.height, false);
    let lines = text
        .lines()
        .skip(range.start)
        .take(range.len())
        .map(|line| Line::raw(clean(line)))
        .collect();
    draw_rows(frame, area, lines, explorer.text.column, "No disassembly.");
}

fn draw_rows(
    frame: &mut Frame<'_>,
    area: Rect,
    lines: Vec<Line<'static>>,
    column: u16,
    empty: &'static str,
) {
    if lines.is_empty() {
        frame.render_widget(Line::raw(empty), area);
        return;
    }
    frame.render_widget(Paragraph::new(lines).scroll((0, column)), area);
}

fn notice_line(frame: &mut Frame<'_>, area: Rect, explorer: &Explorer<'_>, palette: Palette) {
    if let Some(query) = explorer.find.as_deref() {
        frame.render_widget(
            Line::styled(
                format!("Find function /{}▏  Enter", clean(query)),
                palette.amber,
            ),
            area,
        );
        return;
    }
    if let Some(notice) = explorer.notice.as_deref() {
        frame.render_widget(Line::styled(clean(notice), palette.amber), area);
        return;
    }
    let targets = explorer.targets();
    let index = explorer.reference.min(targets.len().saturating_sub(1));
    if let Some(selected) = targets.get(index) {
        let position = index + 1;
        let choices = if targets.len() > 1 {
            format!("  [{position}/{}]  [ ] choose", targets.len())
        } else {
            String::new()
        };
        let kind = match selected {
            Target::Function(_) => "function",
            Target::Instruction(_) => "instruction",
        };
        frame.render_widget(
            Line::styled(
                format!("Enter → {kind} {}{choices}", selected.label()),
                palette.amber,
            ),
            area,
        );
    } else if explorer.focus == Focus::Functions && explorer.mode == Mode::Code {
        frame.render_widget(Line::raw("Enter show instructions"), area);
    } else if explorer.has_history() {
        frame.render_widget(Line::raw("Backspace previous location"), area);
    }
}

fn footer_line(frame: &mut Frame<'_>, area: Rect, explorer: &Explorer<'_>, palette: Palette) {
    let tab = match explorer.mode {
        Mode::Code if area.width < FUNCTION_SPLIT && explorer.focus == Focus::Functions => {
            "Tab instructions"
        }
        Mode::Code if area.width < FUNCTION_SPLIT => "Tab functions",
        Mode::Code => "Tab pane",
        Mode::Pools => "Tab pool",
        Mode::Text | Mode::Metrics => "Tab code",
    };
    let lines = match area.height {
        0 | 1 => vec![Line::raw(format!(
            "{tab}  ↑↓  / Find  a Scope  r Profile  t Text  p Pools  m Metrics  e Edit  q Quit"
        ))],
        2 => vec![
            Line::raw(format!(
                "{tab}  ↑↓ move  ←→ pan  / Find  n next  Backspace back"
            )),
            Line::raw("a Scope  r Profile  t Text  p Pools  m Metrics  e Edit  q Quit"),
        ],
        3 => vec![
            Line::raw(format!("{tab}  ↑↓ move  ←→ pan  / Find")),
            Line::raw("a Scope  r Profile  t Text  p Pools"),
            Line::raw("m Metrics  e Edit  q Quit"),
        ],
        _ => vec![
            Line::raw(format!("{tab}  ↑↓  ←→  / Find")),
            Line::raw("a Scope  r Profile"),
            Line::raw("t Text  p Pools  m Metrics"),
            Line::raw("e Edit  q Quit"),
        ],
    };
    frame.render_widget(Paragraph::new(lines).style(palette.cobalt), area);
}

pub(super) fn select(line: Line<'_>, active: bool, palette: Palette) -> Line<'_> {
    if active {
        line.style(palette.selected)
    } else {
        line
    }
}

pub(super) fn clean(text: &str) -> String {
    text.chars()
        .map(|ch| match ch {
            '\t' | '\r' | '\n' => ' ',
            ch if ch.is_control() => '�',
            ch => ch,
        })
        .collect()
}
