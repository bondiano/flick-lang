//! The bytecode inspector's frame: a function of the model alone, which
//! also records where the mouse can act and where transitions play.

use flick_vm::tier1::DisasmInstr;
use ratatui::Frame;
use ratatui::layout::{Constraint, Layout, Rect};
use ratatui::style::{Color, Modifier, Style};
use ratatui::text::{Line, Span};
use ratatui::widgets::{Block, BorderType, Padding, Paragraph};

use super::model::{Focus, Mode, Model, Pool, Target};
use super::mouse::{Action, MouseMap, Pane};
use super::view_code::{FUNCTION_SPLIT, code};
use super::view_metrics::metrics;
use crate::repl::view::ViewScope;

pub(super) const AMBER: Color = Color::Rgb(255, 194, 14);
const VIOLET: Color = Color::Rgb(183, 165, 255);
const COBALT: Color = Color::Rgb(91, 157, 255);
const GREEN: Color = Color::Rgb(53, 201, 134);
const ROSE: Color = Color::Rgb(255, 121, 168);
// a selected row brings its own background and text, readable on light and dark themes
const SELECTED_BG: Color = Color::Rgb(58, 50, 96);
const SELECTED_FG: Color = Color::Rgb(242, 238, 255);

#[derive(Clone, Copy)]
pub(super) struct Palette {
    pub(super) violet: Style,
    pub(super) amber: Style,
    pub(super) cobalt: Style,
    pub(super) green: Style,
    pub(super) rose: Style,
    pub(super) dim: Style,
    selected: Style,
    /// What a selected row's cells beyond its text get.
    row: Style,
}

impl Palette {
    pub(super) fn new(color: bool) -> Self {
        let bold = Style::default().add_modifier(Modifier::BOLD);
        let shade = |color_of| if color { bold.fg(color_of) } else { bold };
        Self {
            violet: shade(VIOLET),
            amber: shade(AMBER),
            cobalt: shade(COBALT),
            green: shade(GREEN),
            rose: shade(ROSE),
            dim: Style::default().add_modifier(Modifier::DIM),
            selected: if color {
                Style::default().bg(SELECTED_BG).fg(SELECTED_FG)
            } else {
                Style::default().add_modifier(Modifier::REVERSED)
            },
            row: if color {
                Style::default().bg(SELECTED_BG)
            } else {
                Style::default().add_modifier(Modifier::REVERSED)
            },
        }
    }

    /// Fused instructions, then reuse, then control transfer and effects stand out.
    pub(super) fn opcode(self, instr: &DisasmInstr) -> Style {
        if instr.fused.is_some() {
            self.violet
        } else if instr.perceus == Some("reuse") {
            self.green
        } else {
            match instr.family {
                "ctrl" | "call" => self.cobalt,
                "eff" => self.rose,
                _ => Style::default(),
            }
        }
    }
}

/// Where the last frame put what transitions animate.
#[derive(Debug, Clone, Copy, Default)]
pub(super) struct Areas {
    pub(super) body: Rect,
    /// The instructions of the selected function and their details.
    pub(super) code: Rect,
    /// The selected instruction's row, when the instructions have focus.
    pub(super) selected: Option<Rect>,
    pub(super) notice: Rect,
}

pub(super) struct Drawn {
    pub(super) mouse: MouseMap,
    pub(super) areas: Areas,
}

pub(super) fn draw(frame: &mut Frame<'_>, model: &mut Model<'_>, color: bool) -> Drawn {
    let mut mouse = MouseMap::default();
    let mut areas = Areas::default();
    let area = frame.area();
    let palette = Palette::new(color);
    let footer_height = match area.width {
        0..=36 => 4,
        37..=63 => 3,
        64..=87 => 2,
        _ => 1,
    };
    if area.height < 10 + footer_height {
        frame.render_widget(Line::raw("Bytecode  ·  Resize terminal  ·  q Quit"), area);
        return Drawn { mouse, areas };
    }
    let [header, summary, body, notice, footer] = Layout::vertical([
        Constraint::Length(1),
        Constraint::Length(2),
        Constraint::Min(1),
        Constraint::Length(1),
        Constraint::Length(footer_height),
    ])
    .areas(area);
    areas.body = body;
    areas.notice = notice;

    header_line(frame, header, model, palette, &mut mouse);
    summary_lines(frame, summary, model, palette, &mut mouse);
    match model.mode {
        Mode::Code => code(frame, body, model, palette, &mut mouse, &mut areas),
        Mode::Text => {
            mouse.scroll(body, Pane::Text);
            raw(frame, body, model, palette);
        }
        Mode::Metrics => {
            mouse.scroll(body, Pane::Metrics);
            metrics(frame, body, model, palette);
        }
        Mode::Pools => {
            mouse.scroll(body, Pane::Pools);
            pools(frame, body, model, palette);
        }
    }
    notice_line(frame, notice, model, palette);
    footer_lines(frame, footer, model, palette, &mut mouse);
    Drawn { mouse, areas }
}

fn header_line(
    frame: &mut Frame<'_>,
    area: Rect,
    model: &Model<'_>,
    palette: Palette,
    mouse: &mut MouseMap,
) {
    let mut spans = vec![Span::styled("◆ Bytecode", palette.violet), Span::raw("  ")];
    let width = |spans: &[Span<'_>]| spans.iter().map(Span::width).sum::<usize>();
    if area.width >= 72 {
        for (idx, mode) in Mode::ALL.into_iter().enumerate() {
            if idx > 0 {
                spans.push(Span::styled(" │ ", palette.dim));
            }
            let start = width(&spans);
            mouse.text(
                area,
                start..start + mode.label().len(),
                0,
                Action::Mode(mode),
            );
            let style = if mode == model.mode {
                palette.amber.add_modifier(Modifier::UNDERLINED)
            } else {
                palette.dim
            };
            spans.push(Span::styled(mode.label(), style));
        }
    } else {
        spans.push(Span::styled(model.mode.label(), palette.amber));
    }
    let profile = if model.view.release {
        "Release"
    } else {
        "Debug"
    };
    let scope = match model.scope {
        ViewScope::PhraseOnly => "Phrase",
        ViewScope::All => "All",
    };
    let mut chips = vec![
        Span::styled(profile, palette.amber),
        Span::styled(" · ", palette.dim),
        Span::raw(scope),
    ];
    if model.view.is_task {
        chips.extend([
            Span::styled(" · ", palette.dim),
            Span::styled("Task", palette.cobalt),
        ]);
    }
    let room = usize::from(area.width).saturating_sub(width(&spans));
    frame.render_widget(Line::from(spans), area);
    if width(&chips) + 2 <= room {
        frame.render_widget(Line::from(chips).right_aligned(), area);
    }
}

fn summary_lines(
    frame: &mut Frame<'_>,
    area: Rect,
    model: &Model<'_>,
    palette: Palette,
    mouse: &mut MouseMap,
) {
    let description = (model.view.signature.as_deref())
        .unwrap_or(&model.view.phrase)
        .lines()
        .next()
        .unwrap_or_default();
    let stats = &model.report().stats;
    let shown = match model.scope {
        ViewScope::PhraseOnly => stats.phrase_instructions,
        ViewScope::All => stats.total_instructions,
    };
    let counts = format!("{} functions  ·  {shown} instructions", model.visible.len());
    let counts = if stats.session_functions > 0 {
        let (button, details) = match model.scope {
            ViewScope::PhraseOnly => (
                "[a Show all]",
                format!("{} session hidden  ·  {counts}", stats.session_functions),
            ),
            ViewScope::All => ("[a Phrase only]", counts),
        };
        let row = Rect::new(area.x, area.y + 1, area.width, 1);
        mouse.text(row, 0..button.len(), 0, Action::Scope);
        Line::from(vec![
            Span::styled(button, palette.amber.add_modifier(Modifier::UNDERLINED)),
            Span::styled(format!("  {details}"), palette.dim),
        ])
    } else {
        Line::styled(counts, palette.dim)
    };
    frame.render_widget(
        Paragraph::new(vec![
            Line::styled(clean(description), palette.violet),
            counts,
        ]),
        area,
    );
}

/// A rounded pane, bright when it has focus; gives the area inside it.
pub(super) fn pane(
    frame: &mut Frame<'_>,
    area: Rect,
    title: &str,
    active: bool,
    palette: Palette,
) -> Rect {
    let (border, title_style) = if active {
        (palette.violet, palette.violet)
    } else {
        (palette.dim, Style::default())
    };
    let block = Block::bordered()
        .border_type(BorderType::Rounded)
        .border_style(border)
        .padding(Padding::horizontal(1))
        .title(Line::styled(format!(" {title} "), title_style));
    let body = block.inner(area);
    frame.render_widget(block, area);
    body
}

fn pools(frame: &mut Frame<'_>, area: Rect, model: &mut Model<'_>, palette: Palette) {
    let data = &model.view.report.pools;
    let pool = model.pool();
    let title = format!("VM image pools / {} ({})", pool.label(), pool.len(data));
    let area = pane(frame, area, &title, true, palette);
    let [tabs, body] = Layout::vertical([Constraint::Length(1), Constraint::Min(0)]).areas(area);
    let tabs_line = Pool::ALL
        .into_iter()
        .enumerate()
        .flat_map(|(idx, tab)| {
            let style = if idx == model.pool_tab {
                palette.amber
            } else {
                palette.dim
            };
            [Span::styled(tab.label(), style), Span::raw("  ")]
        })
        .collect::<Vec<_>>();
    frame.render_widget(Line::from(tabs_line), tabs);
    let range = model.pool_items.viewport(pool.len(data), body.height, true);
    let mut chosen = None;
    let lines = body
        .rows()
        .zip(range)
        .map(|(line_area, index)| {
            let selected = index == model.pool_items.row;
            if selected {
                chosen = Some(line_area);
            }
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
        model.pool_items.column,
        "Pool is empty.",
    );
    highlight(frame, chosen, palette);
}

fn raw(frame: &mut Frame<'_>, area: Rect, model: &mut Model<'_>, palette: Palette) {
    let area = pane(frame, area, "Disassembly text", true, palette);
    let text = model.raw_text();
    let range = model
        .text
        .viewport(text.lines().count(), area.height, false);
    let lines = text
        .lines()
        .skip(range.start)
        .take(range.len())
        .map(|line| Line::raw(clean(line)))
        .collect();
    draw_rows(frame, area, lines, model.text.column, "No disassembly.");
}

pub(super) fn draw_rows(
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

fn notice_line(frame: &mut Frame<'_>, area: Rect, model: &Model<'_>, palette: Palette) {
    if let Some(query) = model.find.as_deref() {
        frame.render_widget(
            Line::styled(
                format!("Find function /{}▏  Enter", clean(query)),
                palette.amber,
            ),
            area,
        );
        return;
    }
    if let Some(notice) = model.notice.as_deref() {
        frame.render_widget(Line::styled(clean(notice), palette.amber), area);
        return;
    }
    let targets = model.targets();
    let index = model.reference.min(targets.len().saturating_sub(1));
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
            Line::from(vec![
                Span::styled("Enter", palette.amber),
                Span::raw(format!(" → {kind} {}", selected.label())),
                Span::styled(choices, palette.dim),
            ]),
            area,
        );
    } else if model.focus == Focus::Functions && model.mode == Mode::Code {
        frame.render_widget(Line::styled("Enter show instructions", palette.dim), area);
    } else if model.has_history() {
        frame.render_widget(
            Line::styled("Backspace previous location", palette.dim),
            area,
        );
    }
}

fn footer_lines(
    frame: &mut Frame<'_>,
    area: Rect,
    model: &Model<'_>,
    palette: Palette,
    mouse: &mut MouseMap,
) {
    let narrow = area.width < FUNCTION_SPLIT;
    let tab = match model.mode {
        Mode::Code if narrow && model.focus == Focus::Functions => "Tab instructions",
        Mode::Code if narrow => "Tab functions",
        Mode::Code => "Tab pane",
        Mode::Pools => "Tab pool",
        Mode::Text | Mode::Metrics => "Tab code",
    };
    let mut tab_chip = chips(tab, palette);
    if model.mode == Mode::Code && narrow {
        let focus = match model.focus {
            Focus::Functions => Focus::Instructions,
            Focus::Instructions => Focus::Functions,
        };
        mouse.text(area, 0..tab.len(), 0, Action::Focus(focus));
        for span in &mut tab_chip {
            span.style = span.style.add_modifier(Modifier::UNDERLINED);
        }
    }
    let first = |rest: &str| {
        let mut spans = tab_chip.clone();
        spans.push(Span::raw("  "));
        spans.extend(chips(rest, palette));
        Line::from(spans)
    };
    let line = |text: &str| Line::from(chips(text, palette));
    let lines = match area.height {
        0 | 1 => vec![first(
            "↑↓  / Find  a Scope  r Profile  t Text  p Pools  m Metrics  e Edit  q Quit",
        )],
        2 => vec![
            first("↑↓ move  ←→ pan  / Find  n next  Backspace back"),
            line("a Scope  r Profile  t Text  p Pools  m Metrics  e Edit  q Quit"),
        ],
        3 => vec![
            first("↑↓ move  ←→ pan  / Find"),
            line("a Scope  r Profile  t Text  p Pools"),
            line("m Metrics  e Edit  q Quit"),
        ],
        _ => vec![
            first("↑↓  ←→  / Find"),
            line("a Scope  r Profile"),
            line("t Text  p Pools  m Metrics"),
            line("e Edit  q Quit"),
        ],
    };
    frame.render_widget(Paragraph::new(lines), area);
}

/// Key hints `key label` separated by two spaces: the key bright, the label dim.
fn chips(text: &str, palette: Palette) -> Vec<Span<'static>> {
    let mut spans = Vec::new();
    for (idx, hint) in text.split("  ").filter(|hint| !hint.is_empty()).enumerate() {
        if idx > 0 {
            spans.push(Span::raw("  "));
        }
        let (key, label) = hint.split_once(' ').unwrap_or((hint, ""));
        spans.push(Span::styled(key.to_owned(), palette.amber));
        if !label.is_empty() {
            spans.push(Span::styled(format!(" {label}"), palette.dim));
        }
    }
    spans
}

/// Carries a selected row's background across the whole pane.
pub(super) fn highlight(frame: &mut Frame<'_>, row: Option<Rect>, palette: Palette) {
    if let Some(row) = row {
        frame.buffer_mut().set_style(row, palette.row);
    }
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
