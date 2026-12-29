//! The bytecode inspector's frame: a function of the model alone, which
//! also records where the mouse can act and where transitions play.

use ratatui::Frame;
use ratatui::layout::{Constraint, Layout, Rect};
use ratatui::style::Modifier;
use ratatui::text::{Line, Span};
use ratatui::widgets::Paragraph;

use super::model::{Focus, Mode, Model, Pool, Target};
use super::mouse::{Action, MouseMap, Pane};
use super::view_code::{FUNCTION_SPLIT, code};
use super::view_metrics::metrics;
use crate::repl::tui::kit::{Palette, chips, clean, header, highlight, pane, select};
use crate::repl::view::ViewScope;

/// Where the last frame put what micro-animations highlight.
#[derive(Debug, Clone, Copy, Default)]
pub(super) struct Areas {
    /// The instructions of the selected function and their details.
    pub(super) code: Rect,
    /// The selected instruction's row, when the instructions have focus.
    pub(super) selected: Option<Rect>,
    /// The selected function's row, when the function list has focus.
    pub(super) selected_function: Option<Rect>,
    /// The chosen target row in the wide Details pane.
    pub(super) detail_target: Option<Rect>,
    /// The `Debug`/`Release` chip in the header.
    pub(super) profile_chip: Option<Rect>,
    /// The `Phrase`/`All` chip in the header.
    pub(super) scope_chip: Option<Rect>,
    /// The `[a Show all]` / `[a Phrase only]` button in the summary line.
    pub(super) scope_button: Option<Rect>,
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
    areas.notice = notice;

    header_line(frame, header, model, palette, &mut mouse, &mut areas);
    summary_lines(frame, summary, model, palette, &mut mouse, &mut areas);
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
    areas: &mut Areas,
) {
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
        Span::styled(scope, palette.violet),
    ];
    if model.view.is_task {
        chips.extend([
            Span::styled(" · ", palette.dim),
            Span::styled("Task", palette.cobalt),
        ]);
    }
    let labels = Mode::ALL.map(Mode::label);
    let active = Mode::ALL.iter().position(|&mode| mode == model.mode);
    let top_layout = header(
        frame,
        area,
        "Bytecode",
        &labels,
        active.unwrap_or_default(),
        chips,
        palette,
    );
    if let Some(chips_x) = top_layout.chips_x {
        let profile_len = u16::try_from(profile.len()).unwrap_or(u16::MAX);
        let scope_len = u16::try_from(scope.len()).unwrap_or(u16::MAX);
        areas.profile_chip = Some(Rect::new(chips_x, area.y, profile_len, 1));
        areas.scope_chip = Some(Rect::new(
            chips_x.saturating_add(profile_len).saturating_add(3),
            area.y,
            scope_len,
            1,
        ));
    }
    for (columns, mode) in top_layout.tabs.into_iter().zip(Mode::ALL) {
        mouse.text(area, columns, 0, Action::Mode(mode));
    }
}

fn summary_lines(
    frame: &mut Frame<'_>,
    area: Rect,
    model: &Model<'_>,
    palette: Palette,
    mouse: &mut MouseMap,
    areas: &mut Areas,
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
        let width = u16::try_from(button.len())
            .unwrap_or(u16::MAX)
            .min(area.width);
        areas.scope_button = Some(Rect::new(area.x, area.y + 1, width, 1));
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
                Span::raw(format!(" → {kind} ")),
                Span::styled(selected.label(), palette.amber),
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
