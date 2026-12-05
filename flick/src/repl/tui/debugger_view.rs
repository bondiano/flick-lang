//! The debugger's frame, a function of its model, and the transitions over
//! it: the screen settles in, a step sweeps the instruction it stops at, and
//! a result settles into the output.

use std::fmt::Write as _;
use std::mem;
use std::time::Instant;

use ratatui::Frame;
use ratatui::layout::{Constraint, Layout, Position, Rect};
use ratatui::text::{Line, Span};
use ratatui::widgets::Paragraph;

use super::{Debugger, Outcome, Pane};
use crate::repl::tui::kit::{
    self, Palette, Transitions, chips, header, highlight, reveal, select, sweep, terminal_text,
};

/// Where the last frame put the panes, their tabs and the current instruction.
#[derive(Debug, Default)]
pub(in crate::repl::tui) struct Drawn {
    tabs: Vec<(Rect, Pane)>,
    panes: Vec<(Rect, Pane)>,
    current: Option<Rect>,
    output: Rect,
}

impl Drawn {
    /// The pane whose tab or body is at `at`.
    pub(in crate::repl::tui) fn pane_at(&self, at: Position) -> Option<Pane> {
        (self.tabs.iter().chain(&self.panes))
            .find(|(area, _)| area.contains(at))
            .map(|&(_, pane)| pane)
    }
}

pub(in crate::repl::tui) fn draw(frame: &mut Frame<'_>, model: &Debugger, color: bool) -> Drawn {
    let palette = Palette::new(color);
    let [top, expression, body, bottom] = Layout::vertical([
        Constraint::Length(1),
        Constraint::Length(1),
        Constraint::Min(0),
        Constraint::Length(1),
    ])
    .areas(frame.area());
    let mut drawn = Drawn::default();
    let labels = Pane::ALL.map(Pane::label);
    let focus = Pane::ALL.iter().position(|&pane| pane == model.focus);
    let columns = header(
        frame,
        top,
        "Debugger",
        &labels,
        focus.unwrap_or_default(),
        status(model, palette),
        palette,
    );
    for (columns, pane) in columns.into_iter().zip(Pane::ALL) {
        let start = u16::try_from(columns.start).unwrap_or(u16::MAX);
        let width = u16::try_from(columns.len()).unwrap_or(u16::MAX);
        drawn.tabs.push((
            Rect::new(top.x.saturating_add(start), top.y, width, 1),
            pane,
        ));
    }
    let mut line = vec![
        Span::raw("  "),
        Span::styled(
            model.expr.lines().next().unwrap_or_default().to_owned(),
            palette.violet,
        ),
    ];
    if let Some(stop) = model.stop() {
        line.push(Span::styled(format!("   · {stop}"), palette.dim));
    }
    frame.render_widget(Line::from(line), expression);

    if body.width >= 85 {
        let [left, output] =
            Layout::vertical([Constraint::Percentage(77), Constraint::Min(3)]).areas(body);
        let [bytecode, side] =
            Layout::horizontal([Constraint::Percentage(63), Constraint::Min(0)]).areas(left);
        let [stack, registers] =
            Layout::vertical([Constraint::Percentage(45), Constraint::Min(0)]).areas(side);
        for (area, pane) in [
            (bytecode, Pane::Bytecode),
            (stack, Pane::Stack),
            (registers, Pane::Registers),
            (output, Pane::Output),
        ] {
            draw_pane(frame, area, pane, model, palette, &mut drawn);
        }
    } else {
        draw_pane(frame, body, model.focus, model, palette, &mut drawn);
    }
    let controls = if model.outcome.is_none() {
        "s/Space step  c run/pause  Tab focus  ↑↓ move  q return to REPL"
    } else {
        "Tab focus  ↑↓ scroll  PgUp/PgDn  q return to REPL"
    };
    frame.render_widget(Line::from(chips(controls, palette)), bottom);
    drawn
}

/// The state in its color, then the tier, fiber and fuel.
fn status(model: &Debugger, palette: Palette) -> Vec<Span<'static>> {
    let (state, style) = match (&model.outcome, model.running) {
        (Some((_, Outcome::Finished)), _) => ("Finished", palette.green),
        (Some((_, Outcome::Failed)), _) => ("Failed", palette.rose),
        (None, true) => ("Running", palette.green),
        (None, false) => ("Paused", palette.amber),
    };
    let mut rest = String::new();
    if model.outcome.is_none() {
        let _ = write!(rest, " · tier 1 · fiber {}", model.snapshot.fiber);
        if let Some(fuel) = model.snapshot.fuel {
            let _ = write!(rest, " · fuel {fuel}");
        }
    }
    vec![Span::styled(state, style), Span::styled(rest, palette.dim)]
}

fn draw_pane(
    frame: &mut Frame<'_>,
    area: Rect,
    pane: Pane,
    model: &Debugger,
    palette: Palette,
    drawn: &mut Drawn,
) {
    drawn.panes.push((area, pane));
    let snapshot = &model.snapshot;
    let title = match pane {
        Pane::Bytecode => (snapshot.frames.get(snapshot.selected_frame)).map_or_else(
            || "Bytecode".to_owned(),
            |frame| format!("Bytecode · {}", frame.function),
        ),
        Pane::Stack => format!("Stack · {}", snapshot.total_frames),
        Pane::Registers => "Registers".to_owned(),
        Pane::Output => match model.outcome {
            Some((_, Outcome::Finished)) => "Output · Finished".to_owned(),
            Some((_, Outcome::Failed)) => "Output · Failed".to_owned(),
            None => "Output".to_owned(),
        },
    };
    let inner = kit::pane(
        frame,
        area,
        &terminal_text(&title),
        model.focus == pane,
        palette,
    );
    match pane {
        Pane::Bytecode => drawn.current = instructions(frame, inner, model, palette),
        Pane::Stack => stack(frame, inner, model, palette),
        Pane::Registers => {
            let lines = registers(model, palette);
            frame.render_widget(
                Paragraph::new(lines).scroll(model.register_scroll.offset()),
                inner,
            );
        }
        Pane::Output => {
            drawn.output = inner;
            let output = model.output();
            frame.render_widget(
                Paragraph::new(output).scroll(model.output_scroll.offset()),
                inner,
            );
        }
    }
}

/// The instructions around the next one, which stands out across its row;
/// gives that row.
fn instructions(
    frame: &mut Frame<'_>,
    area: Rect,
    model: &Debugger,
    palette: Palette,
) -> Option<Rect> {
    let current = model.current_row();
    let (top, column) = model.bytecode_scroll.offset();
    let mut current_area = None;
    let lines = (area.rows())
        .zip(
            model
                .snapshot
                .instructions
                .iter()
                .enumerate()
                .skip(usize::from(top)),
        )
        .map(|(row_area, (row, (pc, op)))| {
            let here = Some(row) == current;
            if here {
                current_area = Some(row_area);
            }
            let op = terminal_text(op);
            let (code, note) = op.split_once(" ;").unwrap_or((op.as_str(), ""));
            let mut spans = vec![
                Span::styled(if here { "▶ " } else { "  " }, palette.amber),
                Span::styled(format!("{pc:04}  "), palette.dim),
                Span::raw(code.to_owned()),
            ];
            if !note.is_empty() {
                spans.push(Span::styled(format!(" ;{note}"), palette.dim));
            }
            select(Line::from(spans), here, palette)
        })
        .collect::<Vec<_>>();
    frame.render_widget(Paragraph::new(lines).scroll((0, column)), area);
    highlight(frame, current_area, palette);
    current_area
}

fn stack(frame: &mut Frame<'_>, area: Rect, model: &Debugger, palette: Palette) {
    let snapshot = &model.snapshot;
    let visible = usize::from(area.height).max(1);
    let offset = (snapshot.selected_frame + 1).saturating_sub(visible);
    let mut chosen = None;
    let lines = (area.rows())
        .zip(snapshot.frames.iter().enumerate().skip(offset))
        .map(|(row_area, (idx, frame))| {
            let selected = idx == snapshot.selected_frame;
            if selected {
                chosen = Some(row_area);
            }
            let line = Line::from(vec![
                Span::styled(if selected { "▶ " } else { "  " }, palette.amber),
                Span::styled(format!("{idx:>2} "), palette.dim),
                Span::raw(terminal_text(&frame.function)),
                Span::styled(format!(" @{:04}", frame.next_pc), palette.dim),
            ]);
            select(line, selected, palette)
        })
        .collect::<Vec<_>>();
    frame.render_widget(Paragraph::new(lines), area);
    highlight(frame, chosen, palette);
}

/// The frame's source values, `name = value : Type`, then its live registers.
fn registers(model: &Debugger, palette: Palette) -> Vec<Line<'static>> {
    if model.values().is_empty() && model.snapshot.registers.is_empty() {
        return vec![Line::styled("No live registers.", palette.dim)];
    }
    let values = model.values().iter().map(|value| {
        let mut spans = vec![
            Span::styled(terminal_text(&value.name), palette.violet),
            Span::raw(format!(" = {}", terminal_text(&value.value))),
        ];
        if let Some(ty) = &value.ty {
            spans.push(Span::styled(
                format!(" : {}", terminal_text(ty)),
                palette.dim,
            ));
        }
        Line::from(spans)
    });
    let registers = model.snapshot.registers.iter().map(|(slot, value)| {
        Line::from(vec![
            Span::styled(format!("r{slot:<4} "), palette.cobalt),
            Span::raw(terminal_text(value)),
        ])
    });
    values.chain(registers).collect()
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
enum Slot {
    #[default]
    Body,
    Current,
    Output,
}

/// Where the evaluation is, as far as a transition cares.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Glance {
    at: Option<(usize, usize)>,
    ended: bool,
}

impl Glance {
    fn of(model: &Debugger) -> Self {
        let snapshot = &model.snapshot;
        Self {
            at: (snapshot.frames.get(snapshot.selected_frame))
                .map(|frame| (snapshot.selected_frame, frame.next_pc)),
            ended: model.outcome.is_some(),
        }
    }
}

pub(in crate::repl::tui) struct Motion {
    transitions: Transitions<Slot>,
    opening: bool,
    before: Option<Glance>,
}

impl Motion {
    pub(in crate::repl::tui) fn new(enabled: bool) -> Self {
        Self {
            transitions: Transitions::new(enabled),
            opening: enabled,
            before: None,
        }
    }

    pub(in crate::repl::tui) fn running(&self) -> bool {
        self.transitions.running() || self.opening || self.before.is_some()
    }

    pub(in crate::repl::tui) fn before(&mut self, model: &Debugger) {
        if self.transitions.enabled() && self.before.is_none() {
            self.before = Some(Glance::of(model));
        }
    }

    pub(in crate::repl::tui) fn render(
        &mut self,
        frame: &mut Frame<'_>,
        model: &Debugger,
        drawn: &Drawn,
        now: Instant,
    ) {
        if mem::take(&mut self.opening) {
            self.transitions.play(Slot::Body, reveal(260), frame.area());
        }
        if let Some(before) = self.before.take() {
            let after = Glance::of(model);
            // a run moves too often to sweep each stop
            if !model.running
                && before.at != after.at
                && let Some(row) = drawn.current
            {
                self.transitions.play(Slot::Current, sweep(220), row);
            }
            if after.ended && !before.ended {
                self.transitions
                    .play(Slot::Output, reveal(240), drawn.output);
            }
        }
        self.transitions.render(frame, now);
    }
}
