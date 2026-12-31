//! The debugger's frame, a function of its model, and targeted micro-animations
//! over it: a step sweeps the instruction it stops at and highlights changed
//! registers/locals, `Running` pulses while active, breakpoint/error/return
//! stops flash, and completion flashes the Output border and status chip.

use std::fmt::Write as _;
use std::time::Instant;

use flick_vm::debug::StopReason;
use ratatui::Frame;
use ratatui::layout::{Constraint, Layout, Position, Rect};
use ratatui::style::{Color, Style};
use ratatui::text::{Line, Span};
use ratatui::widgets::Paragraph;

use super::{Debugger, Outcome, Pane};
use crate::repl::tui::kit::{
    self, GREEN, Palette, ROSE, Transitions, border_flash, changed_row, chips, flash, header,
    highlight, pulse, select, sweep, terminal_text,
};

const RUNNING_PULSE: Color = Color::Rgb(25, 135, 85);

/// Where the last frame put the panes, their tabs, and animated regions.
#[derive(Debug, Default)]
pub(in crate::repl::tui) struct Drawn {
    tabs: Vec<(Rect, Pane)>,
    panes: Vec<(Rect, Pane)>,
    current: Option<Rect>,
    status: Option<Rect>,
    stop: Option<Rect>,
    output_pane: Option<Rect>,
    register_rows: Vec<(usize, Rect)>,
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
    let (status_spans, status_width) = status(model, palette);
    let top_layout = header(
        frame,
        top,
        "Debugger",
        &labels,
        focus.unwrap_or_default(),
        status_spans,
        palette,
    );
    drawn.status = top_layout
        .chips_x
        .map(|x| Rect::new(x, top.y, status_width, 1));
    for (columns, pane) in top_layout.tabs.into_iter().zip(Pane::ALL) {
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
        let prefix = "   · ";
        let start = line.iter().map(Span::width).sum::<usize>() + prefix.chars().count();
        let stop_len = stop.chars().count();
        line.push(Span::styled(prefix, palette.dim));
        line.push(Span::styled(stop, stop_style(model, palette)));
        if let Some(x) = u16::try_from(start)
            .ok()
            .and_then(|dx| expression.x.checked_add(dx))
            && x < expression.right()
        {
            let width = u16::try_from(stop_len)
                .unwrap_or(u16::MAX)
                .min(expression.right().saturating_sub(x));
            drawn.stop = Some(Rect::new(x, expression.y, width, 1));
        }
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

/// The state in its color, then the tier, fiber and fuel; also returns the
/// display width of the leading state badge for targeted animations.
fn status(model: &Debugger, palette: Palette) -> (Vec<Span<'static>>, u16) {
    let (state, style) = match (&model.outcome, model.running) {
        (Some((_, Outcome::Finished)), _) => ("Finished", palette.green),
        (Some((_, Outcome::Failed)), _) => ("Failed", palette.rose),
        (None, true) => ("Running", palette.green),
        (None, false) => ("Paused", palette.amber),
    };
    let mut rest = String::new();
    if model.outcome.is_none() {
        let _ = write!(rest, " · Engine · fiber {}", model.snapshot.fiber);
        if let Some(fuel) = model.snapshot.fuel {
            let _ = write!(rest, " · fuel {fuel}");
        }
    }
    let width = u16::try_from(state.len()).unwrap_or(u16::MAX);
    (
        vec![Span::styled(state, style), Span::styled(rest, palette.dim)],
        width,
    )
}

fn stop_style(model: &Debugger, palette: Palette) -> Style {
    match model.snapshot.stop {
        Some(StopReason::Failure { .. }) => palette.rose,
        Some(StopReason::Breakpoint(_) | StopReason::Machine { .. }) => palette.amber,
        _ if model.snapshot.returned.is_some() => palette.green,
        _ => palette.dim,
    }
}

fn is_notable_stop(model: &Debugger) -> bool {
    matches!(
        model.snapshot.stop,
        Some(StopReason::Breakpoint(_) | StopReason::Failure { .. } | StopReason::Machine { .. })
    ) || model.snapshot.returned.is_some()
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
            let (top, column) = model.register_scroll.offset();
            let top_index = usize::from(top);
            if !model.values().is_empty() || !model.snapshot.registers.is_empty() {
                for (row_area, idx) in inner.rows().zip(top_index..lines.len()) {
                    drawn.register_rows.push((idx, row_area));
                }
            }
            frame.render_widget(Paragraph::new(lines).scroll((top, column)), inner);
        }
        Pane::Output => {
            drawn.output_pane = Some(area);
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
        return vec![Line::styled("  No live registers.", palette.dim)];
    }
    let values = model.values().iter().map(|value| {
        let mut spans = vec![
            Span::raw("  "),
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
            Span::raw("  "),
            Span::styled(format!("r{slot:<4} "), palette.cobalt),
            Span::raw(terminal_text(value)),
        ])
    });
    values.chain(registers).collect()
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
enum Slot {
    #[default]
    Current,
    Status,
    Stop,
    OutputBorder,
    Register(usize),
}

/// Where the evaluation is, as far as micro-animations care.
#[derive(Clone, PartialEq, Eq)]
struct Glance {
    frame: usize,
    at: Option<(usize, usize)>,
    outcome: Option<Outcome>,
    notable_stop: Option<String>,
    locals: Vec<(String, String)>,
    registers: Vec<(usize, String)>,
}

impl Glance {
    fn of(model: &Debugger) -> Self {
        let snapshot = &model.snapshot;
        let locals = model
            .values()
            .iter()
            .map(|value| (value.name.clone(), value.value.clone()))
            .collect();
        let notable_stop = is_notable_stop(model).then(|| model.stop()).flatten();
        Self {
            frame: snapshot.selected_frame,
            at: (snapshot.frames.get(snapshot.selected_frame))
                .map(|frame| (snapshot.selected_frame, frame.next_pc)),
            outcome: model.outcome.as_ref().map(|&(_, outcome)| outcome),
            notable_stop,
            locals,
            registers: snapshot.registers.clone(),
        }
    }
}

pub(in crate::repl::tui) struct Motion {
    transitions: Transitions<Slot>,
    running_pulse: Option<Rect>,
    before: Option<Glance>,
}

impl Motion {
    pub(in crate::repl::tui) fn new(enabled: bool) -> Self {
        Self {
            transitions: Transitions::new(enabled),
            running_pulse: None,
            before: None,
        }
    }

    pub(in crate::repl::tui) fn running(&self) -> bool {
        self.transitions.running() || self.before.is_some()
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
        if self.transitions.enabled() {
            self.sync_running_pulse(model.running, drawn.status);
        }
        if let Some(before) = self.before.take() {
            self.react(&before, &Glance::of(model), model.running, drawn);
        }
        self.transitions.render(frame, now);
    }

    fn sync_running_pulse(&mut self, running: bool, status: Option<Rect>) {
        if running {
            if self.running_pulse != status {
                if let Some(area) = status {
                    self.transitions
                        .play(Slot::Status, pulse(RUNNING_PULSE, 700), area);
                    self.running_pulse = Some(area);
                } else if self.running_pulse.take().is_some() {
                    self.transitions.cancel(Slot::Status);
                }
            }
        } else if self.running_pulse.take().is_some() {
            self.transitions.cancel(Slot::Status);
        }
    }

    fn react(&mut self, before: &Glance, after: &Glance, running: bool, drawn: &Drawn) {
        // a run moves too often to sweep each stop
        if !running && before.at != after.at {
            if let Some(row) = drawn.current {
                self.transitions.play(Slot::Current, sweep(220), row);
            }
            if before.frame == after.frame {
                self.flash_changed_registers(before, after, drawn);
            }
        }
        if after.notable_stop.is_some()
            && after.notable_stop != before.notable_stop
            && let Some(stop) = drawn.stop
        {
            self.transitions.play(Slot::Stop, flash(340), stop);
        }
        if let Some(outcome) = after.outcome
            && before.outcome != after.outcome
        {
            let accent = match outcome {
                Outcome::Finished => GREEN,
                Outcome::Failed => ROSE,
            };
            if let Some(pane_area) = drawn.output_pane {
                self.transitions
                    .play(Slot::OutputBorder, border_flash(accent, 420), pane_area);
            }
            if let Some(status) = drawn.status {
                self.transitions.play(Slot::Status, flash(380), status);
            }
        }
    }

    fn flash_changed_registers(&mut self, before: &Glance, after: &Glance, drawn: &Drawn) {
        let local_count = after.locals.len();
        for &(row_idx, area) in &drawn.register_rows {
            let changed = if row_idx < local_count {
                let (name, value) = &after.locals[row_idx];
                before
                    .locals
                    .iter()
                    .find(|(prev_name, _)| prev_name == name)
                    .is_none_or(|(_, prev_value)| prev_value != value)
            } else if let Some((slot, value)) = after.registers.get(row_idx - local_count) {
                before
                    .registers
                    .iter()
                    .find(|(prev_slot, _)| prev_slot == slot)
                    .is_none_or(|(_, prev_value)| prev_value != value)
            } else {
                false
            };
            if changed {
                self.transitions
                    .play(Slot::Register(row_idx), changed_row(420), area);
            }
        }
    }
}
