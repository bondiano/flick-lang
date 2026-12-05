//! Event and rendering model for the live tier-1 bytecode debugger.

use std::fmt::Write as _;

use crossterm::event::{KeyCode, KeyEvent};
use flick_vm::debug::DebugValue;
use flick_vm::session::DebugSnapshot;
use ratatui::Frame;
use ratatui::layout::{Constraint, Layout, Rect};
use ratatui::text::{Line, Span, Text};
use ratatui::widgets::Paragraph;

use super::kit::{self, Palette, chips, header};
use super::{Scroll, response_text, scroll_delta};
use crate::repl::engine::{EngineResponse, ReplEngine};

const CONTINUE_STEPS: usize = 512;

#[derive(Debug)]
pub(crate) enum DebugAction {
    Start(String),
    Inspect(usize),
    Advance(usize),
    Close,
}

pub(crate) type DebugReply = Result<DebugState, String>;

#[derive(Debug)]
pub(crate) enum DebugState {
    Paused(DebugSnapshot),
    Finished(EngineResponse),
    Closed,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Pane {
    Bytecode,
    Stack,
    Registers,
    Output,
}

pub(super) struct Debugger {
    expr: String,
    snapshot: DebugSnapshot,
    outcome: Option<(String, &'static str)>,
    pub(super) running: bool,
    focus: Pane,
    bytecode_scroll: Scroll,
    register_scroll: Scroll,
    output_scroll: Scroll,
}

impl Debugger {
    pub(super) fn start(engine: &mut dyn ReplEngine, expr: &str) -> Result<Self, String> {
        let DebugState::Paused(snapshot) =
            engine.debug_action(DebugAction::Start(expr.to_owned()))?
        else {
            return Err("the VM could not pause before its first instruction".to_owned());
        };
        let mut debugger = Self {
            expr: kit::terminal_text(expr),
            snapshot,
            outcome: None,
            running: false,
            focus: Pane::Bytecode,
            bytecode_scroll: Scroll::default(),
            register_scroll: Scroll::default(),
            output_scroll: Scroll::default(),
        };
        debugger.follow_pc();
        Ok(debugger)
    }

    pub(super) fn tick(&mut self, engine: &mut dyn ReplEngine) {
        self.update(engine.debug_action(DebugAction::Advance(CONTINUE_STEPS)));
    }

    pub(super) fn input(&mut self, key: KeyEvent, engine: &mut dyn ReplEngine) {
        match key.code {
            KeyCode::Char('c') if self.outcome.is_none() => self.running = !self.running,
            KeyCode::Char('s' | ' ') if self.outcome.is_none() => {
                self.running = false;
                self.update(engine.debug_action(DebugAction::Advance(1)));
            }
            KeyCode::Tab | KeyCode::BackTab => self.focus = next_pane(self.focus, key.code),
            key => self.scroll(key, engine),
        }
    }

    fn scroll(&mut self, key: KeyCode, engine: &mut dyn ReplEngine) {
        match self.focus {
            Pane::Bytecode => self
                .bytecode_scroll
                .input(key, self.snapshot.instructions.len().saturating_sub(1)),
            Pane::Registers => {
                let rows = self.values().len() + self.snapshot.registers.len();
                self.register_scroll.input(key, rows.saturating_sub(1));
            }
            Pane::Output => {
                let max_row = self.output().lines().count().saturating_sub(1);
                self.output_scroll.input(key, max_row);
            }
            Pane::Stack if self.outcome.is_none() => {
                self.running = false;
                let last = self.snapshot.frames.len().saturating_sub(1);
                let current = self.snapshot.selected_frame;
                let selected = match key {
                    KeyCode::Home => 0,
                    KeyCode::End => last,
                    key => scroll_delta(key)
                        .map_or(current, |delta| {
                            current.saturating_add_signed(delta as isize)
                        })
                        .min(last),
                };
                if selected != current {
                    self.update(engine.debug_action(DebugAction::Inspect(selected)));
                }
            }
            Pane::Stack => {}
        }
    }

    fn update(&mut self, reply: DebugReply) {
        match reply {
            Ok(DebugState::Paused(snapshot)) => {
                self.snapshot = snapshot;
                self.follow_pc();
            }
            Ok(DebugState::Finished(response)) => {
                let status = if matches!(response, EngineResponse::Output { .. }) {
                    "Finished"
                } else {
                    "Failed"
                };
                self.outcome = Some((response_text(response), status));
                self.running = false;
                self.focus = Pane::Output;
                self.output_scroll = Scroll::default();
            }
            Ok(DebugState::Closed) => self.running = false,
            Err(error) => {
                self.outcome = Some((error, "Failed"));
                self.running = false;
                self.focus = Pane::Output;
            }
        }
    }

    fn follow_pc(&mut self) {
        self.register_scroll = Scroll::default();
        self.bytecode_scroll = Scroll::default();
        if let Some(frame) = self.snapshot.frames.get(self.snapshot.selected_frame)
            && let Some(row) = self
                .snapshot
                .instructions
                .iter()
                .position(|(pc, _)| *pc == frame.next_pc)
        {
            self.bytecode_scroll.row = u16::try_from(row.saturating_sub(2)).unwrap_or(u16::MAX);
        }
    }

    pub(super) fn draw(&self, frame: &mut Frame<'_>, color: bool) {
        let palette = Palette::new(color);
        let status = self.outcome.as_ref().map_or_else(
            || {
                let state = if self.running { "Running" } else { "Paused" };
                let mut status = format!("{state} · tier 1 · fiber {}", self.snapshot.fiber);
                if let Some(fuel) = self.snapshot.fuel {
                    let _ = write!(status, " · fuel {fuel}");
                }
                status
            },
            |(_, status)| (*status).to_owned(),
        );
        let controls = if self.outcome.is_none() {
            "s/Space step  c run/pause  Tab focus  ↑↓ move  q return to REPL"
        } else {
            "Tab focus  ↑↓ scroll  PgUp/PgDn  q return to REPL"
        };
        let area = screen(frame, &status, controls, palette);
        let [expression, panels] =
            Layout::vertical([Constraint::Length(1), Constraint::Min(0)]).areas(area);
        frame.render_widget(
            Line::raw(format!(
                "  {}",
                self.expr.lines().next().unwrap_or_default()
            )),
            expression,
        );

        if panels.width >= 85 {
            self.draw_wide(frame, panels, palette);
        } else {
            self.draw_narrow(frame, panels, palette);
        }
    }

    fn draw_wide(&self, frame: &mut Frame<'_>, area: Rect, palette: Palette) {
        let [top, output] =
            Layout::vertical([Constraint::Percentage(77), Constraint::Min(3)]).areas(area);
        let [bytecode, side] =
            Layout::horizontal([Constraint::Percentage(63), Constraint::Min(0)]).areas(top);
        let [stack, registers] =
            Layout::vertical([Constraint::Percentage(45), Constraint::Min(0)]).areas(side);
        self.draw_pane(frame, bytecode, Pane::Bytecode, palette);
        self.draw_pane(frame, stack, Pane::Stack, palette);
        self.draw_pane(frame, registers, Pane::Registers, palette);
        self.draw_pane(frame, output, Pane::Output, palette);
    }

    fn draw_narrow(&self, frame: &mut Frame<'_>, area: Rect, palette: Palette) {
        let [top, view] = Layout::vertical([Constraint::Length(1), Constraint::Min(0)]).areas(area);
        let label = match self.focus {
            Pane::Bytecode => "[Bytecode]   Stack    Registers    Output",
            Pane::Stack => " Bytecode   [Stack]   Registers    Output",
            Pane::Registers => " Bytecode    Stack   [Registers]   Output",
            Pane::Output => " Bytecode    Stack    Registers   [Output]",
        };
        frame.render_widget(Line::raw(label), top);
        self.draw_pane(frame, view, self.focus, palette);
    }

    fn draw_pane(&self, frame: &mut Frame<'_>, area: Rect, pane: Pane, palette: Palette) {
        let selected = self.snapshot.selected_frame;
        let (title, text, scroll) = match pane {
            Pane::Bytecode => (
                "Bytecode",
                self.instructions(palette),
                self.bytecode_scroll.offset(),
            ),
            Pane::Stack => ("Stack", self.stack(area.height, palette), (0, 0)),
            Pane::Registers => ("Registers", self.registers(), self.register_scroll.offset()),
            Pane::Output => (
                "Output",
                Text::raw(self.output()),
                self.output_scroll.offset(),
            ),
        };
        let title = if pane == Pane::Stack {
            format!("{title} · {}", self.snapshot.total_frames)
        } else if pane == Pane::Bytecode {
            self.snapshot.frames.get(selected).map_or_else(
                || title.to_owned(),
                |frame| format!("{title} · {}", frame.function),
            )
        } else {
            title.to_owned()
        };
        let inner = kit::pane(frame, area, &title, self.focus == pane, palette);
        frame.render_widget(Paragraph::new(text).scroll(scroll), inner);
    }

    fn instructions(&self, palette: Palette) -> Text<'static> {
        let current_pc = self
            .snapshot
            .frames
            .get(self.snapshot.selected_frame)
            .map(|frame| frame.next_pc);
        Text::from(
            self.snapshot
                .instructions
                .iter()
                .map(|(pc, op)| {
                    let prefix = if Some(*pc) == current_pc { '▶' } else { ' ' };
                    let line = Line::raw(format!("{prefix} {pc:04}  {}", kit::terminal_text(op)));
                    if Some(*pc) == current_pc {
                        line.style(palette.amber)
                    } else {
                        line
                    }
                })
                .collect::<Vec<_>>(),
        )
    }

    fn stack(&self, height: u16, palette: Palette) -> Text<'static> {
        let visible = usize::from(height.saturating_sub(2)).max(1);
        let offset = (self.snapshot.selected_frame + 1).saturating_sub(visible);
        Text::from(
            self.snapshot
                .frames
                .iter()
                .enumerate()
                .skip(offset)
                .take(visible)
                .map(|(idx, frame)| {
                    let selected = idx == self.snapshot.selected_frame;
                    let mark = if selected { '▶' } else { ' ' };
                    let line = Line::raw(format!(
                        "{mark} {idx:>2} {} @{pc:04}",
                        kit::terminal_text(&frame.function),
                        pc = frame.next_pc
                    ));
                    if selected {
                        line.style(palette.amber)
                    } else {
                        line
                    }
                })
                .collect::<Vec<_>>(),
        )
    }

    /// The source values of the selected frame, `name = value : Type`.
    fn values(&self) -> Vec<String> {
        (self.snapshot.frames.get(self.snapshot.selected_frame))
            .map_or_default(|frame| frame.locals.iter().map(DebugValue::describe).collect())
    }

    fn registers(&self) -> Text<'static> {
        let values = self.values();
        if values.is_empty() && self.snapshot.registers.is_empty() {
            return Text::raw("No live registers.");
        }
        let values = values
            .iter()
            .map(|value| Line::raw(kit::terminal_text(value)));
        let registers =
            self.snapshot.registers.iter().map(|(slot, value)| {
                Line::raw(format!("r{slot:<4} {}", kit::terminal_text(value)))
            });
        Text::from(values.chain(registers).collect::<Vec<_>>())
    }

    fn output(&self) -> String {
        if let Some((output, _)) = &self.outcome {
            return kit::terminal_text(output);
        }
        let output = match (
            self.snapshot.stdout.is_empty(),
            self.snapshot.stderr.is_empty(),
        ) {
            (true, true) => return "No output yet.".to_owned(),
            (false, true) => self.snapshot.stdout.clone(),
            (true, false) => format!("[stderr]\n{}", self.snapshot.stderr),
            (false, false) => format!(
                "{}\n[stderr]\n{}",
                self.snapshot.stdout, self.snapshot.stderr
            ),
        };
        kit::terminal_text(&output)
    }
}

/// The header with the debugger's status, the key chips below, and the
/// area between them.
fn screen(frame: &mut Frame<'_>, status: &str, controls: &str, palette: Palette) -> Rect {
    let [top, body, bottom] = Layout::vertical([
        Constraint::Length(1),
        Constraint::Min(0),
        Constraint::Length(1),
    ])
    .areas(frame.area());
    let status = vec![Span::styled(kit::terminal_text(status), palette.amber)];
    header(frame, top, "Debugger", &[], 0, status, palette);
    frame.render_widget(Line::from(chips(controls, palette)), bottom);
    body
}

fn next_pane(pane: Pane, key: KeyCode) -> Pane {
    match (pane, key) {
        (Pane::Bytecode, KeyCode::Tab) | (Pane::Registers, KeyCode::BackTab) => Pane::Stack,
        (Pane::Stack, KeyCode::Tab) | (Pane::Output, KeyCode::BackTab) => Pane::Registers,
        (Pane::Registers, KeyCode::Tab) | (Pane::Bytecode, KeyCode::BackTab) => Pane::Output,
        _ => Pane::Bytecode,
    }
}
