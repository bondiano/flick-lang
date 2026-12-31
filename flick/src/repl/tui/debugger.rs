//! The stepped Engine debugger of `:debug` and `:tui <expr>`, in the Elm
//! architecture: [`message`] maps a terminal event, [`update`] alone changes
//! the [`Debugger`] and names what the VM is asked next, and the runtime
//! feeds the VM's reply back as [`Msg::Reply`]. `debugger_view` draws it.

use crossterm::event::{Event, KeyCode, KeyEvent, KeyEventKind, MouseButton, MouseEventKind};
use flick_vm::debug::{DebugValue, StopReason};
use flick_vm::session::DebugSnapshot;
use ratatui::layout::Position;

use super::kit;
use super::{Scroll, response_text, scroll_delta};
use crate::repl::engine::{EngineResponse, ReplEngine};

#[path = "debugger_view.rs"]
mod view;

pub(super) use view::{Drawn, Motion, draw};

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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Pane {
    Bytecode,
    Stack,
    Registers,
    Output,
}

impl Pane {
    pub(super) const ALL: [Self; 4] = [Self::Bytecode, Self::Stack, Self::Registers, Self::Output];

    pub(super) const fn label(self) -> &'static str {
        match self {
            Self::Bytecode => "Bytecode",
            Self::Stack => "Stack",
            Self::Registers => "Registers",
            Self::Output => "Output",
        }
    }
}

/// How the evaluation ended.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Outcome {
    Finished,
    Failed,
}

pub(super) struct Debugger {
    pub(super) expr: String,
    pub(super) snapshot: DebugSnapshot,
    pub(super) outcome: Option<(String, Outcome)>,
    pub(super) running: bool,
    pub(super) focus: Pane,
    pub(super) bytecode_scroll: Scroll,
    pub(super) register_scroll: Scroll,
    pub(super) output_scroll: Scroll,
}

/// What happened, in the debugger's terms.
#[derive(Debug)]
pub(super) enum Msg {
    Step,
    /// Run on, or pause a run.
    Toggle,
    Focus(Pane),
    /// The next pane, or the one before with `back`.
    Cycle {
        back: bool,
    },
    /// A cursor key for the pane in focus: scrolling, or a frame of the stack.
    Move(KeyCode),
    /// The runtime's beat while the evaluation runs.
    Tick,
    /// What the VM answered an action.
    Reply(Box<DebugReply>),
    Resize,
}

/// What the runtime asks the VM next; its reply comes back as [`Msg::Reply`].
#[derive(Debug)]
pub(super) enum Command {
    Debug(DebugAction),
}

impl Debugger {
    /// Starts `expr` paused before its first instruction.
    pub(super) fn start(engine: &mut dyn ReplEngine, expr: &str) -> Result<Self, String> {
        let DebugState::Paused(snapshot) =
            engine.debug_action(DebugAction::Start(expr.to_owned()))?
        else {
            return Err("the VM could not pause before its first instruction".to_owned());
        };
        Ok(Self::paused(expr, snapshot))
    }

    pub(super) fn paused(expr: &str, snapshot: DebugSnapshot) -> Self {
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
        debugger
    }

    /// The row of the selected frame's next instruction among those shown.
    pub(super) fn current_row(&self) -> Option<usize> {
        let frame = self.snapshot.frames.get(self.snapshot.selected_frame)?;
        (self.snapshot.instructions.iter()).position(|(pc, _)| *pc == frame.next_pc)
    }

    /// The source values of the selected frame.
    pub(super) fn values(&self) -> &[DebugValue] {
        (self.snapshot.frames.get(self.snapshot.selected_frame))
            .map_or(&[], |frame| frame.locals.as_slice())
    }

    pub(super) fn output(&self) -> String {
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

    /// Why the evaluation stopped where it is, and what a finished step
    /// out returned.
    pub(super) fn stop(&self) -> Option<String> {
        let reason = self.snapshot.stop.as_ref().map(|stop| match stop {
            StopReason::Breakpoint(id) => format!("breakpoint {id}"),
            StopReason::Machine { breakpoint, step } => {
                let moment = (step.decision.as_ref()).map_or("before", |_| "after");
                format!("breakpoint {breakpoint} {moment} a step")
            }
            StopReason::Step => "step".to_owned(),
            StopReason::Failure { defect: true } => "defect raised".to_owned(),
            StopReason::Failure { defect: false } => "error raised".to_owned(),
        });
        let returned = (self.snapshot.returned.as_ref()).map(|value| format!("returned {value}"));
        let parts: Vec<String> = reason.into_iter().chain(returned).collect();
        (!parts.is_empty()).then(|| parts.join(" · "))
    }

    fn follow_pc(&mut self) {
        self.register_scroll = Scroll::default();
        self.bytecode_scroll = Scroll::default();
        if let Some(row) = self.current_row() {
            self.bytecode_scroll.row = u16::try_from(row.saturating_sub(2)).unwrap_or(u16::MAX);
        }
    }

    fn apply(&mut self, reply: DebugReply) {
        match reply {
            Ok(DebugState::Paused(snapshot)) => {
                self.snapshot = snapshot;
                self.follow_pc();
            }
            Ok(DebugState::Finished(response)) => {
                let outcome = if matches!(response, EngineResponse::Output { .. }) {
                    Outcome::Finished
                } else {
                    Outcome::Failed
                };
                self.finish(response_text(response), outcome);
            }
            Ok(DebugState::Closed) => self.running = false,
            Err(error) => self.finish(error, Outcome::Failed),
        }
    }

    fn finish(&mut self, output: String, outcome: Outcome) {
        self.outcome = Some((output, outcome));
        self.running = false;
        self.focus = Pane::Output;
        self.output_scroll = Scroll::default();
    }
}

pub(super) fn update(model: &mut Debugger, msg: Msg) -> Option<Command> {
    let live = model.outcome.is_none();
    match msg {
        Msg::Step if live => {
            model.running = false;
            return Some(Command::Debug(DebugAction::Advance(1)));
        }
        Msg::Toggle if live => model.running = !model.running,
        Msg::Tick if model.running => {
            return Some(Command::Debug(DebugAction::Advance(CONTINUE_STEPS)));
        }
        Msg::Focus(pane) => model.focus = pane,
        Msg::Cycle { back } => {
            let panes = Pane::ALL;
            let at = panes
                .iter()
                .position(|&pane| pane == model.focus)
                .unwrap_or(0);
            let step = if back { panes.len() - 1 } else { 1 };
            model.focus = panes[(at + step) % panes.len()];
        }
        Msg::Move(key) => return move_in(model, key),
        Msg::Reply(reply) => model.apply(*reply),
        Msg::Step | Msg::Toggle | Msg::Tick | Msg::Resize => {}
    }
    None
}

fn move_in(model: &mut Debugger, key: KeyCode) -> Option<Command> {
    match model.focus {
        Pane::Bytecode => {
            let last = model.snapshot.instructions.len().saturating_sub(1);
            model.bytecode_scroll.input(key, last);
        }
        Pane::Registers => {
            let rows = model.values().len() + model.snapshot.registers.len();
            model.register_scroll.input(key, rows.saturating_sub(1));
        }
        Pane::Output => {
            let last = model.output().lines().count().saturating_sub(1);
            model.output_scroll.input(key, last);
        }
        Pane::Stack if model.outcome.is_none() => {
            model.running = false;
            let last = model.snapshot.frames.len().saturating_sub(1);
            let current = model.snapshot.selected_frame;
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
                return Some(Command::Debug(DebugAction::Inspect(selected)));
            }
        }
        Pane::Stack => {}
    }
    None
}

/// The message of `event`: keys (leaving is the runtime's), a click on a
/// pane's tab, resizes.
pub(super) fn message(event: &Event, drawn: &Drawn) -> Option<Msg> {
    match event {
        Event::Key(key) if key.kind != KeyEventKind::Release => Some(key_message(*key)),
        Event::Mouse(mouse) if mouse.kind == MouseEventKind::Down(MouseButton::Left) => {
            let at = Position::new(mouse.column, mouse.row);
            drawn.pane_at(at).map(Msg::Focus)
        }
        Event::Resize(_, _) => Some(Msg::Resize),
        _ => None,
    }
}

fn key_message(key: KeyEvent) -> Msg {
    match key.code {
        KeyCode::Char('s' | ' ') => Msg::Step,
        KeyCode::Char('c') => Msg::Toggle,
        KeyCode::Tab => Msg::Cycle { back: false },
        KeyCode::BackTab => Msg::Cycle { back: true },
        code => Msg::Move(code),
    }
}

#[cfg(test)]
#[path = "debugger_tests.rs"]
mod tests;
