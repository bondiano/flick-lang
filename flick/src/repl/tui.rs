//! Native terminal inspector and front end for the stepped VM debugger.

use std::io;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use crossterm::event::{self, Event, KeyCode, KeyEvent, KeyEventKind, KeyModifiers};

use super::DispatchState;
use super::engine::{EngineResponse, ReplEngine};
use super::terminal::{self, Screen as Terminal};
#[cfg(feature = "vm")]
use super::view::CodeViewOptions;
#[cfg(feature = "vm")]
use super::{bytecode, pager};

#[cfg(feature = "vm")]
mod debugger;
mod inspector;
#[cfg_attr(
    not(feature = "vm"),
    expect(dead_code, reason = "the bytecode inspector shares the rest")
)]
pub(super) mod kit;

#[cfg(feature = "vm")]
use debugger::Debugger;
#[cfg(feature = "vm")]
pub(super) use debugger::{DebugAction, DebugReply, DebugState};
#[cfg(feature = "vm")]
use inspector::Command;

const ACTIVE_POLL: Duration = Duration::from_millis(12);
const IDLE_POLL: Duration = Duration::from_millis(100);
const PAGE_LINES: i32 = 12;

pub(super) fn run(
    engine: &mut dyn ReplEngine,
    expr: &str,
    state: &mut DispatchState,
    interrupt: &AtomicBool,
) -> Result<Option<String>, String> {
    let mut screen = Screen::prepare(engine, expr, state)?;
    let shown = terminal::with_terminal(|terminal| {
        kit::with_mouse(|| event_loop(terminal, &mut screen, engine, state, interrupt))
    })
    .map_err(|error| format!("terminal inspector: {error}"));
    #[cfg(feature = "vm")]
    let shown = {
        let closed = screen.close(engine);
        shown.and_then(|edit| closed.map(|()| edit))
    };
    shown
}

enum Screen {
    Inspector(inspector::Model),
    #[cfg(feature = "vm")]
    Debugger(Debugger),
}

impl Screen {
    fn prepare(
        engine: &mut dyn ReplEngine,
        expr: &str,
        state: &DispatchState,
    ) -> Result<Self, String> {
        if expr.is_empty() {
            return Ok(Self::Inspector(inspect(engine, state)));
        }
        #[cfg(feature = "vm")]
        {
            Debugger::start(engine, expr).map(Self::Debugger)
        }
        #[cfg(not(feature = "vm"))]
        {
            Err("stepping requires the built-in VM".to_owned())
        }
    }

    #[cfg(feature = "vm")]
    fn close(self, engine: &mut dyn ReplEngine) -> Result<(), String> {
        match self {
            Self::Inspector(_) => Ok(()),
            Self::Debugger(_) => engine.debug_action(DebugAction::Close).map(|_| ()),
        }
    }

    fn running(&self) -> bool {
        match self {
            Self::Inspector(_) => false,
            #[cfg(feature = "vm")]
            Self::Debugger(debugger) => debugger.running,
        }
    }
}

/// What the inspector's tabs show of the session now.
fn inspect(engine: &mut dyn ReplEngine, state: &DispatchState) -> inspector::Model {
    let entries = engine.session_history();
    let history = if entries.is_empty() {
        "The session is empty.".to_owned()
    } else {
        entries
            .into_iter()
            .map(|(id, source)| format!("[{id}] {source}"))
            .collect::<Vec<_>>()
            .join("\n\n")
    };
    #[cfg(feature = "vm")]
    let bytecode = bytecode_summary(state);
    #[cfg(not(feature = "vm"))]
    let bytecode = {
        let _ = state;
        "The built-in VM is disabled.".to_owned()
    };
    let symbols = response_text(engine.list_scope(""));
    let jobs = engine.list_jobs();
    let jobs = if jobs.is_empty() {
        "No background jobs.".to_owned()
    } else {
        jobs.join("\n")
    };
    inspector::Model::new(engine.backend_name(), [history, symbols, bytecode, jobs])
}

fn event_loop(
    terminal: &mut Terminal,
    screen: &mut Screen,
    engine: &mut dyn ReplEngine,
    state: &mut DispatchState,
    interrupt: &AtomicBool,
) -> io::Result<Option<String>> {
    #[cfg(not(feature = "vm"))]
    let _ = &engine;
    let mut motion = inspector::Motion::new(state.color);
    let mut drawn = inspector::Drawn::default();
    #[cfg(feature = "vm")]
    let mut stepping = debugger::Motion::new(state.color);
    #[cfg(feature = "vm")]
    let mut stepped = debugger::Drawn::default();
    let mut redraw = true;
    loop {
        if interrupt.swap(false, Ordering::AcqRel) {
            return Ok(None);
        }
        #[cfg(feature = "vm")]
        let moving = motion.running() || stepping.running();
        #[cfg(not(feature = "vm"))]
        let moving = motion.running();
        if redraw || screen.running() || moving {
            terminal.draw(|frame| match screen {
                Screen::Inspector(model) => {
                    drawn = inspector::draw(frame, model, state.color);
                    motion.render(frame, model, &drawn, Instant::now());
                }
                #[cfg(feature = "vm")]
                Screen::Debugger(model) => {
                    stepped = debugger::draw(frame, model, state.color);
                    stepping.render(frame, model, &stepped, Instant::now());
                }
            })?;
        }
        redraw = false;
        let wait = if screen.running() || moving {
            ACTIVE_POLL
        } else {
            IDLE_POLL
        };
        if event::poll(wait)? {
            let event = event::read()?;
            if let Event::Key(key) = event
                && key.kind != KeyEventKind::Release
                && is_exit(key)
            {
                return Ok(None);
            }
            match screen {
                Screen::Inspector(model) => {
                    if let Some(msg) = inspector::message(&event, &drawn) {
                        motion.before(model);
                        redraw = true;
                        let command = inspector::update(model, msg);
                        #[cfg(feature = "vm")]
                        if command == Some(Command::OpenBytecode)
                            && let Some(edit) =
                                open_bytecode(model, terminal, engine, state, interrupt)?
                        {
                            return Ok(Some(edit));
                        }
                        #[cfg(not(feature = "vm"))]
                        let _ = command;
                    }
                }
                #[cfg(feature = "vm")]
                Screen::Debugger(model) => {
                    if let Some(msg) = debugger::message(&event, &stepped) {
                        stepping.before(model);
                        redraw = true;
                        step(model, msg, engine);
                    }
                }
            }
        }
        #[cfg(feature = "vm")]
        if let Screen::Debugger(model) = screen
            && model.running
        {
            stepping.before(model);
            step(model, debugger::Msg::Tick, engine);
            redraw = true;
        }
    }
}

/// Updates the debugger with `msg`, asks the VM what the update names, and
/// gives the debugger the VM's reply.
#[cfg(feature = "vm")]
fn step(model: &mut Debugger, msg: debugger::Msg, engine: &mut dyn ReplEngine) {
    if let Some(debugger::Command::Debug(action)) = debugger::update(model, msg) {
        let reply = engine.debug_action(action);
        debugger::update(model, debugger::Msg::Reply(Box::new(reply)));
    }
}

/// Opens the bytecode inspector on the last `:bc` report, or on the latest
/// phrase; gives the command it returns to the editor, if any.
#[cfg(feature = "vm")]
fn open_bytecode(
    model: &mut inspector::Model,
    terminal: &mut Terminal,
    engine: &mut dyn ReplEngine,
    state: &mut DispatchState,
    interrupt: &AtomicBool,
) -> io::Result<Option<String>> {
    if state.last_bytecode.is_none() {
        let Some(phrase) = engine.phrase_source(None) else {
            return Ok(Some(":bc ".to_owned()));
        };
        match engine.inspect_bytecode(&phrase, CodeViewOptions::default()) {
            Ok(view) => state.last_bytecode = Some(view),
            Err(message) => {
                let retry = format!(
                    "Enter  Retry bytecode inspection\n\n{}",
                    pager::plain_text(&message)
                );
                inspector::update(model, inspector::Msg::Bytecode(retry));
                return Ok(None);
            }
        }
    }
    let Some(view) = state.last_bytecode.as_mut() else {
        return Ok(None);
    };
    let edit = bytecode::browse_on_screen(terminal, engine, view, state.color, interrupt)?;
    inspector::update(model, inspector::Msg::Bytecode(bytecode_summary(state)));
    Ok(edit)
}

fn is_exit(key: KeyEvent) -> bool {
    matches!(key.code, KeyCode::Esc | KeyCode::Char('q'))
        || key.code == KeyCode::Char('c') && key.modifiers.contains(KeyModifiers::CONTROL)
}

#[derive(Default)]
struct Scroll {
    pub(super) row: u16,
    column: u16,
}

impl Scroll {
    fn input(&mut self, key: KeyCode, max_row: usize) {
        let max_row = u16::try_from(max_row).unwrap_or(u16::MAX);
        match key {
            KeyCode::Home => *self = Self::default(),
            KeyCode::End => self.row = max_row,
            KeyCode::Left => self.column = self.column.saturating_sub(4),
            KeyCode::Right => self.column = self.column.saturating_add(4),
            _ => {
                if let Some(delta) = scroll_delta(key) {
                    let row = i32::from(self.row) + delta;
                    self.row = u16::try_from(row.clamp(0, i32::from(max_row))).unwrap_or_default();
                }
            }
        }
    }

    const fn offset(&self) -> (u16, u16) {
        (self.row, self.column)
    }
}

fn scroll_delta(key: KeyCode) -> Option<i32> {
    match key {
        KeyCode::Up | KeyCode::Char('k') => Some(-1),
        KeyCode::Down | KeyCode::Char('j') => Some(1),
        KeyCode::PageUp => Some(-PAGE_LINES),
        KeyCode::PageDown => Some(PAGE_LINES),
        _ => None,
    }
}

#[cfg(feature = "vm")]
fn bytecode_summary(state: &DispatchState) -> String {
    state.last_bytecode.as_ref().map_or_else(
        || "Enter  Inspect the latest phrase or start a :bc command".to_owned(),
        |view| {
            let profile = if view.release { "Release" } else { "Debug" };
            format!(
                "Enter  Open bytecode inspector\n\n{profile}   {} phrase functions   {} session functions\n\n{}",
                view.report.stats.phrase_functions,
                view.report.stats.session_functions,
                kit::terminal_text(&view.phrase),
            )
        },
    )
}

fn response_text(response: EngineResponse) -> String {
    let (stdout, result) = match response {
        EngineResponse::Output { stdout, result } => (stdout, result.unwrap_or_default()),
        EngineResponse::TypedError { stdout, message }
        | EngineResponse::Error { stdout, message } => (stdout, message),
        EngineResponse::UnhandledEffect { stdout, hint, .. } => (stdout, hint),
        EngineResponse::Interrupted { stdout } => (stdout, "Interrupted".to_owned()),
    };
    if stdout.is_empty() {
        result
    } else {
        format!("{stdout}\n{result}")
    }
}
