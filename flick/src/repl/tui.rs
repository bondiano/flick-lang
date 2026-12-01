//! Native terminal inspector and front end for the stepped VM debugger.

use std::io;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

use crossterm::event::{self, Event, KeyCode, KeyEvent, KeyEventKind, KeyModifiers};
use ratatui::Frame;

use super::DispatchState;
use super::engine::{EngineResponse, ReplEngine};
use super::terminal::{self, Screen as Terminal};
#[cfg(feature = "vm")]
use super::view::CodeViewOptions;
#[cfg(feature = "vm")]
use super::{bytecode, pager};

#[cfg(feature = "vm")]
mod debugger;
mod layout;

#[cfg(feature = "vm")]
use debugger::Debugger;
#[cfg(feature = "vm")]
pub(super) use debugger::{DebugAction, DebugReply, DebugState};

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
        event_loop(terminal, &mut screen, engine, state, interrupt)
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
    Inspector(Inspector),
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
            return Ok(Self::Inspector(Inspector::new(engine, state)));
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

    fn draw(&self, frame: &mut Frame<'_>, color: bool) {
        match self {
            Self::Inspector(inspector) => inspector.draw(frame, color),
            #[cfg(feature = "vm")]
            Self::Debugger(debugger) => debugger.draw(frame, color),
        }
    }

    fn input(&mut self, key: KeyEvent, engine: &mut dyn ReplEngine) {
        #[cfg(not(feature = "vm"))]
        let _ = &engine;
        match self {
            Self::Inspector(inspector) => inspector.input(key),
            #[cfg(feature = "vm")]
            Self::Debugger(debugger) => debugger.input(key, engine),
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

    fn tick(&mut self, engine: &mut dyn ReplEngine) {
        #[cfg(not(feature = "vm"))]
        let _ = (self, engine);
        #[cfg(feature = "vm")]
        if let Self::Debugger(debugger) = self {
            debugger.tick(engine);
        }
    }
}

fn event_loop(
    terminal: &mut Terminal,
    screen: &mut Screen,
    engine: &mut dyn ReplEngine,
    state: &mut DispatchState,
    interrupt: &AtomicBool,
) -> io::Result<Option<String>> {
    let mut redraw = true;
    loop {
        if interrupt.swap(false, Ordering::AcqRel) {
            return Ok(None);
        }
        if redraw || screen.running() {
            terminal.draw(|frame| screen.draw(frame, state.color))?;
        }
        redraw = false;
        let wait = if screen.running() {
            ACTIVE_POLL
        } else {
            IDLE_POLL
        };
        if event::poll(wait)? {
            match event::read()? {
                Event::Key(key) if key.kind != KeyEventKind::Release => {
                    if is_exit(key) {
                        return Ok(None);
                    }
                    #[cfg(feature = "vm")]
                    if key.code == KeyCode::Enter
                        && let Screen::Inspector(inspector) = screen
                        && inspector.tab == Inspector::BYTECODE_TAB
                    {
                        if let Some(edit) =
                            inspector.open_bytecode(terminal, engine, state, interrupt)?
                        {
                            return Ok(Some(edit));
                        }
                        redraw = true;
                        continue;
                    }
                    screen.input(key, engine);
                    redraw = true;
                }
                Event::Resize(_, _) => redraw = true,
                _ => {}
            }
        }
        if screen.running() {
            screen.tick(engine);
            redraw = true;
        }
    }
}

fn is_exit(key: KeyEvent) -> bool {
    matches!(key.code, KeyCode::Esc | KeyCode::Char('q'))
        || key.code == KeyCode::Char('c') && key.modifiers.contains(KeyModifiers::CONTROL)
}

#[derive(Default)]
struct Scroll {
    row: u16,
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

struct Inspector {
    tab: usize,
    contents: [String; 4],
    scroll: Scroll,
    backend: String,
}

impl Inspector {
    const TABS: [&'static str; 4] = ["Session", "Symbols", "Bytecode", "Jobs"];

    #[cfg(feature = "vm")]
    const BYTECODE_TAB: usize = 2;

    fn new(engine: &mut dyn ReplEngine, state: &DispatchState) -> Self {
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
        Self {
            tab: 0,
            contents: [
                history,
                symbols,
                bytecode,
                if jobs.is_empty() {
                    "No background jobs.".to_owned()
                } else {
                    jobs.join("\n")
                },
            ]
            .map(|section| layout::terminal_text(&section)),
            scroll: Scroll::default(),
            backend: engine.backend_name().to_owned(),
        }
    }

    #[cfg(feature = "vm")]
    fn open_bytecode(
        &mut self,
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
                    self.contents[Self::BYTECODE_TAB] = format!(
                        "Enter  Retry bytecode inspection\n\n{}",
                        pager::plain_text(&message)
                    );
                    return Ok(None);
                }
            }
        }
        let Some(view) = state.last_bytecode.as_mut() else {
            return Ok(None);
        };
        let edit = bytecode::browse_on_screen(terminal, engine, view, state.color, interrupt)?;
        self.contents[Self::BYTECODE_TAB] = bytecode_summary(state);
        Ok(edit)
    }

    fn input(&mut self, key: KeyEvent) {
        match key.code {
            KeyCode::Tab | KeyCode::BackTab => {
                let count = Self::TABS.len();
                let delta = if key.code == KeyCode::Tab {
                    1
                } else {
                    count - 1
                };
                self.tab = (self.tab + delta) % count;
                self.scroll = Scroll::default();
            }
            key => self.scroll.input(
                key,
                self.contents[self.tab].lines().count().saturating_sub(1),
            ),
        }
    }

    fn draw(&self, frame: &mut Frame<'_>, color: bool) {
        layout::draw_inspector(
            frame,
            &self.backend,
            &Self::TABS,
            self.tab,
            self.contents[self.tab].as_str(),
            self.scroll.offset(),
            color,
        );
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
                layout::terminal_text(&view.phrase),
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
