//! Native terminal inspector and front end for the stepped VM debugger.

use std::io;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

use crossterm::event::{self, Event, KeyCode, KeyEvent, KeyEventKind, KeyModifiers};
use ratatui::Frame;

use super::engine::{EngineResponse, ReplEngine};
use super::pager;
use super::terminal::{self, Screen as Terminal};
use super::view::{CodeViewKind, CodeViewOptions};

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
    color: bool,
    interrupt: &AtomicBool,
    latest_bytecode: Option<&str>,
) -> EngineResponse {
    if !terminal::available() {
        return error(
            "the inspector requires an interactive terminal; use `:bc <phrase>` for plain bytecode",
        );
    }
    let mut screen = match Screen::prepare(engine, expr, latest_bytecode) {
        Ok(screen) => screen,
        Err(message) => return error(message),
    };
    let shown = terminal::with_terminal(|terminal| {
        event_loop(terminal, &mut screen, engine, color, interrupt)
    })
    .map_err(|error| format!("terminal inspector: {error}"));
    #[cfg(feature = "vm")]
    let shown = shown.and(screen.close(engine));
    match shown {
        Ok(()) => EngineResponse::Output {
            stdout: String::new(),
            result: None,
        },
        Err(message) => error(message),
    }
}

fn error(message: impl Into<String>) -> EngineResponse {
    EngineResponse::Error {
        stdout: String::new(),
        message: message.into(),
    }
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
        latest_bytecode: Option<&str>,
    ) -> Result<Self, String> {
        if expr.is_empty() {
            return Ok(Self::Inspector(Inspector::new(engine, latest_bytecode)));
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
    color: bool,
    interrupt: &AtomicBool,
) -> io::Result<()> {
    let mut redraw = true;
    loop {
        if interrupt.swap(false, Ordering::AcqRel) {
            return Ok(());
        }
        if redraw || screen.running() {
            terminal.draw(|frame| screen.draw(frame, color))?;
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
                        return Ok(());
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

    fn new(engine: &mut dyn ReplEngine, latest_bytecode: Option<&str>) -> Self {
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
        let bytecode = latest_bytecode.map_or_else(
            || match engine.phrase_source(None) {
                Some(source) => pager::plain_text(&response_text(engine.code_view(
                    CodeViewKind::Bytecode,
                    &source,
                    CodeViewOptions::default(),
                ))),
                None => "Run :bc <phrase> to inspect bytecode.".to_owned(),
            },
            str::to_owned,
        );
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
