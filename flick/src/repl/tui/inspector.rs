//! The `:tui` inspector in the Elm architecture: tabs of session phrases,
//! visible symbols, bytecode and background jobs. [`message`] maps a
//! terminal event, [`update`] alone changes the [`Model`] and names what
//! the runtime does next, and [`draw`] makes the frame from the model.

use std::mem;
use std::ops::Range;
use std::time::Instant;

use crossterm::event::{Event, KeyCode, KeyEvent, KeyEventKind, MouseButton, MouseEventKind};
use ratatui::Frame;
use ratatui::layout::{Constraint, Layout, Position, Rect};
use ratatui::text::{Line, Span};
use ratatui::widgets::Paragraph;

use super::Scroll;
use super::kit::{Palette, Transitions, chips, header, pane, reveal, scrollbar, terminal_text};

pub(super) const TABS: [&str; 4] = ["Session", "Symbols", "Bytecode", "Jobs"];
pub(super) const BYTECODE_TAB: usize = 2;

pub(super) struct Model {
    pub(super) tab: usize,
    contents: [String; 4],
    pub(super) scroll: Scroll,
    backend: String,
}

/// What happened, in the inspector's terms.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Msg {
    /// The next tab, or the one before with `back`.
    Tab {
        back: bool,
    },
    Show(usize),
    Scroll(KeyCode),
    Wheel(i32),
    Open,
    /// What the Bytecode tab says after the bytecode inspector closed.
    #[cfg_attr(
        not(feature = "vm"),
        expect(dead_code, reason = "only the VM inspects bytecode")
    )]
    Bytecode(String),
    Resize,
}

/// What the runtime does after an update.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Command {
    OpenBytecode,
}

impl Model {
    pub(super) fn new(backend: &str, contents: [String; 4]) -> Self {
        Self {
            tab: 0,
            contents: contents.map(|section| terminal_text(&section)),
            scroll: Scroll::default(),
            backend: backend.to_owned(),
        }
    }

    fn lines(&self) -> usize {
        self.contents[self.tab].lines().count()
    }
}

pub(super) fn update(model: &mut Model, msg: Msg) -> Option<Command> {
    match msg {
        Msg::Open if model.tab == BYTECODE_TAB => return Some(Command::OpenBytecode),
        Msg::Open | Msg::Resize => {}
        Msg::Tab { back } => {
            let count = TABS.len();
            let step = if back { count - 1 } else { 1 };
            show(model, (model.tab + step) % count);
        }
        Msg::Show(tab) => show(model, tab),
        Msg::Scroll(key) => {
            let last = model.lines().saturating_sub(1);
            model.scroll.input(key, last);
        }
        Msg::Wheel(rows) => {
            let last = i32::try_from(model.lines().saturating_sub(1)).unwrap_or(i32::MAX);
            let row = (i32::from(model.scroll.row) + rows).clamp(0, last);
            model.scroll.row = u16::try_from(row).unwrap_or(u16::MAX);
        }
        Msg::Bytecode(text) => model.contents[BYTECODE_TAB] = terminal_text(&text),
    }
    None
}

fn show(model: &mut Model, tab: usize) {
    if tab != model.tab && tab < TABS.len() {
        model.tab = tab;
        model.scroll = Scroll::default();
    }
}

/// Where the last frame put its tabs and its body.
#[derive(Default)]
pub(super) struct Drawn {
    tabs: Vec<(Rect, usize)>,
    body: Rect,
}

/// The message of `event`: keys (leaving is the runtime's), clicks on a
/// tab, wheel turns over the body, resizes.
pub(super) fn message(event: &Event, drawn: &Drawn) -> Option<Msg> {
    match event {
        Event::Key(key) if key.kind != KeyEventKind::Release => Some(key_message(*key)),
        Event::Mouse(mouse) => {
            let at = Position::new(mouse.column, mouse.row);
            match mouse.kind {
                MouseEventKind::Down(MouseButton::Left) => (drawn.tabs.iter())
                    .find(|(area, _)| area.contains(at))
                    .map(|&(_, tab)| Msg::Show(tab)),
                MouseEventKind::ScrollDown if drawn.body.contains(at) => Some(Msg::Wheel(3)),
                MouseEventKind::ScrollUp if drawn.body.contains(at) => Some(Msg::Wheel(-3)),
                _ => None,
            }
        }
        Event::Resize(_, _) => Some(Msg::Resize),
        _ => None,
    }
}

fn key_message(key: KeyEvent) -> Msg {
    match key.code {
        KeyCode::Tab => Msg::Tab { back: false },
        KeyCode::BackTab => Msg::Tab { back: true },
        KeyCode::Enter => Msg::Open,
        code => Msg::Scroll(code),
    }
}

pub(super) fn draw(frame: &mut Frame<'_>, model: &Model, color: bool) -> Drawn {
    let palette = Palette::new(color);
    let [top, body, bottom] = Layout::vertical([
        Constraint::Length(1),
        Constraint::Min(0),
        Constraint::Length(1),
    ])
    .areas(frame.area());
    let backend = vec![Span::styled(model.backend.clone(), palette.amber)];
    let columns = header(frame, top, "Inspector", &TABS, model.tab, backend, palette);
    let tabs = (columns.into_iter().enumerate())
        .map(|(tab, Range { start, end })| {
            let start = u16::try_from(start).unwrap_or(u16::MAX);
            let width = u16::try_from(end).unwrap_or(u16::MAX).saturating_sub(start);
            (Rect::new(top.x.saturating_add(start), top.y, width, 1), tab)
        })
        .collect();
    let inner = pane(frame, body, TABS[model.tab], true, palette);
    let text = model.contents[model.tab].as_str();
    frame.render_widget(Paragraph::new(text).scroll(model.scroll.offset()), inner);
    let len = model.lines();
    scrollbar(
        frame,
        body,
        (len, usize::from(model.scroll.row), inner.height),
        palette,
    );
    let controls = if model.tab == BYTECODE_TAB {
        "Enter open  Tab switch view  ↑↓ scroll  ←→ pan  q return to REPL"
    } else {
        "Tab switch view  ↑↓ scroll  ←→ pan  PgUp/PgDn  q return to REPL"
    };
    frame.render_widget(Line::from(chips(controls, palette)), bottom);
    Drawn { tabs, body }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
enum Slot {
    #[default]
    Body,
}

/// The inspector settles in when it opens, and a new tab into the body.
pub(super) struct Motion {
    transitions: Transitions<Slot>,
    opening: bool,
    tab: Option<usize>,
}

impl Motion {
    pub(super) fn new(enabled: bool) -> Self {
        Self {
            transitions: Transitions::new(enabled),
            opening: enabled,
            tab: None,
        }
    }

    pub(super) fn running(&self) -> bool {
        self.transitions.running() || self.opening || self.tab.is_some()
    }

    pub(super) fn before(&mut self, model: &Model) {
        if self.transitions.enabled() && self.tab.is_none() {
            self.tab = Some(model.tab);
        }
    }

    pub(super) fn render(
        &mut self,
        frame: &mut Frame<'_>,
        model: &Model,
        drawn: &Drawn,
        now: Instant,
    ) {
        if mem::take(&mut self.opening) {
            self.transitions.play(Slot::Body, reveal(260), frame.area());
        }
        if self.tab.take().is_some_and(|tab| tab != model.tab) {
            self.transitions.play(Slot::Body, reveal(180), drawn.body);
        }
        self.transitions.render(frame, now);
    }
}

#[cfg(test)]
#[path = "inspector_tests.rs"]
mod tests;
