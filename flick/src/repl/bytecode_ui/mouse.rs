//! Mouse reporting and the clickable regions from the current bytecode frame.

use std::{io, ops::Range};

use crossterm::event::{
    DisableMouseCapture, EnableMouseCapture, MouseButton, MouseEvent, MouseEventKind,
};
use crossterm::execute;
use ratatui::layout::{Position, Rect};
use ratatui::style::Style;
use ratatui::text::{Line, Span};

use super::state::{Explorer, Focus};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Action {
    Scope,
    Focus(Focus),
    Function(usize),
    Instruction {
        row: usize,
        reference: Option<usize>,
    },
}

#[derive(Clone, Copy)]
pub(super) enum Pane {
    Code(Focus),
    Pools,
    Metrics,
    Text,
}

#[derive(Default)]
pub(super) struct MouseMap {
    clicks: Vec<(Rect, Action)>,
    scrolls: Vec<(Rect, Pane)>,
}

impl MouseMap {
    pub(super) fn click(&mut self, area: Rect, action: Action) {
        if area.width > 0 && area.height > 0 {
            self.clicks.push((area, action));
        }
    }

    pub(super) fn scroll(&mut self, area: Rect, pane: Pane) {
        self.scrolls.push((area, pane));
    }

    pub(super) fn text(
        &mut self,
        area: Rect,
        columns: Range<usize>,
        offset: usize,
        action: Action,
    ) {
        let visible = usize::from(area.width);
        let left = columns.start.saturating_sub(offset).min(visible);
        let right = columns.end.saturating_sub(offset).min(visible);
        self.click(
            Rect::new(
                area.x + u16::try_from(left).unwrap_or_default(),
                area.y,
                u16::try_from(right - left).unwrap_or_default(),
                1,
            ),
            action,
        );
    }

    pub(super) fn input(&self, event: MouseEvent, explorer: &mut Explorer<'_>) -> bool {
        let position = Position::new(event.column, event.row);
        match event.kind {
            MouseEventKind::Down(MouseButton::Left) => {
                let Some(&(_, action)) = self
                    .clicks
                    .iter()
                    .rev()
                    .find(|(area, _)| area.contains(position))
                else {
                    return false;
                };
                explorer.click(action);
            }
            MouseEventKind::ScrollUp | MouseEventKind::ScrollDown => {
                let Some(&(_, pane)) = self
                    .scrolls
                    .iter()
                    .find(|(area, _)| area.contains(position))
                else {
                    return false;
                };
                let rows = if event.kind == MouseEventKind::ScrollDown {
                    3
                } else {
                    -3
                };
                explorer.scroll(pane, rows);
            }
            _ => return false,
        }
        true
    }
}

// Ratatui keeps a whole grapheme at the left edge if the pan cuts through it.
pub(super) fn visible_offset(line: &Line<'_>, column: u16) -> usize {
    if column == 0 {
        return 0;
    }
    let stop = usize::from(column);
    let mut offset = 0;
    for grapheme in line.styled_graphemes(Style::default()) {
        let next = offset + Span::raw(grapheme.symbol).width();
        if next > stop {
            break;
        }
        offset = next;
    }
    offset
}

pub(super) fn with_capture<T>(run: impl FnOnce() -> io::Result<T>) -> io::Result<T> {
    let mut guard = Capture { active: true };
    execute!(io::stdout(), EnableMouseCapture)?;
    let result = run();
    let restored = guard.restore();
    result.and_then(|value| restored.map(|()| value))
}

struct Capture {
    active: bool,
}

impl Capture {
    fn restore(&mut self) -> io::Result<()> {
        execute!(io::stdout(), DisableMouseCapture)?;
        self.active = false;
        Ok(())
    }
}

impl Drop for Capture {
    fn drop(&mut self) {
        if self.active {
            let _ = self.restore();
        }
    }
}
