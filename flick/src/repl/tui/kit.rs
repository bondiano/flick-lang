//! The look the REPL's full-screen views share: colors, rounded panes, tabs,
//! key chips, selected rows, mouse capture, and targeted tachyonfx
//! micro-animations played over a frame.
//!
//! Animations run only with color and never hide or recolor default-colored
//! terminal text: color effects touch only cells that bring their own color,
//! and sweeps play only over explicitly styled rows, so light and dark
//! themes look the same.

use std::fmt::Debug;
use std::io;
use std::ops::Range;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use crossterm::event::{DisableMouseCapture, EnableMouseCapture};
use crossterm::execute;
use ratatui::Frame;
use ratatui::buffer::Cell;
use ratatui::layout::{Margin, Rect};
use ratatui::style::{Color, Modifier, Style};
use ratatui::text::{Line, Span};
use ratatui::widgets::{
    Block, BorderType, Padding, Scrollbar, ScrollbarOrientation, ScrollbarState,
};
use tachyonfx::{CellFilter, Effect, EffectManager, Interpolation, Motion, fx};

pub(crate) const VIOLET: Color = Color::Rgb(183, 165, 255);
pub(crate) const AMBER: Color = Color::Rgb(255, 194, 14);
pub(crate) const COBALT: Color = Color::Rgb(91, 157, 255);
pub(crate) const GREEN: Color = Color::Rgb(53, 201, 134);
pub(crate) const ROSE: Color = Color::Rgb(255, 121, 168);
const FLASH_FG: Color = Color::Rgb(255, 245, 210);
// a selected row brings its own background and text, readable on light and dark themes
const SELECTED_BG: Color = Color::Rgb(58, 50, 96);
const SELECTED_FG: Color = Color::Rgb(242, 238, 255);

#[derive(Clone, Copy)]
pub(crate) struct Palette {
    pub(crate) violet: Style,
    pub(crate) amber: Style,
    pub(crate) cobalt: Style,
    pub(crate) green: Style,
    pub(crate) rose: Style,
    pub(crate) dim: Style,
    selected: Style,
    /// What a selected row's cells beyond its text get.
    row: Style,
}

impl Palette {
    pub(crate) fn new(color: bool) -> Self {
        let bold = Style::default().add_modifier(Modifier::BOLD);
        let shade = |color_of| if color { bold.fg(color_of) } else { bold };
        let reversed = Style::default().add_modifier(Modifier::REVERSED);
        Self {
            violet: shade(VIOLET),
            amber: shade(AMBER),
            cobalt: shade(COBALT),
            green: shade(GREEN),
            rose: shade(ROSE),
            dim: Style::default().add_modifier(Modifier::DIM),
            selected: if color {
                Style::default().bg(SELECTED_BG).fg(SELECTED_FG)
            } else {
                reversed
            },
            row: if color {
                Style::default().bg(SELECTED_BG)
            } else {
                reversed
            },
        }
    }
}

/// A rounded pane, bright when it has focus; gives the area inside it.
pub(crate) fn pane(
    frame: &mut Frame<'_>,
    area: Rect,
    title: &str,
    active: bool,
    palette: Palette,
) -> Rect {
    let (border, title_style) = if active {
        (palette.violet, palette.violet)
    } else {
        (palette.dim, Style::default())
    };
    let block = Block::bordered()
        .border_type(BorderType::Rounded)
        .border_style(border)
        .padding(Padding::horizontal(1))
        .title(Line::styled(format!(" {title} "), title_style));
    let body = block.inner(area);
    frame.render_widget(block, area);
    body
}

/// Where [`header`] placed the clickable tabs and the right-aligned chips.
pub(crate) struct HeaderLayout {
    pub(crate) tabs: Vec<Range<usize>>,
    pub(crate) chips_x: Option<u16>,
}

/// The top line: `◆ title`, then `tabs` (each clickable, the active one
/// bright) when the line has room for them, and `chips` on the right when
/// they still fit. Gives the columns of each tab drawn and the starting
/// column of `chips` when rendered.
pub(crate) fn header(
    frame: &mut Frame<'_>,
    area: Rect,
    title: &str,
    tabs: &[&str],
    active: usize,
    chips: Vec<Span<'static>>,
    palette: Palette,
) -> HeaderLayout {
    let width = |spans: &[Span<'_>]| spans.iter().map(Span::width).sum::<usize>();
    let mut spans = vec![
        Span::styled(format!("◆ {title}"), palette.violet),
        Span::raw("  "),
    ];
    let all: usize = tabs.iter().map(|tab| tab.len() + 3).sum();
    let mut columns = Vec::new();
    if width(&spans) + all + 24 <= usize::from(area.width) {
        for (idx, tab) in tabs.iter().enumerate() {
            if idx > 0 {
                spans.push(Span::styled(" │ ", palette.dim));
            }
            let start = width(&spans);
            columns.push(start..start + tab.len());
            let style = if idx == active {
                palette.amber.add_modifier(Modifier::UNDERLINED)
            } else {
                palette.dim
            };
            spans.push(Span::styled((*tab).to_owned(), style));
        }
    } else if let Some(tab) = tabs.get(active) {
        spans.push(Span::styled((*tab).to_owned(), palette.amber));
    }
    let room = usize::from(area.width).saturating_sub(width(&spans));
    frame.render_widget(Line::from(spans), area);
    let chips_width = width(&chips);
    let chips_x = if chips_width + 2 <= room {
        frame.render_widget(Line::from(chips).right_aligned(), area);
        let offset = usize::from(area.width).saturating_sub(chips_width);
        u16::try_from(offset)
            .ok()
            .map(|dx| area.x.saturating_add(dx))
    } else {
        None
    };
    HeaderLayout {
        tabs: columns,
        chips_x,
    }
}

/// Key hints `key label` separated by two spaces: the key bright, the label dim.
pub(crate) fn chips(text: &str, palette: Palette) -> Vec<Span<'static>> {
    let mut spans = Vec::new();
    for (idx, hint) in text.split("  ").filter(|hint| !hint.is_empty()).enumerate() {
        if idx > 0 {
            spans.push(Span::raw("  "));
        }
        let (key, label) = hint.split_once(' ').unwrap_or((hint, ""));
        spans.push(Span::styled(key.to_owned(), palette.amber));
        if !label.is_empty() {
            spans.push(Span::styled(format!(" {label}"), palette.dim));
        }
    }
    spans
}

/// Carries a selected row's background across the whole pane.
pub(crate) fn highlight(frame: &mut Frame<'_>, row: Option<Rect>, palette: Palette) {
    if let Some(row) = row {
        frame.buffer_mut().set_style(row, palette.row);
    }
}

pub(crate) fn select(line: Line<'_>, active: bool, palette: Palette) -> Line<'_> {
    if active {
        line.style(palette.selected)
    } else {
        line
    }
}

/// One line of text as the terminal can show it: breaks and tabs become
/// spaces, other control characters a replacement mark.
pub(crate) fn clean(text: &str) -> String {
    text.chars()
        .map(|ch| match ch {
            '\t' | '\r' | '\n' => ' ',
            ch if ch.is_control() => '�',
            ch => ch,
        })
        .collect()
}

/// [`clean`] that keeps line breaks.
pub(crate) fn terminal_text(text: &str) -> String {
    text.chars()
        .filter_map(|ch| match ch {
            '\n' => Some(ch),
            '\t' => Some(' '),
            '\r' => None,
            ch if ch.is_control() => Some('�'),
            _ => Some(ch),
        })
        .collect()
}

/// A thumb on the right border of a pane whose `len` rows overflow `shown`.
pub(crate) fn scrollbar(
    frame: &mut Frame<'_>,
    pane: Rect,
    (len, top, shown): (usize, usize, u16),
    palette: Palette,
) {
    let shown = usize::from(shown);
    if len <= shown {
        return;
    }
    let mut state = ScrollbarState::new(len.saturating_sub(shown))
        .viewport_content_length(shown)
        .position(top);
    frame.render_stateful_widget(
        Scrollbar::new(ScrollbarOrientation::VerticalRight)
            .begin_symbol(None)
            .end_symbol(None)
            .track_symbol(None)
            .thumb_symbol("┃")
            .thumb_style(palette.violet.remove_modifier(Modifier::DIM)),
        pane.inner(Margin::new(0, 1)),
        &mut state,
    );
}

/// Reports mouse events while `run` runs, and stops on every way out.
/// A view opened from another, as `:bc` from `:tui`, leaves the capture on
/// for the one it returns to.
pub(crate) fn with_mouse<T>(run: impl FnOnce() -> io::Result<T>) -> io::Result<T> {
    if CAPTURES.fetch_add(1, Ordering::AcqRel) == 0
        && let Err(error) = execute!(io::stdout(), EnableMouseCapture)
    {
        CAPTURES.fetch_sub(1, Ordering::AcqRel);
        return Err(error);
    }
    let mut guard = Capture { active: true };
    let result = run();
    let restored = guard.restore();
    result.and_then(|value| restored.map(|()| value))
}

/// How many views report mouse events now.
static CAPTURES: AtomicUsize = AtomicUsize::new(0);

struct Capture {
    active: bool,
}

impl Capture {
    fn restore(&mut self) -> io::Result<()> {
        self.active = false;
        if CAPTURES.fetch_sub(1, Ordering::AcqRel) == 1 {
            execute!(io::stdout(), DisableMouseCapture)?;
        }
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

/// Transitions keyed by where they play: a new one in a slot replaces the
/// one playing there. Without color nothing is played.
pub(crate) struct Transitions<K: Clone + Debug + Default + Ord + 'static> {
    effects: EffectManager<K>,
    enabled: bool,
    last_frame: Option<Instant>,
}

impl<K: Clone + Debug + Default + Ord + 'static> Transitions<K> {
    pub(crate) fn new(enabled: bool) -> Self {
        Self {
            effects: EffectManager::default(),
            enabled,
            last_frame: None,
        }
    }

    pub(crate) const fn enabled(&self) -> bool {
        self.enabled
    }

    pub(crate) fn running(&self) -> bool {
        self.effects.is_running()
    }

    pub(crate) fn play(&mut self, slot: K, effect: Effect, area: Rect) {
        if self.enabled && area.area() > 0 {
            let effect = self.effects.unique(slot, effect.with_area(area));
            self.effects.add_effect(effect);
        }
    }

    pub(crate) fn cancel(&mut self, slot: K) {
        if self.enabled {
            self.effects.cancel_unique_effect(slot);
        }
    }

    /// Plays this frame's part of every transition over what was drawn.
    pub(crate) fn render(&mut self, frame: &mut Frame<'_>, now: Instant) {
        // a transition starts at its first frame, however long the view sat still
        let elapsed =
            (self.last_frame).map_or(Duration::ZERO, |last| now.saturating_duration_since(last));
        let area = frame.area();
        self.effects
            .process_effects(elapsed, frame.buffer_mut(), area);
        self.last_frame = self.effects.is_running().then_some(now);
    }
}

/// Colored text fades in from a muted shade.
pub(crate) fn fade_colored(ms: u32) -> Effect {
    fx::fade_from_fg(Color::Rgb(90, 90, 110), (ms, Interpolation::QuadOut))
        .with_filter(own_colors())
}

/// A row lights up from the left, as where a jump or step lands.
pub(crate) fn sweep(ms: u32) -> Effect {
    sweep_direction(Motion::LeftToRight, ms)
}

/// A row lights up from the right, as when returning along navigation history.
pub(crate) fn sweep_back(ms: u32) -> Effect {
    sweep_direction(Motion::RightToLeft, ms)
}

fn sweep_direction(direction: Motion, ms: u32) -> Effect {
    fx::sweep_in(direction, 12, 0, AMBER, (ms, Interpolation::QuadOut))
}

/// Colored text flashes bright, then returns.
pub(crate) fn flash(ms: u32) -> Effect {
    flash_from(FLASH_FG, ms)
}

/// Colored text flashes from `color`, then returns to its own color.
pub(crate) fn flash_from(color: Color, ms: u32) -> Effect {
    fx::fade_from_fg(color, (ms, Interpolation::QuadOut)).with_filter(own_colors())
}

/// A pane's outer border and title flash from `color` without touching its body.
pub(crate) fn border_flash(color: Color, ms: u32) -> Effect {
    fx::fade_from_fg(color, (ms, Interpolation::QuadOut)).with_filter(CellFilter::AllOf(vec![
        CellFilter::Outer(Margin::new(1, 1)),
        own_colors(),
    ]))
}

/// Colored text breathes smoothly between its own color and `target` until cancelled.
pub(crate) fn pulse(target: Color, ms: u32) -> Effect {
    fx::repeating(fx::ping_pong(
        fx::fade_to_fg(target, (ms, Interpolation::SineInOut)).with_filter(own_colors()),
    ))
}

/// Marks a mutated row with a fading amber dot in its leading gutter while
/// flashing its colored label from amber back to its own color.
pub(crate) fn changed_row(ms: u32) -> Effect {
    let gutter = fx::effect_fn((), (ms, Interpolation::QuadOut), |(), ctx, cells| {
        let alpha = ctx.alpha();
        let glyph = if alpha < 0.35 {
            "◆"
        } else if alpha < 0.7 {
            "•"
        } else if alpha < 0.92 {
            "·"
        } else {
            return;
        };
        let origin_x = ctx.area.x;
        for (pos, cell) in cells {
            if pos.x == origin_x {
                cell.set_symbol(glyph);
                cell.set_fg(AMBER);
            }
        }
    });
    fx::parallel(&[gutter, flash_from(AMBER, ms)])
}

/// Cells that set their own text color: fading the terminal's default
/// color would assume a dark theme.
fn own_colors() -> CellFilter {
    CellFilter::eval_cell(|cell: &Cell| cell.fg != Color::Reset)
}
