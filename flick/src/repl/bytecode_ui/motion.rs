//! Short transitions of the inspector, drawn with tachyonfx over the frame
//! the view made. Only with color: without it, nothing moves.
//!
//! Text in the terminal's own color is revealed character by character, so
//! light and dark themes look the same; color fades touch only rows that
//! bring their own colors, the selected row and the notice.

use std::mem;
use std::time::{Duration, Instant};

use ratatui::Frame;
use ratatui::buffer::Cell;
use ratatui::layout::Rect;
use ratatui::style::Color;
use tachyonfx::{CellFilter, Effect, EffectManager, Interpolation, Motion as Sweep, fx};

use super::model::{Mode, Model};
use super::view::{AMBER, Areas};

// EffectManager's derived Default asks its key for one
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
enum Slot {
    #[default]
    Body,
    Code,
    Target,
    Notice,
}

/// What a transition answers: the parts of the model the user sees change.
#[derive(Clone, PartialEq, Eq)]
pub(super) struct Glance {
    mode: Mode,
    pool_tab: usize,
    release: bool,
    function: Option<usize>,
    history: usize,
    notice: Option<String>,
}

impl Glance {
    fn of(model: &Model<'_>) -> Self {
        Self {
            mode: model.mode,
            pool_tab: model.pool_tab,
            release: model.view.release,
            function: model.function().map(|f| f.index),
            history: model.history.len(),
            notice: model.notice.clone(),
        }
    }
}

pub(super) struct Motion {
    effects: EffectManager<Slot>,
    enabled: bool,
    opening: bool,
    before: Option<Glance>,
    last_frame: Option<Instant>,
}

impl Motion {
    pub(super) fn new(enabled: bool) -> Self {
        Self {
            effects: EffectManager::default(),
            enabled,
            opening: enabled,
            before: None,
            last_frame: None,
        }
    }

    /// Whether the next frames still move, so the loop draws them unasked.
    pub(super) fn running(&self) -> bool {
        self.effects.is_running() || self.opening || self.before.is_some()
    }

    /// Remembers the model before an update; the next frame animates what changed.
    pub(super) fn before(&mut self, model: &Model<'_>) {
        if self.enabled && self.before.is_none() {
            self.before = Some(Glance::of(model));
        }
    }

    /// Plays this frame's part of every transition over what the view drew.
    pub(super) fn render(
        &mut self,
        frame: &mut Frame<'_>,
        model: &Model<'_>,
        areas: &Areas,
        now: Instant,
    ) {
        if !self.enabled {
            return;
        }
        if mem::take(&mut self.opening) {
            self.play(
                Slot::Body,
                fx::coalesce((280, Interpolation::QuadOut)),
                frame.area(),
            );
        }
        if let Some(before) = self.before.take() {
            self.react(&before, &Glance::of(model), areas);
        }
        // a transition starts at its first frame, however long the inspector sat still
        let elapsed = self
            .last_frame
            .map_or(Duration::ZERO, |last| now.saturating_duration_since(last));
        let area = frame.area();
        self.effects
            .process_effects(elapsed, frame.buffer_mut(), area);
        self.last_frame = self.effects.is_running().then_some(now);
    }

    fn react(&mut self, before: &Glance, after: &Glance, areas: &Areas) {
        if before.mode != after.mode
            || before.pool_tab != after.pool_tab
            || before.release != after.release
        {
            self.play(
                Slot::Body,
                fx::coalesce((200, Interpolation::QuadOut)),
                areas.body,
            );
        } else if after.mode == Mode::Code && before.function != after.function {
            let fade = fx::fade_from_fg(Color::Rgb(90, 90, 110), (180, Interpolation::QuadOut))
                .with_filter(own_colors());
            self.play(Slot::Code, fade, areas.code);
        }
        if before.history != after.history
            && let Some(row) = areas.selected
        {
            let sweep = fx::sweep_in(
                Sweep::LeftToRight,
                12,
                0,
                AMBER,
                (300, Interpolation::QuadOut),
            );
            self.play(Slot::Target, sweep, row);
        }
        if after.notice.is_some() && before.notice != after.notice {
            let flash = fx::fade_from_fg(Color::Rgb(255, 245, 210), (320, Interpolation::QuadOut))
                .with_filter(own_colors());
            self.play(Slot::Notice, flash, areas.notice);
        }
    }

    fn play(&mut self, slot: Slot, effect: Effect, area: Rect) {
        let effect = self.effects.unique(slot, effect.with_area(area));
        self.effects.add_effect(effect);
    }
}

/// Cells that set their own text color: fading the terminal's default
/// color would assume a dark theme.
fn own_colors() -> CellFilter {
    CellFilter::eval_cell(|cell: &Cell| cell.fg != Color::Reset)
}
