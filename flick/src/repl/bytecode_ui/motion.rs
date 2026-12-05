//! Which transition answers which change of the inspector: the screen
//! settles in when it opens, a new view or profile settles into the body,
//! a new function fades its colored tokens in, a followed reference sweeps
//! the row it lands on, and a notice flashes.

use std::mem;
use std::time::Instant;

use ratatui::Frame;

use super::model::{Mode, Model};
use super::view::Areas;
use crate::repl::tui::kit::{Transitions, fade_colored, flash, reveal, sweep};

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
struct Glance {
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
    transitions: Transitions<Slot>,
    opening: bool,
    before: Option<Glance>,
}

impl Motion {
    pub(super) fn new(enabled: bool) -> Self {
        Self {
            transitions: Transitions::new(enabled),
            opening: enabled,
            before: None,
        }
    }

    /// Whether the next frames still move, so the loop draws them unasked.
    pub(super) fn running(&self) -> bool {
        self.transitions.running() || self.opening || self.before.is_some()
    }

    /// Remembers the model before an update; the next frame animates what changed.
    pub(super) fn before(&mut self, model: &Model<'_>) {
        if self.transitions.enabled() && self.before.is_none() {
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
        if mem::take(&mut self.opening) {
            self.transitions.play(Slot::Body, reveal(280), frame.area());
        }
        if let Some(before) = self.before.take() {
            self.react(&before, &Glance::of(model), areas);
        }
        self.transitions.render(frame, now);
    }

    fn react(&mut self, before: &Glance, after: &Glance, areas: &Areas) {
        if before.mode != after.mode
            || before.pool_tab != after.pool_tab
            || before.release != after.release
        {
            self.transitions.play(Slot::Body, reveal(200), areas.body);
        } else if after.mode == Mode::Code && before.function != after.function {
            self.transitions
                .play(Slot::Code, fade_colored(180), areas.code);
        }
        if before.history != after.history
            && let Some(row) = areas.selected
        {
            self.transitions.play(Slot::Target, sweep(300), row);
        }
        if after.notice.is_some() && before.notice != after.notice {
            self.transitions
                .play(Slot::Notice, flash(320), areas.notice);
        }
    }
}
