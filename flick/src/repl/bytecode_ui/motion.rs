//! Which micro-animation answers which action of the bytecode inspector:
//! a new function fades its colored tokens in, a followed reference sweeps
//! the row it lands on (and Backspace sweeps in reverse), a search hit sweeps
//! the matched function row, cycling targets flashes the chosen target,
//! profile/scope toggles flash their badges, and notices flash.

use std::time::Instant;

use ratatui::Frame;

use super::model::{Mode, Model};
use super::view::Areas;
use crate::repl::tui::kit::{Transitions, fade_colored, flash, sweep, sweep_back};
use crate::repl::view::ViewScope;

// EffectManager's derived Default asks its key for one
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
enum Slot {
    #[default]
    Code,
    Target,
    Found,
    Notice,
    DetailTarget,
    Profile,
    Scope,
    ScopeButton,
}

/// What micro-animations answer: the in-place state changes the user triggers.
#[derive(Clone, PartialEq, Eq)]
struct Glance {
    mode: Mode,
    scope: ViewScope,
    release: bool,
    function: Option<usize>,
    instruction_pc: Option<usize>,
    reference: usize,
    history: usize,
    find_hits: u64,
    notice: Option<String>,
}

impl Glance {
    fn of(model: &Model<'_>) -> Self {
        Self {
            mode: model.mode,
            scope: model.scope,
            release: model.view.release,
            function: model.function().map(|f| f.index),
            instruction_pc: model.instruction().map(|i| i.pc),
            reference: model.reference,
            history: model.history.len(),
            find_hits: model.find_hits,
            notice: model.notice.clone(),
        }
    }
}

pub(super) struct Motion {
    transitions: Transitions<Slot>,
    before: Option<Glance>,
}

impl Motion {
    pub(super) fn new(enabled: bool) -> Self {
        Self {
            transitions: Transitions::new(enabled),
            before: None,
        }
    }

    /// Whether the next frames still move, so the loop draws them unasked.
    pub(super) fn running(&self) -> bool {
        self.transitions.running() || self.before.is_some()
    }

    /// Remembers the model before an update; the next frame animates what changed.
    pub(super) fn before(&mut self, model: &Model<'_>) {
        if self.transitions.enabled() && self.before.is_none() {
            self.before = Some(Glance::of(model));
        }
    }

    /// Plays this frame's part of every animation over what the view drew.
    pub(super) fn render(
        &mut self,
        frame: &mut Frame<'_>,
        model: &Model<'_>,
        areas: &Areas,
        now: Instant,
    ) {
        if let Some(before) = self.before.take() {
            self.react(&before, &Glance::of(model), areas);
        }
        self.transitions.render(frame, now);
    }

    fn react(&mut self, before: &Glance, after: &Glance, areas: &Areas) {
        if before.mode == Mode::Code
            && after.mode == Mode::Code
            && before.function != after.function
        {
            self.transitions
                .play(Slot::Code, fade_colored(180), areas.code);
        }
        if after.history > before.history
            && let Some(row) = areas.selected
        {
            self.transitions.play(Slot::Target, sweep(300), row);
        } else if after.history < before.history
            && let Some(row) = areas.selected
        {
            self.transitions.play(Slot::Target, sweep_back(300), row);
        }
        if after.find_hits != before.find_hits
            && let Some(row) = areas.selected_function
        {
            self.transitions.play(Slot::Found, sweep(260), row);
        }
        if before.mode == Mode::Code
            && after.mode == Mode::Code
            && before.function == after.function
            && before.instruction_pc == after.instruction_pc
            && before.reference != after.reference
        {
            self.transitions
                .play(Slot::Notice, flash(280), areas.notice);
            if let Some(row) = areas.detail_target {
                self.transitions.play(Slot::DetailTarget, flash(280), row);
            }
        }
        if before.release != after.release
            && let Some(chip) = areas.profile_chip
        {
            self.transitions.play(Slot::Profile, flash(360), chip);
        }
        if before.scope != after.scope {
            if let Some(chip) = areas.scope_chip {
                self.transitions.play(Slot::Scope, flash(320), chip);
            }
            if let Some(button) = areas.scope_button {
                self.transitions.play(Slot::ScopeButton, flash(320), button);
            }
        }
        if after.notice.is_some() && before.notice != after.notice {
            self.transitions
                .play(Slot::Notice, flash(320), areas.notice);
        }
    }
}
