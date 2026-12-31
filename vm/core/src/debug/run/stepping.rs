//! Where a step ends: in the fiber where it began, at a line of the frames it
//! may stop in, and past the package that asked a machine for a decision.

use std::collections::BTreeSet;
use std::mem;
use std::sync::Arc;

use flick_core::ir::memory::CodeId;

use super::marks::Position;
use super::{Site, StepMode, StopReason};

#[derive(Debug, Default)]
pub(super) struct Stepping {
    /// The mode the run was last asked to continue in.
    asked: Option<StepMode>,
    mode: StepMode,
    /// Where the step began; `None` once that fiber ended, so that it ends at
    /// the next line of whichever runs.
    origin: Option<Position>,
    /// It began at the decision of a machine.
    decided: bool,
    /// The depth of the frame of the machine package that it passes.
    passing: Option<usize>,
    /// The fiber of `origin` failed, and no frame of it ran since.
    failed: bool,
    /// Its frame is gone without a return.
    lost: bool,
    /// The code of that package, also when no breakpoint needs it any more.
    pub library: Arc<BTreeSet<CodeId>>,
}

impl Stepping {
    pub const fn mode(&self) -> StepMode {
        self.mode
    }

    /// Whether `mode` goes on with the step of the batch before.
    pub fn goes_on(&self, mode: StepMode) -> bool {
        self.asked == Some(mode)
    }

    /// Begins a step in `mode` at `origin`, where the run is, after `stop`.
    pub fn begin(&mut self, mode: StepMode, origin: Option<Position>, stop: Option<&StopReason>) {
        let decided = match stop {
            Some(StopReason::Machine { step, .. }) => Some(step.decision.is_some()),
            _ => None,
        };
        self.asked = Some(mode);
        self.mode = match mode {
            // The whole step is what `Over` goes over: to its decision.
            StepMode::Over if decided == Some(false) => StepMode::Out,
            mode => mode,
        };
        self.origin = origin;
        self.decided = decided == Some(true);
        self.passing = None;
        self.failed = false;
        self.lost = false;
    }

    pub fn fiber_ended(&mut self, fiber: usize) {
        if self.origin.is_some_and(|origin| origin.fiber == fiber) {
            self.origin = None;
            self.decided = false;
            self.passing = None;
        }
    }

    /// A failure of `fiber` unwinds its frames.
    pub fn failed(&mut self, fiber: usize) {
        self.failed |= self.origin.is_some_and(|origin| origin.fiber == fiber);
    }

    /// Whether `site`, which runs next, returns from the frame that a
    /// `StepMode::Out` leaves.
    // shortcut: the arm of an `abort` may run where the frame that it discards
    // was, and then counts as that frame; tell them apart by the class of the
    // operation when a site carries that.
    pub fn leaves(&mut self, site: &Site<'_>, depth: usize) -> bool {
        let Some(origin) = self.origin.filter(|origin| origin.fiber == site.fiber) else {
            return false;
        };
        // What handles a failure runs in the frame that caught it or in a new
        // one above that, where the frame of `origin` may have been.
        if mem::take(&mut self.failed) {
            self.lost |= site.depth < origin.frames + usize::from(site.entry);
        }
        self.mode == StepMode::Out && !self.lost && site.returning && depth == origin.depth
    }

    /// Whether `fiber`, `depth` counted frames deep, still runs the frame that
    /// the step leaves.
    pub fn stays(&self, fiber: usize, depth: usize) -> bool {
        (self.origin).is_some_and(|origin| origin.fiber == fiber && depth >= origin.depth)
    }

    /// Whether the step ends before `site`, `depth` counted frames deep.
    /// `enters` is `None` for code without a line, and else whether the frame
    /// enters that line.
    pub fn ends(&mut self, site: &Site<'_>, depth: usize, enters: Option<bool>) -> bool {
        if self.mode == StepMode::Continue {
            return false;
        }
        let own_fiber = self.origin.is_none_or(|origin| origin.fiber == site.fiber);
        let library = self.decided && self.library.contains(&site.code);
        if own_fiber {
            self.passing = (self.passing)
                .filter(|&passed| depth >= passed)
                .or_else(|| library.then_some(depth));
        }
        let near = own_fiber
            && self.passing.is_none()
            && self.origin.is_none_or(|origin| depth <= origin.depth);
        let ends = match self.mode {
            StepMode::Continue => false,
            // What a function calls may run in a fiber of its own, the handler
            // arm of a stepped `perform` runs in the same one.
            StepMode::Into => {
                enters == Some(true)
                    && !library
                    && (own_fiber || self.asked == Some(StepMode::Into))
            }
            StepMode::Over => enters == Some(true) && near,
            StepMode::Out => {
                enters.is_some() && near && self.origin.is_none_or(|origin| depth < origin.depth)
            }
        };
        if !ends && near && self.mode == StepMode::Over && site.operation.is_some() {
            // The handler arm runs the operation the stepped line performs.
            self.mode = StepMode::Into;
        }
        ends
    }
}
