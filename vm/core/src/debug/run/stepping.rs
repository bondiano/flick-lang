//! Where a step ends: in the fiber where it began, at a line of the frames it
//! may stop in, and past the package that asked a machine for a decision.

use std::collections::BTreeSet;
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
    }

    pub fn fiber_ended(&mut self, fiber: usize) {
        if self.origin.is_some_and(|origin| origin.fiber == fiber) {
            self.origin = None;
            self.decided = false;
            self.passing = None;
        }
    }

    /// Whether `fiber` is the one a `StepMode::Out` leaves a frame of.
    pub fn leaves_frame_of(&self, fiber: usize) -> bool {
        self.mode == StepMode::Out && self.origin.is_some_and(|origin| origin.fiber == fiber)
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
