//! The decision to stop before an instruction or on a raised failure.

mod marks;
mod stepping;

use std::collections::{BTreeMap, BTreeSet};
use std::mem;
use std::sync::Arc;

use flick_core::ir::memory::{CodeId, MemorySpan};
use flick_core::repl::PrintableValue;

use marks::Marks;
use stepping::Stepping;

use super::machine::Steps;
use super::{BreakpointId, FrameValue, MachineCode, StepMode, StopReason};
use crate::heap::ObjectId;

/// Line starts (byte offsets, ascending, the first `0`) of each source file.
pub type SourceLines = BTreeMap<u32, Arc<[u32]>>;

/// A breakpoint resolved against the program a run executes.
#[derive(Debug, Clone)]
pub enum Armed {
    Function {
        id: BreakpointId,
        codes: BTreeSet<CodeId>,
    },
    /// The byte range `start..end` of a line of `file`, in `codes`.
    Line {
        id: BreakpointId,
        codes: BTreeSet<CodeId>,
        file: u32,
        start: u32,
        end: u32,
    },
    Operation {
        id: BreakpointId,
        effect: String,
        op: String,
    },
    Machine {
        id: BreakpointId,
        code: MachineCode,
        refused: bool,
    },
}

/// A source line, or a span start where the session knows no lines.
type Line = (u32, u32);

/// What a tier is about to execute in its top frame.
pub struct Site<'a> {
    pub code: CodeId,
    /// A generated helper, which belongs to the function that calls it.
    pub helper: bool,
    /// The function's first instruction.
    pub entry: bool,
    /// The instruction returns from the function.
    pub returning: bool,
    pub span: Option<MemorySpan>,
    /// The span of the function's prologue, which is no place to stop.
    pub prologue: Option<MemorySpan>,
    pub fiber: usize,
    /// The number of frames of the fiber, the top one included.
    pub depth: usize,
    /// The effect and operation of a `perform`.
    pub operation: Option<(&'a str, &'a str)>,
}

/// The debugger state of one paused or running evaluation.
#[derive(Debug, Default)]
pub struct DebugRun {
    breakpoints: Vec<Armed>,
    break_on_failure: bool,
    lines: Arc<SourceLines>,
    steps: Steps,
    stepping: Stepping,
    marks: Marks,
    /// The run continues before the instruction it stopped before.
    resume: bool,
    /// The cause of the failure it last stopped on, or saw elected: unwinding
    /// can put a failure back unelected, and it stops once.
    failure_seen: Option<ObjectId>,
    stop: Option<StopReason>,
    /// The instruction it runs next returns from the frame that a
    /// `StepMode::Out` leaves.
    leaves: bool,
    /// What that frame returned.
    returned: Option<String>,
}

fn line_of(lines: &SourceLines, span: MemorySpan) -> Line {
    match lines.get(&span.file) {
        Some(starts) => (
            span.file,
            u32::try_from(starts.partition_point(|&start| start <= span.start)).unwrap_or(0),
        ),
        None => (span.file, span.start),
    }
}

impl DebugRun {
    /// Replaces what the run stops on; its position and step stay.
    pub fn arm(
        &mut self,
        breakpoints: Vec<Armed>,
        break_on_failure: bool,
        lines: Arc<SourceLines>,
    ) {
        self.steps.retain(&breakpoints);
        let library = breakpoints.iter().find_map(|armed| match armed {
            Armed::Machine { code, .. } => Some(code.library()),
            _ => None,
        });
        if let Some(library) = library {
            self.stepping.library = Arc::clone(library);
        }
        self.breakpoints = breakpoints;
        self.break_on_failure = break_on_failure;
        self.lines = lines;
    }

    /// Continues after the last stop in `mode`.
    pub fn resume(&mut self, mode: StepMode) {
        let stop = self.stop.take();
        if stop.is_none() && self.stepping.goes_on(mode) {
            return;
        }
        self.returned = None;
        (self.stepping).begin(mode, self.marks.position(), stop.as_ref());
        self.resume = matches!(
            stop,
            Some(StopReason::Breakpoint(_) | StopReason::Step | StopReason::Machine { .. })
        );
    }

    /// Whether the run resumes before the instruction it stopped before,
    /// which runs next without a check and without paying its step again.
    pub fn resuming(&self) -> bool {
        self.resume
    }

    pub fn take_resume(&mut self) -> bool {
        mem::take(&mut self.resume)
    }

    /// Whether the return that [`Self::before`] was asked of last is of the
    /// frame that the step leaves, whose value it reports.
    pub const fn wants_return(&self) -> bool {
        self.leaves
    }

    pub fn set_returned(&mut self, text: Option<String>) {
        self.returned = text;
    }

    /// The value the frame a `StepMode::Out` left returned, in Flick syntax.
    pub fn returned(&self) -> Option<&str> {
        self.returned.as_deref()
    }

    /// The stop the last batch of steps ended on, if any.
    pub const fn stop(&self) -> Option<&StopReason> {
        self.stop.as_ref()
    }

    /// Whether a native region must run as bytecode, which every stop
    /// sees. Stepping must, and so must any region while a breakpoint is set.
    // shortcut: every region bails out while any breakpoint is set, not only
    // a region whose code has one; compute the codes each region reaches when
    // debugging native code needs its speed.
    pub fn blocks_native(&self) -> bool {
        self.stepping.mode() != StepMode::Continue || !self.breakpoints.is_empty()
    }

    fn halt(&mut self, reason: StopReason) -> bool {
        self.stop = Some(reason);
        true
    }

    /// Decides whether to stop before the instruction at `site`. `read` views
    /// a value of its frame.
    pub fn before(
        &mut self,
        site: &Site<'_>,
        helper: impl Fn(usize) -> bool,
        read: impl Fn(FrameValue) -> Option<PrintableValue>,
    ) -> bool {
        let top = self.marks.track(site, helper);
        // Generated code of a function or of its helpers carries the
        // function's own span; only its expressions are places to stop.
        let prologue = top.prologue;
        let span =
            (site.span).filter(|&span| Some(span) != site.prologue && Some(span) != prologue);
        let line = span.map(|span| line_of(&self.lines, span));
        // A frame seen first in the middle may stand at the start of its line
        // as well: a breakpoint does not miss that, and a step goes on.
        let midway = line.is_some() && mem::take(&mut top.midway);
        let enters = line.map(|line| top.line.replace(line) != Some(line));
        let depth = self.marks.position().map_or(0, |at| at.depth);
        self.leaves = self.stepping.leaves(site, depth);
        if self.stepping.stays(site.fiber, depth) {
            self.returned = None;
        }
        if let Some(stop) = self.steps.before(&self.breakpoints, site, span, read) {
            return self.halt(stop);
        }
        if let Some(id) = self.breakpoint_at(site, span, enters == Some(true)) {
            return self.halt(StopReason::Breakpoint(id));
        }
        let enters = enters.map(|enters| enters && !midway);
        self.stepping.ends(site, depth, enters) && self.halt(StopReason::Step)
    }

    fn breakpoint_at(
        &self,
        site: &Site<'_>,
        span: Option<MemorySpan>,
        entering: bool,
    ) -> Option<BreakpointId> {
        self.breakpoints.iter().find_map(|armed| match armed {
            Armed::Function { id, codes } => {
                (site.entry && !site.helper && codes.contains(&site.code)).then_some(*id)
            }
            Armed::Line {
                id,
                codes,
                file,
                start,
                end,
            } => span
                .filter(|span| entering && span.file == *file && codes.contains(&site.code))
                .is_some_and(|span| (*start..*end).contains(&span.start))
                .then_some(*id),
            // `Console` names `Host.Console` too: an effect by its last segments.
            Armed::Operation { id, effect, op } => site
                .operation
                .is_some_and(|(e, o)| {
                    o == op
                        && e.strip_suffix(effect.as_str())
                            .is_some_and(|rest| rest.is_empty() || rest.ends_with('.'))
                })
                .then_some(*id),
            Armed::Machine { .. } => None,
        })
    }

    /// Decides whether to stop on a failure raised in `fiber` since the last
    /// check, before any frame unwinds for it.
    pub fn on_failure(&mut self, cause: ObjectId, defect: bool, fiber: usize) -> bool {
        if !self.break_on_failure || self.failure_seen == Some(cause) {
            return false;
        }
        self.failure_seen = Some(cause);
        self.marks.switch(fiber);
        self.halt(StopReason::Failure { defect })
    }

    /// Records the cause a failure of `fiber` was elected to, which it
    /// already saw.
    pub fn saw_failure(&mut self, cause: ObjectId, fiber: usize) {
        self.failure_seen = Some(cause);
        self.steps.unwound(fiber);
        self.stepping.failed(fiber);
    }

    /// `fiber` returned, failed or was interrupted, and runs no more.
    pub fn fiber_ended(&mut self, fiber: usize) {
        self.steps.fiber_ended(fiber);
        self.marks.fiber_ended(fiber);
        self.stepping.fiber_ended(fiber);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn span(start: u32) -> MemorySpan {
        MemorySpan {
            file: 0,
            start,
            end: start + 1,
        }
    }

    fn site(code: CodeId, entry: bool, start: u32, depth: usize) -> Site<'static> {
        Site {
            code,
            helper: false,
            entry,
            returning: false,
            span: Some(span(start)),
            prologue: None,
            fiber: 1,
            depth,
            operation: None,
        }
    }

    fn lines() -> Arc<SourceLines> {
        Arc::new(BTreeMap::from([(0, Arc::from([0, 10, 20]))]))
    }

    #[test]
    fn a_step_that_begins_within_a_line_ends_at_the_next_one() {
        let mut run = DebugRun::default();
        run.arm(Vec::new(), false, lines());
        run.resume(StepMode::Into);
        assert!(!run.before(&site(7, false, 12, 1), |_| false, |_| None));
        assert!(!run.before(&site(7, false, 14, 1), |_| false, |_| None));
        assert!(run.before(&site(7, false, 20, 1), |_| false, |_| None));
        // another turn of a loop on one line enters it
        let mut run = DebugRun::default();
        run.arm(Vec::new(), false, lines());
        run.resume(StepMode::Into);
        assert!(!run.before(&site(7, false, 12, 1), |_| false, |_| None));
        assert!(run.before(&site(7, true, 10, 1), |_| false, |_| None));
    }

    #[test]
    fn a_line_breakpoint_stops_once_per_frame_that_enters_the_line() {
        let mut run = DebugRun::default();
        let line = Armed::Line {
            id: 1,
            codes: BTreeSet::from([7]),
            file: 0,
            start: 10,
            end: 20,
        };
        run.arm(vec![line], false, lines());
        assert!(!run.before(&site(7, true, 2, 1), |_| false, |_| None));
        assert!(run.before(&site(7, false, 11, 1), |_| false, |_| None));
        run.resume(StepMode::Continue);
        assert!(run.take_resume(), "the stopped instruction runs unchecked");
        assert!(
            !run.before(&site(7, false, 15, 1), |_| false, |_| None),
            "the same line goes on"
        );
        assert!(
            run.before(&site(7, false, 12, 2), |_| false, |_| None),
            "a recursive call enters it"
        );
        run.resume(StepMode::Continue);
        assert!(run.take_resume());
        assert!(
            !run.before(&site(7, false, 16, 1), |_| false, |_| None),
            "the caller is still on it"
        );
    }

    #[test]
    fn a_line_breakpoint_set_in_a_running_frame_does_not_miss_its_line() {
        let mut run = DebugRun::default();
        let line = Armed::Line {
            id: 1,
            codes: BTreeSet::from([7]),
            file: 0,
            start: 10,
            end: 20,
        };
        run.arm(vec![line], false, lines());
        assert!(run.before(&site(7, false, 10, 1), |_| false, |_| None));
        run.resume(StepMode::Continue);
        assert!(run.take_resume());
        assert!(!run.before(&site(7, false, 14, 1), |_| false, |_| None));
    }

    #[test]
    fn stepping_over_skips_deeper_frames_and_out_stops_in_the_caller() {
        let mut run = DebugRun::default();
        run.arm(vec![], false, lines());
        run.resume(StepMode::Into);
        assert!(run.before(&site(1, true, 1, 1), |_| false, |_| None));
        run.resume(StepMode::Over);
        assert!(run.take_resume());
        assert!(
            !run.before(&site(2, true, 1, 2), |_| false, |_| None),
            "a callee's line is skipped"
        );
        assert!(run.before(&site(1, false, 11, 1), |_| false, |_| None));
        run.resume(StepMode::Into);
        assert!(run.take_resume());
        assert!(
            run.before(&site(3, true, 21, 2), |_| false, |_| None),
            "into enters the callee"
        );
        run.resume(StepMode::Out);
        assert!(run.take_resume());
        assert!(!run.before(&site(3, false, 22, 2), |_| false, |_| None));
        assert!(run.before(&site(1, false, 12, 1), |_| false, |_| None));
    }

    #[test]
    fn a_step_stays_in_its_fiber_until_that_ends() {
        let mut run = DebugRun::default();
        run.arm(vec![], false, lines());
        let stops = |run: &mut DebugRun, fiber, start| {
            let site = Site {
                fiber,
                ..site(1, false, start, 1)
            };
            run.before(&site, |_| false, |_| None)
        };
        run.resume(StepMode::Into);
        assert!(run.before(&site(1, true, 1, 1), |_| false, |_| None));
        run.resume(StepMode::Over);
        assert!(run.take_resume());
        assert!(!stops(&mut run, 2, 1), "another fiber");
        run.resume(StepMode::Over);
        assert!(!stops(&mut run, 2, 11), "nor in the next batch");
        run.saw_failure(ObjectId::for_tests(1), 1);
        assert!(!stops(&mut run, 2, 1), "it may catch the failure");
        run.fiber_ended(1);
        assert!(stops(&mut run, 2, 21), "the fiber ended");
    }

    #[test]
    fn a_step_asked_for_between_batches_begins_where_the_run_is() {
        let mut run = DebugRun::default();
        run.arm(vec![], false, lines());
        let stops = |run: &mut DebugRun, fiber, start| {
            let site = Site {
                fiber,
                ..site(1, false, start, 1)
            };
            run.before(&site, |_| false, |_| None)
        };
        run.resume(StepMode::Into);
        assert!(run.before(&site(1, true, 1, 1), |_| false, |_| None));
        run.resume(StepMode::Continue);
        assert!(run.take_resume());
        assert!(!stops(&mut run, 2, 1));
        run.resume(StepMode::Over);
        assert!(!stops(&mut run, 1, 11), "the fiber of the last stop");
        assert!(stops(&mut run, 2, 11));
    }

    #[test]
    fn a_step_over_a_perform_stays_in_its_fiber() {
        let mut run = DebugRun::default();
        run.arm(vec![], false, lines());
        run.resume(StepMode::Into);
        assert!(run.before(&site(1, true, 1, 1), |_| false, |_| None));
        run.resume(StepMode::Over);
        let perform = Site {
            operation: Some(("Ask", "ask")),
            ..site(1, false, 2, 1)
        };
        assert!(!run.before(&perform, |_| false, |_| None));
        let other = Site {
            fiber: 2,
            ..site(3, true, 1, 1)
        };
        assert!(!run.before(&other, |_| false, |_| None), "another fiber");
        let arm = site(2, true, 11, 2);
        assert!(run.before(&arm, |_| false, |_| None), "the handler arm");
    }

    #[test]
    fn a_failure_stops_once() {
        let mut run = DebugRun::default();
        run.arm(vec![], true, lines());
        let (first, second) = (ObjectId::for_tests(1), ObjectId::for_tests(2));
        assert!(run.on_failure(first, false, 1));
        assert_eq!(run.stop(), Some(&StopReason::Failure { defect: false }));
        run.resume(StepMode::Continue);
        assert!(
            !run.on_failure(first, false, 1),
            "the same failure stops once"
        );
        run.saw_failure(second, 1);
        assert!(!run.on_failure(second, false, 1), "nor once elected");
        assert!(
            run.on_failure(ObjectId::for_tests(3), true, 1),
            "a later failure stops"
        );
    }
}
