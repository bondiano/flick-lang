//! The decision to stop before an instruction or on a raised failure.

use std::collections::{BTreeMap, BTreeSet};
use std::mem;
use std::sync::Arc;

use flick_core::ir::memory::{CodeId, MemorySpan};
use flick_core::repl::PrintableValue;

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

/// What the run knows of one frame, by depth.
#[derive(Debug, Clone, Copy)]
struct FrameMark {
    /// The line it last executed. Entering another line stops on a
    /// breakpoint of that line.
    line: Option<Line>,
    /// Whether it is a function of its own rather than a helper its
    /// caller called, which stepping treats as part of the caller.
    counted: bool,
    /// The prologue span of the function it runs, a helper's included.
    prologue: Option<MemorySpan>,
    /// The code it runs.
    code: CodeId,
}

/// The debugger state of one paused or running evaluation.
#[derive(Debug, Default)]
pub struct DebugRun {
    breakpoints: Vec<Armed>,
    break_on_failure: bool,
    lines: Arc<SourceLines>,
    steps: Steps,
    mode: StepMode,
    /// The mode the run was last asked to continue in.
    asked: Option<StepMode>,
    /// The number of counted frames where the current step began.
    origin: usize,
    /// The fiber where it began, until that returns or fails: then a step
    /// goes on in whichever runs.
    origin_fiber: Option<usize>,
    /// The step began at the decision of a machine.
    decided: bool,
    /// The depth of the frame of the machine package that the step passes.
    passing: Option<usize>,
    /// The frames of `fiber`, which runs, and of the others.
    frames: Vec<FrameMark>,
    fiber: usize,
    parked: BTreeMap<usize, Vec<FrameMark>>,
    /// The run continues before the instruction it stopped before.
    resume: bool,
    /// The cause of the failure it last stopped on, or saw elected: unwinding
    /// can put a failure back unelected, and it stops once.
    failure_seen: Option<ObjectId>,
    stop: Option<StopReason>,
    stop_depth: Option<usize>,
    /// The fiber that stopped, unless the instruction it stopped before
    /// ends it.
    stop_fiber: Option<usize>,
    /// What the frame a `StepMode::Out` leaves returned.
    returned: Option<String>,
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
        self.breakpoints = breakpoints;
        self.break_on_failure = break_on_failure;
        self.lines = lines;
    }

    /// Continues after the last stop in `mode`.
    pub fn resume(&mut self, mode: StepMode) {
        if self.stop.is_none() && self.asked == Some(mode) {
            // Another batch of the same step.
            return;
        }
        self.asked = Some(mode);
        self.returned = None;
        let stop = self.stop.take();
        let decided = match &stop {
            Some(StopReason::Machine { step, .. }) => Some(step.decision.is_some()),
            _ => None,
        };
        self.mode = match mode {
            // The whole step is what `Over` goes over: to its decision.
            StepMode::Over if decided == Some(false) => StepMode::Out,
            mode => mode,
        };
        self.decided = decided == Some(true) && self.stop_fiber.is_some();
        self.passing = None;
        self.origin = self.stop_depth.unwrap_or(usize::MAX);
        self.origin_fiber = self.stop_fiber;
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

    /// Whether a return should be recorded: stepping out reports the value
    /// the frame it leaves returns, the last return before the stop.
    pub fn wants_return(&self) -> bool {
        self.mode == StepMode::Out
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
        self.mode != StepMode::Continue || !self.breakpoints.is_empty()
    }

    fn line_of(&self, span: MemorySpan) -> Line {
        match self.lines.get(&span.file) {
            Some(starts) => (
                span.file,
                u32::try_from(starts.partition_point(|&start| start <= span.start)).unwrap_or(0),
            ),
            None => (span.file, span.start),
        }
    }

    fn depth(&self) -> usize {
        self.frames.iter().filter(|frame| frame.counted).count()
    }

    fn halt(&mut self, reason: StopReason, fiber: Option<usize>) -> bool {
        self.stop = Some(reason);
        self.stop_depth = Some(self.depth());
        self.stop_fiber = fiber;
        true
    }

    /// Brings the frame marks to the stack of `site`. `helper` tells whether
    /// the frame at a depth the run has not seen runs a generated helper.
    fn track(&mut self, site: &Site<'_>, helper: impl Fn(usize) -> bool) {
        if site.fiber != self.fiber {
            let frames = self.parked.remove(&site.fiber).unwrap_or_default();
            let left = mem::replace(&mut self.frames, frames);
            if !left.is_empty() {
                self.parked.insert(self.fiber, left);
            }
            self.fiber = site.fiber;
        }
        let depth = site.depth;
        let seen = self.frames.len();
        self.frames.truncate(depth);
        while self.frames.len() + 1 < depth {
            let counted = !helper(self.frames.len());
            self.frames.push(FrameMark {
                line: None,
                counted,
                prologue: None,
                code: site.code,
            });
        }
        let own = FrameMark {
            line: None,
            counted: !site.helper,
            prologue: site.prologue,
            code: site.code,
        };
        if site.entry {
            // A frame seen at this depth before was replaced by a tail call;
            // otherwise this one was called by the frame below.
            let replaced = (seen >= depth).then(|| self.frames.pop()).flatten();
            let caller = self.frames.last().copied();
            let mark = match (site.helper, replaced, caller) {
                (false, _, _) | (true, None, None) => own,
                // Another turn of a loop enters its lines again.
                (true, Some(replaced), _) if replaced.code == site.code => FrameMark {
                    line: None,
                    ..replaced
                },
                (true, Some(replaced), _) => FrameMark {
                    code: site.code,
                    ..replaced
                },
                (true, None, Some(caller)) => FrameMark {
                    counted: false,
                    code: site.code,
                    ..caller
                },
            };
            self.frames.push(mark);
        } else if self.frames.len() < depth {
            self.frames.push(own);
        }
    }

    /// Decides whether to stop before the instruction at `site`. `read` views
    /// a value of its frame.
    pub fn before(
        &mut self,
        site: &Site<'_>,
        helper: impl Fn(usize) -> bool,
        read: impl Fn(FrameValue) -> Option<PrintableValue>,
    ) -> bool {
        self.track(site, helper);
        let ends = site.returning && site.depth == 1;
        let stays = (!ends).then_some(site.fiber);
        let top = *self.frames.last().expect("a running frame");
        // Generated code of a function or of its helpers carries the
        // function's own span; only its expressions are places to stop.
        let span =
            (site.span).filter(|&span| Some(span) != site.prologue && Some(span) != top.prologue);
        let line = span.map(|span| self.line_of(span));
        let entering = line.is_some_and(|line| {
            let mark = &mut self.frames.last_mut().expect("a running frame").line;
            let entering = *mark != Some(line);
            *mark = Some(line);
            entering
        });
        if let Some(stop) = self.steps.before(&self.breakpoints, site, span, read) {
            return self.halt(stop, stays);
        }
        if let Some(id) = self.breakpoint_at(site, span, entering) {
            return self.halt(StopReason::Breakpoint(id), stays);
        }
        let depth = self.depth();
        let own_fiber = self.origin_fiber.is_none_or(|fiber| fiber == site.fiber);
        let passing = own_fiber && self.passes(site.code, depth);
        let near = own_fiber && !passing && depth <= self.origin;
        let step = match self.mode {
            StepMode::Continue => false,
            StepMode::Into => entering && !passing,
            StepMode::Over => entering && near,
            StepMode::Out => line.is_some() && near && depth < self.origin,
        };
        if step {
            return self.halt(StopReason::Step, stays);
        }
        if site.operation.is_some() && self.mode == StepMode::Over && near {
            // The handler arm runs the operation the stepped line performs.
            self.mode = StepMode::Into;
        }
        if ends {
            self.frames.clear();
            self.leave(site.fiber);
        }
        false
    }

    /// Whether a step from the decision of a chart runs in the machine
    /// package, which asked for it, or in what that calls.
    fn passes(&mut self, code: CodeId, depth: usize) -> bool {
        if self.passing.is_some_and(|passed| depth < passed) {
            self.passing = None;
        }
        if self.decided && self.passing.is_none() {
            let library = self.breakpoints.iter().any(|armed| match armed {
                Armed::Machine { code: machine, .. } => machine.is_library(code),
                _ => false,
            });
            self.passing = library.then_some(depth);
        }
        self.passing.is_some()
    }

    /// Lets a step that began in `fiber`, which ends, go on in another.
    fn leave(&mut self, fiber: usize) {
        if self.origin_fiber == Some(fiber) {
            self.origin_fiber = None;
            self.decided = false;
            self.passing = None;
        }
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

    /// Decides whether to stop on a failure raised since the last check,
    /// before any frame unwinds for it.
    pub fn on_failure(&mut self, cause: ObjectId, defect: bool) -> bool {
        if !self.break_on_failure || self.failure_seen == Some(cause) {
            return false;
        }
        self.failure_seen = Some(cause);
        self.halt(StopReason::Failure { defect }, Some(self.fiber))
    }

    /// Records the cause a failure of `fiber` was elected to, which it
    /// already saw.
    pub fn saw_failure(&mut self, cause: ObjectId, fiber: usize) {
        self.failure_seen = Some(cause);
        self.steps.unwound(fiber);
        self.leave(fiber);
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
        let at = |fiber, start, returning| Site {
            returning,
            fiber,
            ..site(1, false, start, 1)
        };
        let stops = |run: &mut DebugRun, site| run.before(&site, |_| false, |_| None);
        for fails in [false, true] {
            let mut run = DebugRun::default();
            run.arm(vec![], false, lines());
            run.resume(StepMode::Into);
            assert!(stops(&mut run, at(1, 1, false)));
            run.resume(StepMode::Over);
            assert!(run.take_resume());
            assert!(!stops(&mut run, at(2, 1, false)), "another fiber");
            run.resume(StepMode::Over);
            assert!(!stops(&mut run, at(2, 11, false)), "nor in the next batch");
            assert!(!stops(&mut run, at(1, 2, !fails)), "the same line");
            if fails {
                run.saw_failure(ObjectId::for_tests(1), 1);
            }
            assert!(stops(&mut run, at(2, 21, false)), "the fiber ended");
        }
    }

    #[test]
    fn a_failure_stops_once() {
        let mut run = DebugRun::default();
        run.arm(vec![], true, lines());
        let (first, second) = (ObjectId::for_tests(1), ObjectId::for_tests(2));
        assert!(run.on_failure(first, false));
        assert_eq!(run.stop(), Some(&StopReason::Failure { defect: false }));
        run.resume(StepMode::Continue);
        assert!(!run.on_failure(first, false), "the same failure stops once");
        run.saw_failure(second, 1);
        assert!(!run.on_failure(second, false), "nor once elected");
        assert!(
            run.on_failure(ObjectId::for_tests(3), true),
            "a later failure stops"
        );
    }
}
