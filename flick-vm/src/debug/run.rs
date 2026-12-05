//! The decision to stop before an instruction or on a raised failure.

use std::collections::{BTreeMap, BTreeSet};
use std::mem;
use std::sync::Arc;

use flick_core::ir::memory::{CodeId, MemorySpan};

use super::{BreakpointId, StepMode, StopReason};
use crate::tier0::ObjectId;

/// Line starts (byte offsets, ascending, the first `0`) of each source file.
pub(crate) type SourceLines = BTreeMap<u32, Arc<[u32]>>;

/// A breakpoint resolved against the program a run executes.
#[derive(Debug, Clone)]
pub(crate) enum Armed {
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
}

/// A source line, or a span start where the session knows no lines.
type Line = (u32, u32);

/// What a tier is about to execute in its top frame.
pub(crate) struct Site<'a> {
    pub(crate) code: CodeId,
    /// A generated helper, which belongs to the function that calls it.
    pub(crate) helper: bool,
    /// The function's first instruction.
    pub(crate) entry: bool,
    pub(crate) span: Option<MemorySpan>,
    /// The span of the function's prologue, which is no place to stop.
    pub(crate) prologue: Option<MemorySpan>,
    /// The number of frames, the top one included.
    pub(crate) depth: usize,
    /// The effect and operation of a `perform`.
    pub(crate) operation: Option<(&'a str, &'a str)>,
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
pub(crate) struct DebugRun {
    breakpoints: Vec<Armed>,
    break_on_failure: bool,
    lines: Arc<SourceLines>,
    mode: StepMode,
    /// The number of counted frames where the current step began.
    origin: usize,
    frames: Vec<FrameMark>,
    /// The run continues before the instruction it stopped before.
    resume: bool,
    /// The cause of the failure it last stopped on, or saw elected: unwinding
    /// can put a failure back unelected, and it stops once.
    failure_seen: Option<ObjectId>,
    stop: Option<StopReason>,
    stop_depth: Option<usize>,
    /// What the frame a `StepMode::Out` leaves returned.
    returned: Option<String>,
}

impl DebugRun {
    /// Replaces what the run stops on; its position and step stay.
    pub(crate) fn arm(
        &mut self,
        breakpoints: Vec<Armed>,
        break_on_failure: bool,
        lines: Arc<SourceLines>,
    ) {
        self.breakpoints = breakpoints;
        self.break_on_failure = break_on_failure;
        self.lines = lines;
    }

    /// Continues after the last stop in `mode`.
    pub(crate) fn resume(&mut self, mode: StepMode) {
        self.returned = None;
        self.mode = mode;
        self.origin = self.stop_depth.unwrap_or(usize::MAX);
        self.resume = matches!(
            self.stop.take(),
            Some(StopReason::Breakpoint(_) | StopReason::Step)
        );
    }

    /// Whether the run resumes before the instruction it stopped before,
    /// which runs next without a check and without paying its step again.
    pub(crate) fn resuming(&self) -> bool {
        self.resume
    }

    pub(crate) fn take_resume(&mut self) -> bool {
        mem::take(&mut self.resume)
    }

    /// Whether a return should be recorded: stepping out reports the value
    /// the frame it leaves returns, the last return before the stop.
    pub(crate) fn wants_return(&self) -> bool {
        self.mode == StepMode::Out
    }

    pub(crate) fn set_returned(&mut self, text: Option<String>) {
        self.returned = text;
    }

    /// The value the frame a `StepMode::Out` left returned, in Flick syntax.
    pub(crate) fn returned(&self) -> Option<&str> {
        self.returned.as_deref()
    }

    /// The stop the last batch of steps ended on, if any.
    pub(crate) const fn stop(&self) -> Option<&StopReason> {
        self.stop.as_ref()
    }

    /// Whether a native region must run as bytecode, which every stop
    /// sees. Stepping must, and so must any region while a breakpoint is set.
    // shortcut: every region bails out while any breakpoint is set, not only
    // a region whose code has one; compute the codes each region reaches when
    // debugging native code needs its speed.
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    pub(crate) fn blocks_native(&self) -> bool {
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

    fn halt(&mut self, reason: StopReason) -> bool {
        self.stop = Some(reason);
        self.stop_depth = Some(self.depth());
        true
    }

    /// Brings the frame marks to the stack of `site`. `helper` tells whether
    /// the frame at a depth the run has not seen runs a generated helper.
    fn track(&mut self, site: &Site<'_>, helper: impl Fn(usize) -> bool) {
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

    /// Decides whether to stop before the instruction at `site`.
    pub(crate) fn before(&mut self, site: &Site<'_>, helper: impl Fn(usize) -> bool) -> bool {
        self.track(site, helper);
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
        if let Some(id) = self.breakpoint_at(site, span, entering) {
            return self.halt(StopReason::Breakpoint(id));
        }
        let step = match self.mode {
            StepMode::Continue => false,
            StepMode::Into => entering,
            StepMode::Over => entering && self.depth() <= self.origin,
            StepMode::Out => line.is_some() && self.depth() < self.origin,
        };
        if step {
            return self.halt(StopReason::Step);
        }
        if site.operation.is_some() && self.mode == StepMode::Over && self.depth() <= self.origin {
            // The handler arm runs the operation the stepped line performs.
            self.mode = StepMode::Into;
        }
        false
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
        })
    }

    /// Decides whether to stop on a failure raised since the last check,
    /// before any frame unwinds for it.
    pub(crate) fn on_failure(&mut self, cause: ObjectId, defect: bool) -> bool {
        if !self.break_on_failure || self.failure_seen == Some(cause) {
            return false;
        }
        self.failure_seen = Some(cause);
        self.halt(StopReason::Failure { defect })
    }

    /// Records the cause a failure was elected to, which it already saw.
    pub(crate) fn saw_failure(&mut self, cause: ObjectId) {
        self.failure_seen = Some(cause);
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
            span: Some(span(start)),
            prologue: None,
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
        assert!(!run.before(&site(7, true, 2, 1), |_| false));
        assert!(run.before(&site(7, false, 11, 1), |_| false));
        run.resume(StepMode::Continue);
        assert!(run.take_resume(), "the stopped instruction runs unchecked");
        assert!(
            !run.before(&site(7, false, 15, 1), |_| false),
            "the same line goes on"
        );
        assert!(
            run.before(&site(7, false, 12, 2), |_| false),
            "a recursive call enters it"
        );
        run.resume(StepMode::Continue);
        assert!(run.take_resume());
        assert!(
            !run.before(&site(7, false, 16, 1), |_| false),
            "the caller is still on it"
        );
    }

    #[test]
    fn stepping_over_skips_deeper_frames_and_out_stops_in_the_caller() {
        let mut run = DebugRun::default();
        run.arm(vec![], false, lines());
        run.resume(StepMode::Into);
        assert!(run.before(&site(1, true, 1, 1), |_| false));
        run.resume(StepMode::Over);
        assert!(run.take_resume());
        assert!(
            !run.before(&site(2, true, 1, 2), |_| false),
            "a callee's line is skipped"
        );
        assert!(run.before(&site(1, false, 11, 1), |_| false));
        run.resume(StepMode::Into);
        assert!(run.take_resume());
        assert!(
            run.before(&site(3, true, 21, 2), |_| false),
            "into enters the callee"
        );
        run.resume(StepMode::Out);
        assert!(run.take_resume());
        assert!(!run.before(&site(3, false, 22, 2), |_| false));
        assert!(run.before(&site(1, false, 12, 1), |_| false));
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
        run.saw_failure(second);
        assert!(!run.on_failure(second, false), "nor once elected");
        assert!(
            run.on_failure(ObjectId::for_tests(3), true),
            "a later failure stops"
        );
    }
}
