//! What the optimizer works on at each moment, for whoever times it.

use super::{OptimizeContext, OptimizeReport};

/// The parts of the optimizer. At each moment the innermost one that began
/// has the time.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u32)]
pub enum Phase {
    /// What is done once before the rounds: dictionaries, guards, pipelines.
    Prepare,
    /// Copies of generic functions for the types and dictionaries they get.
    Specialize,
    /// Which bodies to visit, and which rewrites a body can have at all.
    Scan,
    /// Decisions about calls, with the trials they need.
    Inline,
    /// Rewrites of known data, lazy cells and loops inside a body.
    Rewrite,
    Simplify,
    /// Runs of code whose arguments are known.
    Evaluate,
    /// List pipelines into loops.
    Fuse,
    /// What is done once after the rounds.
    Finalize,
}

impl Phase {
    /// The names, each at the place of its phase.
    pub const NAMES: [&str; 9] = [
        "prepare",
        "specialize",
        "scan",
        "inline",
        "rewrite",
        "simplify",
        "evaluate",
        "fuse",
        "finalize",
    ];
}

/// Called with each phase that begins, and with `None` when the innermost one
/// ends. Nothing comes back, so no decision can depend on it.
pub type Spans<'a> = &'a dyn Fn(Option<Phase>);

/// A phase that ends where this goes out of scope.
pub(super) struct Span<'a>(Spans<'a>);

impl Drop for Span<'_> {
    fn drop(&mut self) {
        (self.0)(None);
    }
}

impl<'a> OptimizeContext<'a> {
    #[must_use]
    pub(super) fn span(&self, phase: Phase) -> Span<'a> {
        (self.spans)(Some(phase));
        Span(self.spans)
    }
}

impl OptimizeReport {
    /// What the optimizer did and why it stopped, by name. The names and their
    /// order are the same in every report.
    #[must_use]
    pub fn counters(&self) -> [(&'static str, u64); 23] {
        let (work, inline, eval) = (&self.worklist, &self.inline, &self.eval);
        let size = |n: usize| u64::try_from(n).unwrap_or(u64::MAX);
        [
            ("nodes before", inline.ir_nodes_before.into()),
            ("nodes after", inline.ir_nodes_after.into()),
            ("bodies visited", size(work.round_items_visited)),
            ("bodies skipped", size(work.round_items_skipped)),
            ("modules stopped: rounds", size(work.modules_unsettled)),
            ("bodies stopped: steps", size(work.bodies_out_of_steps)),
            ("calls inlined", inline.total_calls_inlined().into()),
            ("inline trials", inline.trials_run.into()),
            ("inline work", inline.trial_work_used.into()),
            ("inline stopped: cost", inline.calls_declined_cost.into()),
            ("inline stopped: size", inline.calls_declined_budget.into()),
            (
                "inline stopped: work",
                inline.calls_declined_work_budget.into(),
            ),
            ("evaluated", eval.success),
            ("evaluation steps", eval.steps),
            (
                "bodies simplified after it",
                size(work.eval_items_resimplified),
            ),
            ("evaluation stopped: unknown operation", eval.unknown_op),
            ("evaluation stopped: unsafe context", eval.unsafe_context),
            ("evaluation stopped: budget", eval.budget),
            ("evaluation stopped: growth", eval.growth),
            ("evaluation stopped: dynamic read", eval.dynamic_read),
            ("evaluation stopped: possible trap", eval.possible_trap),
            ("evaluation stopped: no literal", eval.unmaterializable),
            ("evaluation stopped: tried before", eval.retries_skipped),
        ]
    }
}
