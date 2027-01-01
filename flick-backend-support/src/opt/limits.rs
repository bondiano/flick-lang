//! What can stop the search, and how much of it a run used.

use super::{OptimizeContext, OptimizeTelemetryReport, ROUNDS, STEPS};

impl OptimizeContext<'_> {
    /// Each limit on the search by the name of its unit. None of them is a time
    /// or an amount of memory of the machine.
    #[must_use]
    pub fn limits(&self) -> [(&'static str, u64); 17] {
        let (eval, growth) = (self.eval_config, self.inline_cost.budget());
        let work = self.inline_cost.work_budget();
        let size = |n: usize| u64::try_from(n).unwrap_or(u64::MAX);
        [
            ("rounds", size(ROUNDS)),
            ("steps of a round", size(STEPS)),
            (
                "evaluation: steps of a module",
                eval.max_module_steps.into(),
            ),
            ("evaluation: steps of a trial", eval.max_trial_steps.into()),
            ("evaluation: frames", eval.max_frame_depth.into()),
            ("evaluation: bytes", eval.max_constructed_bytes.into()),
            (
                "evaluation: nodes of a value",
                eval.max_materialized_nodes.into(),
            ),
            (
                "evaluation: bytes of a value",
                eval.max_materialized_bytes.into(),
            ),
            (
                "evaluation: nodes of growth",
                eval.max_residual_node_growth.into(),
            ),
            (
                "evaluation: bytes of growth",
                eval.max_residual_byte_growth.into(),
            ),
            (
                "evaluation: refusals of a place",
                eval.max_failed_retries.into(),
            ),
            (
                "inline: nodes of a function",
                growth.max_callee_nodes.into(),
            ),
            (
                "inline: nodes of growth at a call",
                growth.max_call_growth.into(),
            ),
            ("inline: nodes of growth", growth.max_module_growth.into()),
            ("inline: trials", work.max_trials.into()),
            ("inline: nodes of trials", work.max_trial_work.into()),
            (
                "inline: refusals of a place",
                work.max_failed_retries.into(),
            ),
        ]
    }
}

impl OptimizeTelemetryReport {
    /// What was charged to the limits that a whole module shares, by their names
    /// in [`OptimizeContext::limits`].
    #[must_use]
    pub fn work(&self) -> [(&'static str, u64); 4] {
        let inline = &self.report.inline;
        [
            (
                "evaluation: steps of a module",
                self.telemetry.eval.total_steps,
            ),
            ("inline: trials", inline.trials_run.into()),
            ("inline: nodes of trials", inline.trial_work_used.into()),
            ("inline: nodes of growth", inline.inline_node_growth.into()),
        ]
    }
}
