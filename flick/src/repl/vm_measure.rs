//! VM implementations of `:time`, `:alloc`, and `:profile` (`#1020`).

use std::collections::BTreeMap;
use std::slice;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Instant;

use flick_core::ir::memory::Name as MemoryName;
use flick_core::repl::PrintableValue;
use flick_core::types::{Type, show_type};
use flick_vm::repl_host::MeasureRequest;
use flick_vm::session::{
    AllocStats, EngineMetrics, EvalOutcome, PrintableEvalOutcome, ProfileData,
};

use super::engine::EngineResponse;
use super::measure::{
    AllocSummary, TimeVmCounts, format_alloc_summary, format_time_summary, parse_alloc_args,
    parse_profile_args, parse_time_args, render_profile_output,
};
use super::output::{format_repl_value, map_vm_outcome};
use super::vm_engine::VmReplEngine;
use super::vm_engine_compare::VmPhrasePlan;
use crate::vm::lower::{self, LoweredProgram};

struct PreparedVmMeasure {
    plan: VmPhrasePlan,
    entry: MemoryName,
    lowered: LoweredProgram,
}

impl VmReplEngine {
    fn prepare_vm_measure(&mut self, expr: &str) -> Result<PreparedVmMeasure, EngineResponse> {
        let plan = match self.session.enter(expr) {
            Ok(accepted) => VmPhrasePlan::from_accepted(accepted),
            Err(diagnostics) => {
                return Err(EngineResponse::Error {
                    stdout: String::new(),
                    message: super::vm_errors::render_diagnostics(
                        &self.session,
                        &diagnostics,
                        self.print_options.color,
                    ),
                });
            }
        };
        if let Some(err_resp) = self.check_vm_lost_binding(&plan.compilation, &plan.module) {
            return Err(err_resp);
        }
        if !plan.expression || plan.let_bang.is_some() {
            self.session.rollback_last();
            return Err(EngineResponse::Error {
                stdout: String::new(),
                message: "measurement commands require an expression, not a declaration".to_owned(),
            });
        }
        let entry = MemoryName::new(&plan.module, "it");
        let lowered = match lower::lower(&plan.compilation, slice::from_ref(&entry), false) {
            Ok(lowered) => lowered,
            Err(err) => {
                self.session.rollback_last();
                return Err(EngineResponse::Error {
                    stdout: String::new(),
                    message: format!("VM lowering failed: {err}"),
                });
            }
        };
        Ok(PreparedVmMeasure {
            plan,
            entry,
            lowered,
        })
    }

    pub(super) fn vm_measure_time(
        &mut self,
        args: &str,
        interrupt: &Arc<AtomicBool>,
    ) -> EngineResponse {
        let parsed = match parse_time_args(args) {
            Ok(p) => p,
            Err(message) => {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message,
                };
            }
        };
        let prep = match self.prepare_vm_measure(&parsed.expr) {
            Ok(p) => p,
            Err(resp) => return resp,
        };

        let mut wall_secs = Vec::with_capacity(parsed.runs);
        let mut first_stdout = String::new();
        let mut first_value: Option<PrintableValue> = None;
        let mut last_metrics: Option<EngineMetrics> = None;

        let req = MeasureRequest {
            program: &prep.lowered.program,
            entry: &prep.entry,
            value_type: prep.plan.display_ty.as_ref(),
            type_ctx: &prep.plan.type_ctx,
            limits: &self.print_options.limits,
            root: prep.lowered.root.as_ref(),
            await_task: prep.plan.is_task,
        };
        for run_idx in 0..parsed.runs {
            if interrupt.load(Ordering::Acquire) {
                self.session.rollback_last();
                return EngineResponse::Interrupted {
                    stdout: first_stdout,
                };
            }
            let started = Instant::now();
            let report = match self.host.measure_time(&req, Some(Arc::clone(interrupt))) {
                Ok(report) => report,
                Err(message) => {
                    self.session.rollback_last();
                    return EngineResponse::Error {
                        stdout: first_stdout,
                        message,
                    };
                }
            };
            let elapsed = started.elapsed();
            match report.outcome {
                PrintableEvalOutcome::Value { value, stdout } => {
                    if run_idx == 0 {
                        first_stdout = stdout;
                        first_value = Some(value);
                    }
                    wall_secs.push(elapsed.as_secs_f64());
                    last_metrics = report.metrics;
                }
                PrintableEvalOutcome::Other(other) => {
                    self.session.rollback_last();
                    return map_measured_failure(other, prep.plan.err_type);
                }
            }
        }
        self.session.rollback_last();

        let counts = last_metrics.map(|m| TimeVmCounts {
            dispatches: m.dispatches,
            frames: m.frames,
            native_region_entries: m.native_region_entries,
        });
        let summary = format_time_summary("vm", &wall_secs, &[], counts);
        let result = match first_value {
            Some(val) => {
                let rendered = format_repl_value(
                    &val,
                    prep.plan.display_ty.as_ref(),
                    &self.print_options,
                    self.max_value_bytes,
                );
                format!("{rendered}\n{summary}")
            }
            None => summary,
        };
        EngineResponse::Output {
            stdout: first_stdout,
            result: Some(result),
        }
    }

    pub(super) fn vm_measure_alloc(
        &mut self,
        args: &str,
        interrupt: Arc<AtomicBool>,
    ) -> EngineResponse {
        let parsed = match parse_alloc_args(args) {
            Ok(p) => p,
            Err(message) => {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message,
                };
            }
        };
        let prep = match self.prepare_vm_measure(&parsed.expr) {
            Ok(p) => p,
            Err(resp) => return resp,
        };
        let report = match self.host.measure_alloc(
            &MeasureRequest {
                program: &prep.lowered.program,
                entry: &prep.entry,
                value_type: prep.plan.display_ty.as_ref(),
                type_ctx: &prep.plan.type_ctx,
                limits: &self.print_options.limits,
                root: prep.lowered.root.as_ref(),
                await_task: prep.plan.is_task,
            },
            Some(interrupt),
        ) {
            Ok(report) => report,
            Err(message) => {
                self.session.rollback_last();
                return EngineResponse::Error {
                    stdout: String::new(),
                    message,
                };
            }
        };
        self.session.rollback_last();

        let (stdout, value) = match report.outcome {
            PrintableEvalOutcome::Value { value, stdout } => (stdout, value),
            PrintableEvalOutcome::Other(other) => {
                return map_measured_failure(other, prep.plan.err_type);
            }
        };
        let summary = format_alloc_summary(alloc_summary_of(report.stats), parsed.check_leaks);
        if parsed.check_leaks {
            if let Some(err) = report.leak_check_error {
                return EngineResponse::Error {
                    stdout,
                    message: format!("{summary}\nheap slot accounting error: {err}"),
                };
            }
            if report.stats.leaked_objects > 0 {
                return EngineResponse::Error {
                    stdout,
                    message: format!(
                        "{summary}\nleak check failed: {} live object(s) remained after evaluation",
                        report.stats.leaked_objects
                    ),
                };
            }
        }
        let rendered = format_repl_value(
            &value,
            prep.plan.display_ty.as_ref(),
            &self.print_options,
            self.max_value_bytes,
        );
        EngineResponse::Output {
            stdout,
            result: Some(format!("{rendered}\n{summary}")),
        }
    }

    pub(super) fn vm_measure_profile(
        &mut self,
        args: &str,
        interrupt: Arc<AtomicBool>,
    ) -> EngineResponse {
        let parsed = match parse_profile_args(args) {
            Ok(p) => p,
            Err(message) => {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message,
                };
            }
        };
        let prep = match self.prepare_vm_measure(&parsed.expr) {
            Ok(p) => p,
            Err(resp) => return resp,
        };
        let report = match self.host.measure_profile(
            &MeasureRequest {
                program: &prep.lowered.program,
                entry: &prep.entry,
                value_type: prep.plan.display_ty.as_ref(),
                type_ctx: &prep.plan.type_ctx,
                limits: &self.print_options.limits,
                root: prep.lowered.root.as_ref(),
                await_task: prep.plan.is_task,
            },
            parsed.interval,
            Some(interrupt),
        ) {
            Ok(report) => report,
            Err(message) => {
                self.session.rollback_last();
                return EngineResponse::Error {
                    stdout: String::new(),
                    message,
                };
            }
        };
        // Resolve every sampled span against `self.session` BEFORE rolling back the
        // ephemeral phrase so both earlier REPL definitions and `<repl:N>` resolve.
        let resolved_stacks = self.resolve_profile_stacks(&report.profile);
        self.session.rollback_last();

        let (stdout, value) = match report.outcome {
            PrintableEvalOutcome::Value { value, stdout } => (stdout, value),
            PrintableEvalOutcome::Other(other) => {
                return map_measured_failure(other, prep.plan.err_type);
            }
        };
        let table = match render_profile_output(
            report.profile.total_dispatches,
            report.profile.total_samples,
            report.profile.interval,
            &resolved_stacks,
            parsed.folded.as_ref(),
        ) {
            Ok(table) => table,
            Err(message) => {
                return EngineResponse::Error { stdout, message };
            }
        };
        let rendered = format_repl_value(
            &value,
            prep.plan.display_ty.as_ref(),
            &self.print_options,
            self.max_value_bytes,
        );
        EngineResponse::Output {
            stdout,
            result: Some(format!("{rendered}\n{table}")),
        }
    }

    fn resolve_profile_stacks(&self, profile: &ProfileData) -> BTreeMap<Vec<String>, u64> {
        let mut label_cache: BTreeMap<usize, String> = BTreeMap::new();
        for (&code, frame) in &profile.frames {
            let loc = frame
                .span
                .and_then(|s| self.session.resolve_span_location(s.file, s.start))
                .or_else(|| {
                    let (module, name) = frame.name.rsplit_once('.')?;
                    self.session.resolve_symbol_location(module, name)
                });
            let label = match loc {
                Some((path, line)) => format!("{} ({path}:{line})", frame.name),
                None => frame.name.clone(),
            };
            label_cache.insert(code, label);
        }

        let mut merged: BTreeMap<Vec<String>, u64> = BTreeMap::new();
        for (stack, &count) in &profile.stacks {
            let labels: Vec<String> = stack
                .iter()
                .map(|code| {
                    label_cache
                        .get(code)
                        .cloned()
                        .unwrap_or_else(|| format!("f{code}"))
                })
                .collect();
            *merged.entry(labels).or_insert(0) += count;
        }
        merged
    }
}

fn map_measured_failure(outcome: EvalOutcome, err_type: Option<Type>) -> EngineResponse {
    match outcome {
        EvalOutcome::TypedError { rendered, stdout } => {
            let message = match err_type {
                Some(ty) => format!("error: {rendered} : {}", show_type(&ty)),
                None => format!("error: {rendered}"),
            };
            EngineResponse::TypedError { stdout, message }
        }
        other => map_vm_outcome(other),
    }
}

const fn alloc_summary_of(stats: AllocStats) -> AllocSummary {
    AllocSummary {
        allocations: stats.allocations,
        frees: stats.frees,
        reuses: stats.reuses,
        dups: stats.dups,
        drops: stats.drops,
        peak_live_objects: stats.peak_live_objects,
        leaked_objects: stats.leaked_objects,
    }
}
