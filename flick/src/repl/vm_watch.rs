//! Pinned project expressions on [`VmReplEngine`]: each calculation checks
//! the expression against the accepted project revision, refuses what is
//! not a pure value of project code, and runs it in a fresh VM host that
//! shares nothing with the live session, as a fresh process would.

use std::collections::HashMap;
use std::slice;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Instant;

use flick_core::ir::memory::{Name as MemoryName, Program};
use flick_core::project::Compilation;
use flick_core::repl::{
    RevisionPrints, TypePrintContext, VIEW_MODULE, WatchCover, WatchRefresh, WatchViews,
    format_value_with_type,
};
use flick_core::types::Type;
use flick_vm::repl_host::{ExpressionRequest, ReplHost};
use flick_vm::sandbox::{LimitKind, SandboxConfig};
use flick_vm::session::{EvalOutcome, PrintableEvalOutcome};
use serde_json::{Value, json};

use super::engine::ReloadOutcome;
use super::engine_types::extract_structured_diags;
use super::output::{accelerate_list_range, truncate_value_output};
use super::vm_engine::VmReplEngine;
use super::vm_errors;
use super::vm_project::register_compiled_module_types;
use super::watch_trace;
use super::watches::{Attempt, WatchFailure, WatchOp, WatchReply, WatchSet, WatchStatus};
use crate::vm::lower;

/// Default wall-clock budget of one watch calculation. A refresh after a
/// `--watch` save runs while the prompt waits for input, where Ctrl-C edits
/// the line, so a watch that never finishes must not hold the session.
pub(super) const WATCH_BUDGET_MS: u64 = 10_000;

/// The watches of a VM session and what refreshing them needs.
pub(super) struct WatchState {
    pub(super) set: WatchSet,
    /// Wall-clock budget of one watch calculation, in milliseconds.
    pub(super) budget_ms: u64,
    /// The session's Ctrl-C flag, which `:watch` hands over: it also stops
    /// the refresh after a reload.
    pub(super) interrupt: Arc<AtomicBool>,
    /// What the last value of each watch was computed from.
    covers: HashMap<u32, WatchCover>,
    /// How many calculations ran.
    pub(super) runs: u64,
    /// How many times watch expressions were checked.
    pub(super) checks: u64,
}

impl Default for WatchState {
    fn default() -> Self {
        Self {
            set: WatchSet::default(),
            budget_ms: WATCH_BUDGET_MS,
            interrupt: Arc::default(),
            covers: HashMap::new(),
            runs: 0,
            checks: 0,
        }
    }
}

impl VmReplEngine {
    pub(super) fn watch_impl(&mut self, op: WatchOp, interrupt: &Arc<AtomicBool>) -> WatchReply {
        self.watch.interrupt = Arc::clone(interrupt);
        match op {
            WatchOp::Add(expr) => {
                let revision = self.session.project_revision();
                let mut prints = self.session.revision_prints();
                let calculated = self.calculate_watch(&expr, interrupt, &mut prints);
                interrupt.store(false, Ordering::Release);
                match calculated {
                    Ok((attempt, cover)) => {
                        let watch = self.watch.set.add(&expr, revision, attempt);
                        if let Some(cover) = cover {
                            self.watch.covers.insert(watch.id, cover);
                        }
                        WatchReply::Watches(vec![watch])
                    }
                    Err(refusal) => WatchReply::Refused(refusal),
                }
            }
            WatchOp::List => WatchReply::Watches(self.watch.set.list().to_vec()),
            WatchOp::Remove(id) if self.watch.set.remove(id) => {
                self.watch.covers.remove(&id);
                WatchReply::Removed(id)
            }
            WatchOp::Remove(id) => WatchReply::Refused(format!("no watch #{id}").into()),
        }
    }

    /// Refreshes the watches after an accepted reload and appends them to
    /// its summary; after a save that was not accepted, keeps each watch's
    /// last value and says so.
    pub(super) fn refresh_watches(&mut self, outcome: ReloadOutcome) -> ReloadOutcome {
        if self.watch.set.is_empty() {
            return outcome;
        }
        match outcome {
            ReloadOutcome::HotSwapped {
                revision,
                changed_modules,
                reused_modules,
                summary,
            } => ReloadOutcome::HotSwapped {
                revision,
                changed_modules,
                reused_modules,
                summary: self.recalculate_watches(summary),
            },
            ReloadOutcome::FullReloaded {
                revision,
                changed_modules,
                reused_modules,
                summary,
                notices,
            } => ReloadOutcome::FullReloaded {
                revision,
                changed_modules,
                reused_modules,
                summary: self.recalculate_watches(summary),
                notices,
            },
            ReloadOutcome::Error {
                diagnostics,
                message,
                already_reported,
            } => {
                self.watch.set.keep_all("save rejected");
                ReloadOutcome::Error {
                    diagnostics,
                    message: self.watch.set.append_to(message),
                    already_reported,
                }
            }
            ReloadOutcome::NeedsConfirmation { .. } => {
                (self.watch.set).keep_all("an incompatible change waits for `:reload!`");
                outcome
            }
            ReloadOutcome::Unchanged => outcome,
        }
    }

    /// Recalculates each watch whose value the accepted revision may have
    /// changed and carries the others forward; recalculates every watch,
    /// and says why, when the coverage of one is not complete. A watch whose
    /// last calculation gave no value always runs. Ctrl-C cancels the whole
    /// refresh: the watch it stops and those after it keep their last
    /// values, and the flag is cleared for the session.
    fn recalculate_watches(&mut self, summary: String) -> String {
        let revision = self.session.project_revision();
        let interrupt = Arc::clone(&self.watch.interrupt);
        let started = Instant::now();
        let mut prints = self.session.revision_prints();
        let mut uncertain = None;
        let mut plan = Vec::new();
        for watch in self.watch.set.list() {
            let held = matches!(
                watch.status,
                WatchStatus::Current | WatchStatus::Carried { .. }
            );
            let refresh = match self.watch.covers.get(&watch.id) {
                Some(cover) if held => self.session.watch_refresh(cover, &mut prints),
                _ => WatchRefresh::Rerun,
            };
            if let WatchRefresh::Uncertain(reason) = &refresh {
                uncertain.get_or_insert_with(|| reason.clone());
            }
            plan.push((watch.id, watch.expr.clone(), refresh));
        }
        watch_trace::phase("watch-plan", started, || Value::Null);
        let rerun = |refresh: &WatchRefresh| *refresh != WatchRefresh::Carry || uncertain.is_some();
        let exprs: Vec<&str> = (plan.iter())
            .filter(|(_, _, refresh)| rerun(refresh))
            .map(|(_, expr, _)| expr.as_str())
            .collect();
        let together = (!exprs.is_empty() && !interrupt.load(Ordering::Acquire))
            .then(|| self.check_together(&exprs))
            .flatten();
        let mut next = 0;
        for (id, expr, refresh) in &plan {
            watch_trace::emit(
                "watch",
                || json!({ "id": id, "refresh": refresh_name(refresh) }),
            );
            let attempt = if !rerun(refresh) {
                Attempt::Carried
            } else if interrupt.load(Ordering::Acquire) {
                Attempt::Interrupted
            } else {
                let calculated = match &together {
                    Some(together) => {
                        self.calculate_together(together, next, expr, &interrupt, &mut prints)
                    }
                    None => self.calculate_watch(expr, &interrupt, &mut prints),
                };
                match calculated {
                    Ok((attempt, cover)) => {
                        if let Some(cover) = cover {
                            self.watch.covers.insert(*id, cover);
                        }
                        attempt
                    }
                    Err(refusal) => Attempt::Failed(refusal),
                }
            };
            next += usize::from(rerun(refresh));
            self.watch.set.record(*id, revision, attempt);
        }
        interrupt.store(false, Ordering::Release);
        watch_trace::emit("quiescent", || {
            let session = self.host.session();
            let code = session.code_inventory();
            json!({
                "live_heap_slots": session.heap_inventory().total,
                "live_heap_bytes": session.heap_live_bytes(),
                "functions": code.functions,
                "retired_functions": code.retired,
                "watch_runs": self.watch.runs,
                "watch_checks": self.watch.checks,
            })
        });
        let summary = match uncertain {
            Some(reason) => format!("{summary}\nevery watch recalculated: {reason}"),
            None => summary,
        };
        self.watch.set.append_to(summary)
    }

    /// Checks and lowers `exprs` together, one binding each; `None` when
    /// either fails, and each watch is then calculated on its own.
    fn check_together(&mut self, exprs: &[&str]) -> Option<Together> {
        let started = Instant::now();
        self.watch.checks += 1;
        let views = self.session.check_watch_views(exprs);
        watch_trace::phase("watch-check", started, || json!({ "watches": exprs.len() }));
        let views = views?;
        let refusals: Vec<Option<String>> = (views.watches.iter())
            .map(|watch| self.session.watch_view_refusal(&views, watch))
            .collect();
        let started = Instant::now();
        let entries: Vec<MemoryName> = (views.watches.iter().zip(&refusals))
            .filter(|(_, refusal)| refusal.is_none())
            .map(|(watch, _)| MemoryName::new(VIEW_MODULE, &watch.name))
            .collect();
        let lowered = lower::lower(&views.compilation, &entries, false);
        watch_trace::phase("watch-lower", started, || Value::Null);
        let mut program = lowered.ok()?.program;
        accelerate_list_range(&mut program);
        Some(Together {
            views,
            program,
            refusals,
        })
    }

    /// Watch `at` of a refresh checked together, as [`Self::calculate_watch`].
    fn calculate_together(
        &mut self,
        together: &Together,
        at: usize,
        expr: &str,
        interrupt: &Arc<AtomicBool>,
        prints: &mut RevisionPrints,
    ) -> Result<(Attempt, Option<WatchCover>), WatchFailure> {
        if let Some(reason) = &together.refusals[at] {
            return Err(format!("cannot watch `{expr}`: {reason}").into());
        }
        let watch = &together.views.watches[at];
        let run = WatchRun {
            compilation: &together.views.compilation,
            program: &together.program,
            entry: MemoryName::new(VIEW_MODULE, &watch.name),
            value_type: watch.value_type.as_ref(),
            signature: watch.signature.clone(),
        };
        let attempt = self.run_watch(expr, run, interrupt)?;
        let cover = matches!(attempt, Attempt::Value { .. })
            .then(|| (self.session).watch_view_cover(&together.views, watch, prints));
        Ok((attempt, cover))
    }

    /// One calculation of `expr`, with what a value was computed from.
    /// `Err` is a refusal or a check error, found before anything runs.
    fn calculate_watch(
        &mut self,
        expr: &str,
        interrupt: &Arc<AtomicBool>,
        prints: &mut RevisionPrints,
    ) -> Result<(Attempt, Option<WatchCover>), WatchFailure> {
        let color = self.print_options.color;
        let started = Instant::now();
        self.watch.checks += 1;
        let view = self
            .session
            .check_view(expr, None)
            .map_err(|d| WatchFailure {
                message: vm_errors::render_diagnostics(&self.session, &d, color),
                diagnostics: extract_structured_diags(&d),
            })?;
        if let Some(reason) = self.session.watch_refusal(&view) {
            return Err(format!("cannot watch `{expr}`: {reason}").into());
        }
        watch_trace::phase("watch-check", started, || Value::Null);
        let started = Instant::now();
        let entry = MemoryName::new(VIEW_MODULE, "it");
        let mut lowered = lower::lower(&view.compilation, slice::from_ref(&entry), false)
            .map_err(|err| format!("VM lowering failed: {err}"))?;
        accelerate_list_range(&mut lowered.program);
        watch_trace::phase("watch-lower", started, || Value::Null);
        let run = WatchRun {
            compilation: &view.compilation,
            program: &lowered.program,
            entry,
            value_type: view.value_type.as_ref(),
            signature: view.signature.clone(),
        };
        let attempt = self.run_watch(expr, run, interrupt)?;
        let cover = matches!(attempt, Attempt::Value { .. })
            .then(|| self.session.watch_cover(&view, prints));
        Ok((attempt, cover))
    }

    /// Runs `run` in a fresh sandboxed host that shares nothing with the
    /// live session. `Err` is a refusal found while running: the value
    /// needs a capability.
    fn run_watch(
        &mut self,
        expr: &str,
        run: WatchRun<'_>,
        interrupt: &Arc<AtomicBool>,
    ) -> Result<Attempt, String> {
        let started = Instant::now();
        let mut config = self.host.config().clone();
        config.sandbox = SandboxConfig::untrusted();
        config.sandbox.limits.wall_time_ms = Some(self.watch.budget_ms);
        let mut host = ReplHost::with_config(config);
        host.session_mut()
            .set_runtime(self.host.session().runtime());
        for module in &run.compilation.modules {
            if !module.name.starts_with("Repl.") && !module.test {
                register_compiled_module_types(&mut host, module);
            }
        }
        watch_trace::phase("watch-prepare", started, || Value::Null);
        self.watch.runs += 1;
        let started = Instant::now();
        let outcome = host.eval_expression(
            &ExpressionRequest {
                program: run.program,
                entry: &run.entry,
                show_entry: None,
                value_type: run.value_type,
                type_ctx: &TypePrintContext::from_compilation(run.compilation, VIEW_MODULE),
                limits: &self.print_options.limits,
                root: None,
                await_task: false,
            },
            Some(Arc::clone(interrupt)),
        );
        // the tier the session ran; a watch never asks for another
        let tier = host.session().tier();
        watch_trace::phase(
            "watch-run",
            started,
            || json!({ "tier": format!("{tier:?}") }),
        );
        let started = Instant::now();
        let leaked = host.shutdown().err();
        let ty = run.signature.unwrap_or_default();
        let attempt = match outcome {
            PrintableEvalOutcome::Value { value, .. } => {
                let mut options = self.print_options;
                options.color = false;
                let shown = format_value_with_type(&value, None, &options);
                Attempt::Value {
                    value: truncate_value_output(&shown, self.max_value_bytes, false),
                    ty,
                }
            }
            PrintableEvalOutcome::Other(EvalOutcome::CapabilityDenied {
                capability,
                binding,
                ..
            }) => {
                return Err(format!(
                    "cannot watch `{expr}`: it reaches `{binding}`, which needs the \
                     `{capability}` capability; a watch must be a pure value"
                ));
            }
            PrintableEvalOutcome::Other(EvalOutcome::Interrupted { .. }) => Attempt::Interrupted,
            PrintableEvalOutcome::Other(EvalOutcome::LimitExceeded {
                kind: LimitKind::WallTime,
                ..
            }) => Attempt::Failed(
                format!(
                    "stopped after {} ms, the time a watch calculation gets",
                    self.watch.budget_ms
                )
                .into(),
            ),
            PrintableEvalOutcome::Other(other) => Attempt::Failed(describe(other).into()),
        };
        watch_trace::phase("watch-finish", started, || Value::Null);
        Ok(match (attempt, leaked) {
            (Attempt::Value { .. }, Some(leak)) => Attempt::Failed(leak.into()),
            (attempt, _) => attempt,
        })
    }
}

/// The watches of one refresh, checked and lowered together.
struct Together {
    views: WatchViews,
    program: Program,
    /// Why each watch cannot be watched, if it cannot.
    refusals: Vec<Option<String>>,
}

/// What one watch calculation runs.
struct WatchRun<'a> {
    compilation: &'a Compilation,
    program: &'a Program,
    entry: MemoryName,
    value_type: Option<&'a Type>,
    signature: Option<String>,
}

const fn refresh_name(refresh: &WatchRefresh) -> &'static str {
    match refresh {
        WatchRefresh::Carry => "carry",
        WatchRefresh::Rerun => "rerun",
        WatchRefresh::Uncertain(_) => "uncertain",
    }
}

fn describe(outcome: EvalOutcome) -> String {
    match outcome {
        EvalOutcome::TypedError { rendered, .. } => format!("raised {rendered}"),
        EvalOutcome::UnhandledEffect { effect, op, .. } => {
            format!("performed `{effect}.{op}`, which a watch does not handle")
        }
        EvalOutcome::LimitExceeded { message, .. } | EvalOutcome::Fault { message, .. } => message,
        other => format!("{other:?}"),
    }
}
