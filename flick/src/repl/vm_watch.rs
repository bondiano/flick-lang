//! Pinned project expressions on [`VmReplEngine`]: each calculation checks
//! the expression against the accepted project revision, refuses what is
//! not a pure value of project code, and runs it in a fresh VM host that
//! shares nothing with the live session, as a fresh process would.

use std::slice;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use flick_core::ir::memory::Name as MemoryName;
use flick_core::repl::{TypePrintContext, VIEW_MODULE, format_value_with_type};
use flick_vm::repl_host::{ExpressionRequest, ReplHost};
use flick_vm::sandbox::{LimitKind, SandboxConfig};
use flick_vm::session::{EvalOutcome, PrintableEvalOutcome};

use super::engine::ReloadOutcome;
use super::output::{accelerate_list_range, truncate_value_output};
use super::vm_engine::VmReplEngine;
use super::vm_errors;
use super::vm_project::register_compiled_module_types;
use super::watches::{Attempt, WatchOp, WatchReply};
use crate::vm::lower;

/// Default wall-clock budget of one watch calculation. A refresh after a
/// `--watch` save runs while the prompt waits for input, where Ctrl-C edits
/// the line, so a watch that never finishes must not hold the session.
pub(super) const WATCH_BUDGET_MS: u64 = 10_000;

impl VmReplEngine {
    pub(super) fn watch_impl(&mut self, op: WatchOp, interrupt: &Arc<AtomicBool>) -> WatchReply {
        self.watch_interrupt = Arc::clone(interrupt);
        match op {
            WatchOp::Add(expr) => {
                let revision = self.session.project_revision();
                let calculated = self.calculate_watch(&expr, interrupt);
                interrupt.store(false, Ordering::Release);
                match calculated {
                    Ok(attempt) => {
                        WatchReply::Watches(vec![self.watches.add(&expr, revision, attempt)])
                    }
                    Err(refusal) => WatchReply::Refused(refusal),
                }
            }
            WatchOp::List => WatchReply::Watches(self.watches.list().to_vec()),
            WatchOp::Remove(id) if self.watches.remove(id) => WatchReply::Removed(id),
            WatchOp::Remove(id) => WatchReply::Refused(format!("no watch #{id}")),
        }
    }

    /// Recalculates every watch after an accepted reload and appends the
    /// results to its summary; after a save that was not accepted, keeps
    /// each watch's last value and says so.
    pub(super) fn refresh_watches(&mut self, outcome: ReloadOutcome) -> ReloadOutcome {
        if self.watches.is_empty() {
            return outcome;
        }
        match outcome {
            ReloadOutcome::HotSwapped {
                revision,
                changed_modules,
                reused_modules,
                summary,
            } => {
                self.recalculate_watches();
                ReloadOutcome::HotSwapped {
                    revision,
                    changed_modules,
                    reused_modules,
                    summary: self.watches.append_to(summary),
                }
            }
            ReloadOutcome::FullReloaded {
                revision,
                changed_modules,
                reused_modules,
                summary,
                notices,
            } => {
                self.recalculate_watches();
                ReloadOutcome::FullReloaded {
                    revision,
                    changed_modules,
                    reused_modules,
                    summary: self.watches.append_to(summary),
                    notices,
                }
            }
            ReloadOutcome::Error {
                diagnostics,
                message,
                already_reported,
            } => {
                self.watches.keep_all("save rejected");
                ReloadOutcome::Error {
                    diagnostics,
                    message: self.watches.append_to(message),
                    already_reported,
                }
            }
            ReloadOutcome::NeedsConfirmation { .. } => {
                self.watches
                    .keep_all("an incompatible change waits for `:reload!`");
                outcome
            }
            ReloadOutcome::Unchanged => outcome,
        }
    }

    /// Ctrl-C cancels the whole refresh: the watch it stops and those after
    /// it keep their last values, and the flag is cleared for the session.
    fn recalculate_watches(&mut self) {
        let revision = self.session.project_revision();
        let interrupt = Arc::clone(&self.watch_interrupt);
        let pinned: Vec<(u32, String)> = self
            .watches
            .list()
            .iter()
            .map(|w| (w.id, w.expr.clone()))
            .collect();
        for (id, expr) in pinned {
            let attempt = if interrupt.load(Ordering::Acquire) {
                Attempt::Interrupted
            } else {
                self.calculate_watch(&expr, &interrupt)
                    .unwrap_or_else(Attempt::Failed)
            };
            self.watches.record(id, revision, attempt);
        }
        interrupt.store(false, Ordering::Release);
    }

    /// One calculation of `expr`. `Err` is a refusal or a check error,
    /// found before anything runs.
    fn calculate_watch(
        &mut self,
        expr: &str,
        interrupt: &Arc<AtomicBool>,
    ) -> Result<Attempt, String> {
        let color = self.print_options.color;
        let view = self
            .session
            .check_view(expr, None)
            .map_err(|d| vm_errors::render_diagnostics(&self.session, &d, color))?;
        if let Some(reason) = self.session.watch_refusal(&view) {
            return Err(format!("cannot watch `{expr}`: {reason}"));
        }
        let entry = MemoryName::new(VIEW_MODULE, "it");
        let mut lowered = lower::lower(&view.compilation, slice::from_ref(&entry), false)
            .map_err(|err| format!("VM lowering failed: {err}"))?;
        accelerate_list_range(&mut lowered.program);

        let mut config = self.host.config().clone();
        config.sandbox = SandboxConfig::untrusted();
        config.sandbox.limits.wall_time_ms = Some(self.watch_budget_ms);
        let mut host = ReplHost::with_config(config);
        host.session_mut()
            .set_runtime(self.host.session().runtime());
        for module in &view.compilation.modules {
            if !module.name.starts_with("Repl.") && !module.test {
                register_compiled_module_types(&mut host, module);
            }
        }
        let outcome = host.eval_expression(
            &ExpressionRequest {
                program: &lowered.program,
                entry: &entry,
                show_entry: None,
                value_type: view.value_type.as_ref(),
                type_ctx: &TypePrintContext::from_compilation(&view.compilation, VIEW_MODULE),
                limits: &self.print_options.limits,
                root: None,
                await_task: false,
            },
            Some(Arc::clone(interrupt)),
        );
        let leaked = host.shutdown().err();
        let ty = view.signature.unwrap_or_default();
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
            }) => Attempt::Failed(format!(
                "stopped after {} ms, the time a watch calculation gets",
                self.watch_budget_ms
            )),
            PrintableEvalOutcome::Other(other) => Attempt::Failed(describe(other)),
        };
        Ok(match (attempt, leaked) {
            (Attempt::Value { .. }, Some(leak)) => Attempt::Failed(leak),
            (attempt, _) => attempt,
        })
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
