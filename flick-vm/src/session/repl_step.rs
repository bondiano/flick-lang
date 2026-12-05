//! Cooperative single-threaded REPL stepping (`start_eval_repl_phrase`,
//! `step_repl_phrase`, `start_eval_repl_let_bang`, `step_repl_let_bang`) with
//! structured [`PrintableValue`] extraction and explicit `Show` overrides.

use flick_core::ir::memory::{Name, Program};
use flick_core::repl::{PrintLimits, PrintableValue, TypePrintContext};
use flick_core::types::Type;

use super::format::{extract_string, extract_value};
use super::{EvalOutcome, VmSession};
use crate::tier0::{ProgramOutcome, SessionStepStatus, step_session_eval};

/// Result of advancing a cooperative REPL phrase or `let!` evaluation by one
/// bounded fuel slice.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReplStepOutcome {
    /// The fuel slice completed and more VM work remains; call the step method
    /// again or [`VmSession::abandon`] to unwind scopes cleanly.
    Yielded { fuel_used: u64 },
    /// Expression phrase finished with a structured [`PrintableValue`].
    Value {
        value: PrintableValue,
        stdout: String,
    },
    /// `let!` phrase finished and committed its binders with extracted values
    /// (for plain-data transfer across engines).
    LetBang {
        binders: Vec<(String, PrintableValue)>,
        stdout: String,
    },
    /// Evaluation terminated with a non-value outcome (typed error, unhandled
    /// effect, interrupt, capability denial, sandbox limit, or fault).
    Other(EvalOutcome),
}

impl VmSession {
    /// Starts a cooperative evaluation of a REPL expression phrase (`entry`)
    /// with optional explicit `Show` closure (`show_fn`).
    ///
    /// # Errors
    /// Returns an [`EvalOutcome`] immediately if another evaluation is active,
    /// if static capability checks deny `entry` or `show_fn`, or if root-layer
    /// setup fails.
    pub fn start_eval_repl_phrase(
        &mut self,
        incoming: &Program,
        entry: &Name,
        show_fn: Option<&Name>,
        root: Option<&Name>,
        await_task: bool,
    ) -> Result<(), EvalOutcome> {
        if self.active_eval.is_some() {
            return Err(EvalOutcome::Fault {
                message: "an evaluation is already in progress; call step() or abandon() first"
                    .to_owned(),
                stdout: String::new(),
            });
        }
        let mut roots = vec![entry.clone()];
        if let Some(show_name) = show_fn {
            roots.push(show_name.clone());
        }
        if let Some(denied) = self.check_link_capabilities(incoming, &roots) {
            return Err(denied);
        }
        self.program.load(incoming);
        if let Some(err_outcome) = self.ensure_root_layer(root, None) {
            self.rollback_module(&entry.module);
            return Err(err_outcome);
        }
        self.start_eval_inner(entry, await_task, false, Some(entry.module.clone()))
    }

    /// Advances an active REPL expression phrase by up to `fuel` steps,
    /// applying `show_fn` (when provided) or structural [`extract_value`] on
    /// completion.
    pub fn step_repl_phrase(
        &mut self,
        fuel: u64,
        show_fn: Option<&Name>,
        limits: &PrintLimits,
    ) -> ReplStepOutcome {
        let ctx = TypePrintContext::default();
        self.step_repl_phrase_typed(fuel, show_fn, None, &ctx, limits)
    }

    /// [`Self::step_repl_phrase`] extracting the value under its checked
    /// type, as [`Self::eval_phrase_printable`] does.
    pub fn step_repl_phrase_typed(
        &mut self,
        fuel: u64,
        show_fn: Option<&Name>,
        value_type: Option<&Type>,
        ctx: &TypePrintContext,
        limits: &PrintLimits,
    ) -> ReplStepOutcome {
        let rollback_module = self
            .active_eval
            .as_ref()
            .and_then(|s| s.rollback_module.clone());
        match step_session_eval(
            &mut self.heap,
            self.program.program(),
            &mut self.persistent,
            &mut self.active_eval,
            fuel,
            self.host_callbacks.as_deref_mut(),
        ) {
            SessionStepStatus::Yielded { fuel_used } => ReplStepOutcome::Yielded { fuel_used },
            SessionStepStatus::Finished(report) => {
                let mut stdout = report.stdout;
                let value = match report.outcome {
                    ProgramOutcome::Returned(val) => val,
                    other => {
                        let outcome = self.classify_non_value_outcome(other, stdout);
                        if let Some(module) = rollback_module.as_deref() {
                            self.rollback_module(module);
                        }
                        return ReplStepOutcome::Other(outcome);
                    }
                };
                if let Some(show_name) = show_fn {
                    let show_report = self.run_apply(show_name, value, None);
                    stdout.push_str(&show_report.stdout);
                    return match show_report.outcome {
                        ProgramOutcome::Returned(str_val) => {
                            let extracted = extract_string(&self.heap, &str_val);
                            let drop_res = self.heap.drop_value(str_val);
                            match (extracted, drop_res) {
                                (Ok(Some(text)), Ok(())) => ReplStepOutcome::Value {
                                    value: PrintableValue::Shown(text),
                                    stdout,
                                },
                                (Ok(None), Ok(())) => {
                                    if let Some(module) = rollback_module.as_deref() {
                                        self.rollback_module(module);
                                    }
                                    ReplStepOutcome::Other(EvalOutcome::Fault {
                                        message: "`Show.show` did not return a String".to_owned(),
                                        stdout,
                                    })
                                }
                                (Err(err), _) | (_, Err(err)) => {
                                    if let Some(module) = rollback_module.as_deref() {
                                        self.rollback_module(module);
                                    }
                                    ReplStepOutcome::Other(EvalOutcome::Fault {
                                        message: err.to_string(),
                                        stdout,
                                    })
                                }
                            }
                        }
                        other => {
                            let outcome = self.classify_non_value_outcome(other, stdout);
                            if let Some(module) = rollback_module.as_deref() {
                                self.rollback_module(module);
                            }
                            ReplStepOutcome::Other(outcome)
                        }
                    };
                }
                let view = extract_value(&self.heap, &value, value_type, ctx, limits);
                let drop_res = self.heap.drop_value(value);
                match (view, drop_res) {
                    (Ok(view), Ok(())) => ReplStepOutcome::Value {
                        value: view,
                        stdout,
                    },
                    (Err(err), _) | (_, Err(err)) => {
                        if let Some(module) = rollback_module.as_deref() {
                            self.rollback_module(module);
                        }
                        ReplStepOutcome::Other(EvalOutcome::Fault {
                            message: err.to_string(),
                            stdout,
                        })
                    }
                }
            }
        }
    }

    /// Starts a cooperative evaluation of a REPL `let! <pattern> = <expr>`
    /// binding so long-running or looping `let!` RHS tasks can be interrupted
    /// cleanly.
    ///
    /// # Errors
    /// Returns an [`EvalOutcome`] immediately if another evaluation is active,
    /// if static capability checks deny `rhs_entry` or any binder, or if
    /// root-layer setup fails.
    pub fn start_eval_repl_let_bang(
        &mut self,
        incoming: &Program,
        module: &str,
        rhs_entry: &Name,
        binders: &[Name],
        root: Option<&Name>,
        await_task: bool,
    ) -> Result<(), EvalOutcome> {
        if self.active_eval.is_some() {
            return Err(EvalOutcome::Fault {
                message: "an evaluation is already in progress; call step() or abandon() first"
                    .to_owned(),
                stdout: String::new(),
            });
        }
        let mut roots = Vec::with_capacity(1 + binders.len());
        roots.push(rhs_entry.clone());
        roots.extend(binders.iter().cloned());
        if let Some(denied) = self.check_link_capabilities(incoming, &roots) {
            return Err(denied);
        }
        self.program.load(incoming);
        if let Some(err_outcome) = self.ensure_root_layer(root, None) {
            self.rollback_module(module);
            return Err(err_outcome);
        }
        self.start_eval_inner(rhs_entry, await_task, false, Some(module.to_owned()))
    }

    /// Advances an active cooperative `let!` evaluation by up to `fuel` steps.
    /// On RHS completion, commits `val_entry`, initializes all `binders`, and
    /// extracts each binder's [`PrintableValue`].
    pub fn step_repl_let_bang(
        &mut self,
        fuel: u64,
        module: &str,
        val_entry: &Name,
        binders: &[Name],
        limits: &PrintLimits,
    ) -> ReplStepOutcome {
        match step_session_eval(
            &mut self.heap,
            self.program.program(),
            &mut self.persistent,
            &mut self.active_eval,
            fuel,
            self.host_callbacks.as_deref_mut(),
        ) {
            SessionStepStatus::Yielded { fuel_used } => ReplStepOutcome::Yielded { fuel_used },
            SessionStepStatus::Finished(report) => {
                let mut stdout = report.stdout;
                let value = match report.outcome {
                    ProgramOutcome::Returned(val) => val,
                    other => {
                        let outcome = self.classify_non_value_outcome(other, stdout);
                        self.rollback_module(module);
                        return ReplStepOutcome::Other(outcome);
                    }
                };
                if binders.is_empty() {
                    if let Err(err) = self.heap.drop_value(value) {
                        self.rollback_module(module);
                        return ReplStepOutcome::Other(EvalOutcome::Fault {
                            message: err.to_string(),
                            stdout,
                        });
                    }
                    return ReplStepOutcome::LetBang {
                        binders: Vec::new(),
                        stdout,
                    };
                }
                if let Some(prev) = self.persistent.globals.insert(val_entry.clone(), value) {
                    let _ = self.heap.drop_value(prev);
                }
                let ctx = TypePrintContext::default();
                let mut extracted = Vec::with_capacity(binders.len());
                for binder in binders {
                    if !self
                        .program
                        .program()
                        .globals
                        .iter()
                        .any(|g| &g.name == binder)
                    {
                        continue;
                    }
                    let b_report = self.run_global(binder, false, None);
                    stdout.push_str(&b_report.stdout);
                    match b_report.outcome {
                        ProgramOutcome::Returned(bound_val) => {
                            let view = extract_value(&self.heap, &bound_val, None, &ctx, limits);
                            let drop_res = self.heap.drop_value(bound_val);
                            match (view, drop_res) {
                                (Ok(view), Ok(())) => extracted.push((binder.name.clone(), view)),
                                (Err(err), _) | (_, Err(err)) => {
                                    self.rollback_module(module);
                                    return ReplStepOutcome::Other(EvalOutcome::Fault {
                                        message: err.to_string(),
                                        stdout,
                                    });
                                }
                            }
                        }
                        other => {
                            let outcome = self.classify_non_value_outcome(other, stdout);
                            self.rollback_module(module);
                            return ReplStepOutcome::Other(outcome);
                        }
                    }
                }
                ReplStepOutcome::LetBang {
                    binders: extracted,
                    stdout,
                }
            }
        }
    }
}
