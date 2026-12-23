//! Phrase, declaration, `:handle`, and `:provide` evaluation on [`VmSession`].

use std::slice;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use flick_core::ir::memory::{Name, Program};
use flick_core::repl::{PrintLimits, PrintableValue, TypePrintContext};
use flick_core::types::Type;

use super::format::{extract_string, extract_value};
use super::{
    EvalOutcome, HandlerKind, InstalledHandler, InstalledLayer, PrintableEvalOutcome, VmSession,
};
use crate::reference::{
    ExecutionReport, ProgramOutcome, SessionHandlerKind, SessionRunSpec, Value,
    build_session_layer_value, execute_session_apply, execute_session_step,
};
use crate::sandbox::{SandboxError, check_program_capabilities};

impl VmSession {
    /// Match `SessionProgram::load`. existing globals win when a phrase
    /// brings another copy of a previously loaded dependency.
    pub(crate) fn check_services(
        &self,
        incoming: &Program,
        roots: &[Name],
        root_layer: Option<&Name>,
    ) -> Result<(), String> {
        let with_layer;
        let roots = if let Some(layer) = root_layer.filter(|_| self.root_layer.is_none()) {
            with_layer = roots.iter().chain([layer]).cloned().collect::<Vec<_>>();
            &with_layer[..]
        } else {
            roots
        };
        self.runtime
            .check_linked(incoming, self.program.program(), Some(roots))
            .map_err(|err| err.to_string())
    }

    pub(super) fn check_link(
        &self,
        incoming: &Program,
        roots: &[Name],
        root_layer: Option<&Name>,
    ) -> Option<EvalOutcome> {
        if let Err(message) = self.check_services(incoming, roots, root_layer) {
            return Some(EvalOutcome::Fault {
                message,
                stdout: String::new(),
            });
        }
        match check_program_capabilities(incoming, Some(roots), self.sandbox.capabilities) {
            Ok(()) => None,
            Err(SandboxError::CapabilityDenied {
                capability,
                binding,
                span,
            }) => Some(EvalOutcome::CapabilityDenied {
                capability,
                binding,
                span,
                stdout: String::new(),
            }),
            Err(other) => Some(EvalOutcome::Fault {
                message: other.to_string(),
                stdout: String::new(),
            }),
        }
    }

    /// Evaluates a phrase expression (`Repl.P<n>.it`), optionally auto-awaiting tasks
    /// under `Host.live`, installed `:provide` layers, and installed `:handle` handlers.
    pub fn eval_phrase(
        &mut self,
        incoming: &Program,
        entry: &Name,
        root: Option<&Name>,
        await_task: bool,
        interrupt: Option<Arc<AtomicBool>>,
    ) -> EvalOutcome {
        if let Some(denied) = self.check_link(incoming, slice::from_ref(entry), root) {
            return denied;
        }
        self.program.load(incoming);
        #[cfg(all(feature = "vm-plugins", not(target_arch = "wasm32")))]
        if let Err(message) = self.relink_vm_plugins() {
            self.rollback_module(&entry.module);
            return EvalOutcome::Fault {
                message,
                stdout: String::new(),
            };
        }
        if let Some(err_outcome) = self.ensure_root_layer(root, interrupt.clone()) {
            self.rollback_module(&entry.module);
            return err_outcome;
        }
        let report = self.run_global(entry, await_task, interrupt);
        let outcome = self.classify_value_report(report);
        if matches!(
            outcome,
            EvalOutcome::TypedError { .. }
                | EvalOutcome::UnhandledEffect { .. }
                | EvalOutcome::Interrupted { .. }
                | EvalOutcome::CapabilityDenied { .. }
                | EvalOutcome::LimitExceeded { .. }
                | EvalOutcome::Fault { .. }
        ) {
            self.rollback_module(&entry.module);
        }
        outcome
    }

    /// Evaluates a phrase expression (`Repl.P<n>.it`) and returns an
    /// engine-independent [`PrintableValue`], applying an explicit `Show`
    /// override closure (`show_fn`) when provided, or extracting structurally
    /// under `value_type`, `type_ctx`, and `limits`.
    #[expect(clippy::too_many_arguments, reason = "typed REPL phrase evaluation")]
    pub fn eval_phrase_printable(
        &mut self,
        incoming: &Program,
        entry: &Name,
        show_fn: Option<&Name>,
        value_type: Option<&Type>,
        type_ctx: &TypePrintContext,
        limits: &PrintLimits,
        root: Option<&Name>,
        await_task: bool,
        interrupt: Option<Arc<AtomicBool>>,
    ) -> PrintableEvalOutcome {
        let mut roots = vec![entry.clone()];
        if let Some(show_name) = show_fn {
            roots.push(show_name.clone());
        }
        if let Some(denied) = self.check_link(incoming, &roots, root) {
            return PrintableEvalOutcome::Other(denied);
        }
        self.program.load(incoming);
        #[cfg(all(feature = "vm-plugins", not(target_arch = "wasm32")))]
        if let Err(message) = self.relink_vm_plugins() {
            self.rollback_module(&entry.module);
            return PrintableEvalOutcome::Other(EvalOutcome::Fault {
                message,
                stdout: String::new(),
            });
        }
        if let Some(err_outcome) = self.ensure_root_layer(root, interrupt.clone()) {
            self.rollback_module(&entry.module);
            return PrintableEvalOutcome::Other(err_outcome);
        }
        let report = self.run_global(entry, await_task, interrupt.clone());
        let mut stdout = report.stdout;
        let value = match report.outcome {
            ProgramOutcome::Returned(val) => val,
            other => {
                let outcome = self.classify_non_value_outcome(other, stdout);
                self.rollback_module(&entry.module);
                return PrintableEvalOutcome::Other(outcome);
            }
        };
        if let Some(show_name) = show_fn {
            let show_report = self.run_apply(show_name, value, interrupt);
            stdout.push_str(&show_report.stdout);
            match show_report.outcome {
                ProgramOutcome::Returned(str_val) => {
                    let extracted = extract_string(&self.heap, &str_val);
                    let drop_res = self.heap.drop_value(str_val);
                    return match (extracted, drop_res) {
                        (Ok(Some(text)), Ok(())) => PrintableEvalOutcome::Value {
                            value: PrintableValue::Shown(text),
                            stdout,
                        },
                        (Ok(None), Ok(())) => {
                            self.rollback_module(&entry.module);
                            PrintableEvalOutcome::Other(EvalOutcome::Fault {
                                message: "`Show.show` did not return a String".to_owned(),
                                stdout,
                            })
                        }
                        (Err(err), _) | (_, Err(err)) => {
                            self.rollback_module(&entry.module);
                            PrintableEvalOutcome::Other(EvalOutcome::Fault {
                                message: err.to_string(),
                                stdout,
                            })
                        }
                    };
                }
                other => {
                    let outcome = self.classify_non_value_outcome(other, stdout);
                    self.rollback_module(&entry.module);
                    return PrintableEvalOutcome::Other(outcome);
                }
            }
        }
        let view = extract_value(&self.heap, &value, value_type, type_ctx, limits);
        let drop_res = self.heap.drop_value(value);
        match (view, drop_res) {
            (Ok(view), Ok(())) => PrintableEvalOutcome::Value {
                value: view,
                stdout,
            },
            (Err(err), _) | (_, Err(err)) => {
                self.rollback_module(&entry.module);
                PrintableEvalOutcome::Other(EvalOutcome::Fault {
                    message: err.to_string(),
                    stdout,
                })
            }
        }
    }

    /// Loads a declaration phrase and eagerly initializes its value globals.
    pub fn eval_declarations(
        &mut self,
        incoming: &Program,
        module: &str,
        entries: &[Name],
        root: Option<&Name>,
        interrupt: Option<&Arc<AtomicBool>>,
    ) -> EvalOutcome {
        let roots: Vec<Name> = if entries.is_empty() {
            incoming
                .globals
                .iter()
                .filter(|g| g.name.module == module)
                .map(|g| g.name.clone())
                .collect()
        } else {
            entries.to_vec()
        };
        if let Some(denied) = self.check_link(incoming, &roots, root) {
            return denied;
        }
        self.program.load(incoming);
        #[cfg(all(feature = "vm-plugins", not(target_arch = "wasm32")))]
        if let Err(message) = self.relink_vm_plugins() {
            self.rollback_module(module);
            return EvalOutcome::Fault {
                message,
                stdout: String::new(),
            };
        }
        if let Some(err_outcome) = self.ensure_root_layer(root, interrupt.cloned()) {
            self.rollback_module(module);
            return err_outcome;
        }
        let mut stdout = String::new();
        for entry in entries {
            if !self
                .program
                .program()
                .globals
                .iter()
                .any(|g| &g.name == entry)
            {
                continue;
            }
            let report = self.run_global(entry, false, interrupt.cloned());
            stdout.push_str(&report.stdout);
            match report.outcome {
                ProgramOutcome::Returned(value) => {
                    if let Err(err) = self.heap.drop_value(value) {
                        self.rollback_module(module);
                        return EvalOutcome::Fault {
                            message: err.to_string(),
                            stdout,
                        };
                    }
                }
                other => {
                    let outcome = self.classify_non_value_outcome(other, stdout);
                    self.rollback_module(module);
                    return outcome;
                }
            }
        }
        EvalOutcome::Declaration { stdout }
    }

    /// Evaluates and installs a session-wide `:handle` closure wrapping subsequent phrases.
    pub fn install_handler(
        &mut self,
        incoming: &Program,
        entry: &Name,
        root: Option<&Name>,
        kind: HandlerKind,
        handled_effects: Vec<String>,
        interrupt: Option<Arc<AtomicBool>>,
    ) -> EvalOutcome {
        if let Some(denied) = self.check_link(incoming, slice::from_ref(entry), root) {
            return denied;
        }
        self.program.load(incoming);
        if let Some(err_outcome) = self.ensure_root_layer(root, interrupt.clone()) {
            self.rollback_module(&entry.module);
            return err_outcome;
        }
        let report = self.run_global(entry, false, interrupt);
        let stdout = report.stdout;
        match report.outcome {
            ProgramOutcome::Returned(closure) => {
                self.handlers.push(InstalledHandler {
                    global: entry.clone(),
                    closure,
                    kind,
                    handled_effects,
                });
                EvalOutcome::Declaration { stdout }
            }
            other => {
                self.rollback_module(&entry.module);
                self.classify_non_value_outcome(other, stdout)
            }
        }
    }

    /// Evaluates and installs a session-wide `:provide` layer on top of `Host.live`.
    pub fn install_layer(
        &mut self,
        incoming: &Program,
        entry: &Name,
        root: Option<&Name>,
        provided_services: Vec<String>,
        interrupt: Option<Arc<AtomicBool>>,
    ) -> EvalOutcome {
        if let Some(denied) = self.check_link(incoming, slice::from_ref(entry), root) {
            return denied;
        }
        self.program.load(incoming);
        if let Some(err_outcome) = self.ensure_root_layer(root, interrupt.clone()) {
            self.rollback_module(&entry.module);
            return err_outcome;
        }
        let provided_reps: Vec<Value> = self
            .layers
            .iter()
            .map(|l| l.value.representation())
            .collect();
        let spec = SessionRunSpec {
            entry,
            await_task: false,
            root_layer: self.root_layer.as_ref(),
            provided_layers: &provided_reps,
            handlers: &[],
            fuel: self.fuel,
            host_mode: self.host_mode,
            program_args: &self.program_args,
            external_interrupt: interrupt,
            synthetic_codes: super::program::SessionProgram::synthetic_codes(),
            sandbox: &self.sandbox,
        };
        let report = build_session_layer_value(
            &mut self.heap,
            self.program.program(),
            self.execution,
            &mut self.persistent,
            &spec,
            self.host_callbacks.as_deref_mut(),
        );
        let stdout = report.stdout;
        match report.outcome {
            ProgramOutcome::Returned(layer_val) => {
                self.layers.push(InstalledLayer {
                    global: entry.clone(),
                    value: layer_val,
                    provided_services,
                });
                EvalOutcome::Declaration { stdout }
            }
            other => {
                self.rollback_module(&entry.module);
                self.classify_non_value_outcome(other, stdout)
            }
        }
    }

    pub(crate) fn ensure_root_layer(
        &mut self,
        root: Option<&Name>,
        interrupt: Option<Arc<AtomicBool>>,
    ) -> Option<EvalOutcome> {
        if self.root_layer.is_some() {
            return None;
        }
        let root_name = root?;
        if !self
            .program
            .program()
            .globals
            .iter()
            .any(|g| &g.name == root_name)
        {
            return None;
        }
        let spec = SessionRunSpec {
            entry: root_name,
            await_task: false,
            root_layer: None,
            provided_layers: &[],
            handlers: &[],
            fuel: self.fuel,
            host_mode: self.host_mode,
            program_args: &self.program_args,
            external_interrupt: interrupt,
            synthetic_codes: super::program::SessionProgram::synthetic_codes(),
            sandbox: &self.sandbox,
        };
        let report = execute_session_step(
            &mut self.heap,
            self.program.program(),
            self.execution,
            &mut self.persistent,
            &spec,
            self.host_callbacks.as_deref_mut(),
        );
        match report.outcome {
            ProgramOutcome::Returned(layer) => {
                self.root_layer = Some(layer);
                self.root_layer_name = Some(root_name.clone());
                None
            }
            other => Some(self.classify_non_value_outcome(other, report.stdout)),
        }
    }

    pub(super) fn run_global(
        &mut self,
        entry: &Name,
        await_task: bool,
        interrupt: Option<Arc<AtomicBool>>,
    ) -> ExecutionReport {
        let provided_reps: Vec<Value> = self
            .layers
            .iter()
            .map(|l| l.value.representation())
            .collect();
        let handler_reps: Vec<(Value, SessionHandlerKind)> = self
            .handlers
            .iter()
            .map(|h| (h.closure.representation(), h.kind.into()))
            .collect();
        let spec = SessionRunSpec {
            entry,
            await_task,
            root_layer: self.root_layer.as_ref(),
            provided_layers: &provided_reps,
            handlers: &handler_reps,
            fuel: self.fuel,
            host_mode: self.host_mode,
            program_args: &self.program_args,
            external_interrupt: interrupt,
            synthetic_codes: super::program::SessionProgram::synthetic_codes(),
            sandbox: &self.sandbox,
        };
        let prev_mod = self.heap.set_allocation_module(Some(&entry.module));
        let report = execute_session_step(
            &mut self.heap,
            self.program.program(),
            self.execution,
            &mut self.persistent,
            &spec,
            self.host_callbacks.as_deref_mut(),
        );
        self.heap.restore_allocation_module(prev_mod);
        report
    }

    pub(super) fn run_apply(
        &mut self,
        fn_entry: &Name,
        arg: Value,
        interrupt: Option<Arc<AtomicBool>>,
    ) -> ExecutionReport {
        let provided_reps: Vec<Value> = self
            .layers
            .iter()
            .map(|l| l.value.representation())
            .collect();
        let handler_reps: Vec<(Value, SessionHandlerKind)> = self
            .handlers
            .iter()
            .map(|h| (h.closure.representation(), h.kind.into()))
            .collect();
        let spec = SessionRunSpec {
            entry: fn_entry,
            await_task: false,
            root_layer: self.root_layer.as_ref(),
            provided_layers: &provided_reps,
            handlers: &handler_reps,
            fuel: self.fuel,
            host_mode: self.host_mode,
            program_args: &self.program_args,
            external_interrupt: interrupt,
            synthetic_codes: super::program::SessionProgram::synthetic_codes(),
            sandbox: &self.sandbox,
        };
        let prev_mod = self.heap.set_allocation_module(Some(&fn_entry.module));
        let report = execute_session_apply(
            &mut self.heap,
            self.program.program(),
            self.execution,
            &mut self.persistent,
            &spec,
            fn_entry,
            arg,
            self.host_callbacks.as_deref_mut(),
        );
        self.heap.restore_allocation_module(prev_mod);
        report
    }
}
