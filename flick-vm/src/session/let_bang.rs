use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use flick_core::ir::memory::{Name, Program};
use flick_core::repl::{PrintLimits, PrintableValue, TypePrintContext};
use flick_core::types::Type;

use super::format::{
    describe_cause, extract_unhandled_effect, extract_value, is_interrupt_cause, render_value,
};
use super::{EvalOutcome, VmSession};
use crate::reference::{Error, ExecutionReport, ProgramOutcome};

impl VmSession {
    /// Evaluates a REPL `let! <pattern> = <expr>` binding once, awaiting its task
    /// under `Host.live`, installed `:provide` layers, and installed `:handle`
    /// handlers, stores the resulting pure value in `val_entry`, and eagerly
    /// initializes every pattern binder in `binders`.
    #[expect(clippy::too_many_arguments, reason = "REPL let! evaluation inputs")]
    pub fn eval_let_bang(
        &mut self,
        incoming: &Program,
        module: &str,
        rhs_entry: &Name,
        val_entry: &Name,
        binders: &[Name],
        root: Option<&Name>,
        await_task: bool,
        interrupt: Option<&Arc<AtomicBool>>,
    ) -> EvalOutcome {
        let mut roots = Vec::with_capacity(1 + binders.len());
        roots.push(rhs_entry.clone());
        roots.extend(binders.iter().cloned());
        if let Some(denied) = self.check_link_capabilities(incoming, &roots) {
            return denied;
        }
        self.program.load(incoming);
        if let Some(err_outcome) = self.ensure_root_layer(root, interrupt.cloned()) {
            self.rollback_module(module);
            return err_outcome;
        }
        let report = self.run_global(rhs_entry, await_task, interrupt.cloned());
        let mut stdout = report.stdout;
        let value = match report.outcome {
            ProgramOutcome::Returned(value) => value,
            other => {
                let outcome = self.classify_non_value_outcome(other, stdout);
                self.rollback_module(module);
                return outcome;
            }
        };
        if binders.is_empty() {
            if let Err(err) = self.heap.drop_value(value) {
                self.rollback_module(module);
                return EvalOutcome::Fault {
                    message: err.to_string(),
                    stdout,
                };
            }
            return EvalOutcome::Declaration { stdout };
        }
        if let Some(prev) = self.persistent.globals.insert(val_entry.clone(), value) {
            let _ = self.heap.drop_value(prev);
        }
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
            let report = self.run_global(binder, false, interrupt.cloned());
            stdout.push_str(&report.stdout);
            match report.outcome {
                ProgramOutcome::Returned(bound_val) => {
                    if let Err(err) = self.heap.drop_value(bound_val) {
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

    pub(super) fn classify_value_report(&mut self, report: ExecutionReport) -> EvalOutcome {
        let stdout = report.stdout;
        match report.outcome {
            ProgramOutcome::Returned(value) => {
                let rendered = render_value(&self.heap, &value);
                let drop_res = self.heap.drop_value(value);
                match (rendered, drop_res) {
                    (Ok(rendered), Ok(())) => EvalOutcome::Value { rendered, stdout },
                    (Err(err), _) | (_, Err(err)) => EvalOutcome::Fault {
                        message: err.to_string(),
                        stdout,
                    },
                }
            }
            other => self.classify_non_value_outcome(other, stdout),
        }
    }

    pub(super) fn classify_non_value_outcome(
        &mut self,
        outcome: ProgramOutcome,
        stdout: String,
    ) -> EvalOutcome {
        match outcome {
            ProgramOutcome::Returned(value) => {
                let _ = self.heap.drop_value(value);
                EvalOutcome::Declaration { stdout }
            }
            ProgramOutcome::Raised(value) => {
                let rendered =
                    render_value(&self.heap, &value).unwrap_or_else(|_| "<typed error>".to_owned());
                let _ = self.heap.drop_value(value);
                EvalOutcome::TypedError { rendered, stdout }
            }
            ProgramOutcome::Failed(cause) => {
                if is_interrupt_cause(&self.heap, &cause) {
                    let _ = self.heap.drop_cause(cause);
                    return EvalOutcome::Interrupted { stdout };
                }
                if let Some((effect, op)) = extract_unhandled_effect(&self.heap, &cause) {
                    let _ = self.heap.drop_cause(cause);
                    return EvalOutcome::UnhandledEffect { effect, op, stdout };
                }
                let message = describe_cause(&self.heap, &cause);
                let _ = self.heap.drop_cause(cause);
                EvalOutcome::Fault { message, stdout }
            }
            ProgramOutcome::Fault(Error::MissingHandler { effect, op }) => {
                EvalOutcome::UnhandledEffect { effect, op, stdout }
            }
            ProgramOutcome::Fault(Error::CapabilityDenied {
                capability,
                binding,
            }) => EvalOutcome::CapabilityDenied {
                capability,
                binding,
                span: None,
                stdout,
            },
            ProgramOutcome::Fault(Error::LimitExceeded(kind)) => EvalOutcome::LimitExceeded {
                kind,
                message: format!("sandbox {kind}"),
                stdout,
            },
            ProgramOutcome::Fault(err) => EvalOutcome::Fault {
                message: err.to_string(),
                stdout,
            },
        }
    }

    pub(super) fn rollback_module(&mut self, module: &str) {
        let mut affected: Vec<Name> = self
            .program
            .program()
            .globals
            .iter()
            .filter(|g| g.name.module == module)
            .map(|g| g.name.clone())
            .collect();
        if !affected.is_empty() {
            let dependents = self.program.reverse_binding_dependents(&affected);
            affected.extend(dependents);
            self.invalidate_prepared_caches(&affected);
        }
        let to_remove: Vec<Name> = self
            .persistent
            .globals
            .keys()
            .filter(|name| name.module == module)
            .cloned()
            .collect();
        for name in to_remove {
            if let Some(val) = self.persistent.globals.remove(&name) {
                let _ = self.heap.drop_value(val);
            }
        }
        let _ = self.program.unload_module(module);
        let live_codes = self.all_pinned_codes();
        self.program.reclaim_retired_codes(&live_codes);
    }

    /// Extracts an engine-independent [`PrintableValue`] for an already
    /// initialized persistent global (such as a committed `let!` binder)
    /// without re-evaluating anything.
    pub fn extract_global_printable(
        &self,
        name: &Name,
        ty: Option<&Type>,
        ctx: &TypePrintContext,
        limits: &PrintLimits,
    ) -> Option<PrintableValue> {
        let value = self.persistent.globals.get(name)?;
        extract_value(&self.heap, value, ty, ctx, limits).ok()
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use flick_core::ir::memory::{
        self, Block, Exit, Function, Global, Instruction, Name, Operation, Program,
    };

    use crate::session::VmSession;

    #[test]
    fn rollback_module_reclaims_recursive_functions_so_program_stays_valid() {
        let mut session = VmSession::new();
        let rec_name = Name::new("Repl.P2", "spin");
        let mut functions = BTreeMap::new();
        functions.insert(
            0,
            Function {
                params: Vec::new(),
                body: Block {
                    instructions: vec![Instruction::Let {
                        binding: 0,
                        value: Operation::Global(rec_name.clone()),
                    }],
                    exit: Exit::Return(0),
                },
            },
        );
        let incoming = Program {
            functions,
            globals: vec![Global {
                name: rec_name,
                initializer: 0,
            }],
            ..Program::default()
        };
        session.program.load(&incoming);
        session.rollback_module("Repl.P2");

        memory::validate_program(session.program.program())
            .expect("rolled-back module must not leave functions referencing removed globals");
        session.shutdown().expect("clean zero-leak shutdown");
    }
}
