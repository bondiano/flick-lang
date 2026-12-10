//! Phrases a debugger evaluates in a frame of the paused cooperative
//! evaluation, over copies of that frame's values.

use std::collections::BTreeSet;
use std::slice;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use flick_core::ir::memory::{Block, Exit, Instruction, Name, Operation, Program};
use flick_core::repl::{PrintLimits, TypePrintContext};
use flick_core::types::Type;

use super::format::extract_value;
use super::step::ActiveEval;
use super::{EvalOutcome, PrintableEvalOutcome, VmSession};
use crate::reference::{ProgramOutcome, Value};

fn fault(message: String, stdout: String) -> PrintableEvalOutcome {
    PrintableEvalOutcome::Other(EvalOutcome::Fault { message, stdout })
}

impl VmSession {
    /// Applies function global `entry` of `incoming` to the values `names`
    /// have in frame `frame` (innermost first) of the paused active
    /// evaluation: to the one value, to a tuple of several in order, or to
    /// `()` without names. The function gets copies, so the frame's values
    /// stay as they are; `incoming` is linked for this call only.
    #[expect(
        clippy::too_many_arguments,
        reason = "a phrase with its printing context"
    )]
    pub fn eval_in_active_frame(
        &mut self,
        incoming: &Program,
        entry: &Name,
        frame: usize,
        names: &[String],
        value_type: Option<&Type>,
        type_ctx: &TypePrintContext,
        limits: &PrintLimits,
        interrupt: Option<Arc<AtomicBool>>,
    ) -> PrintableEvalOutcome {
        let Some(ActiveEval::Reference(state)) = self.active_eval.as_ref() else {
            return fault("no evaluation is paused".to_owned(), String::new());
        };
        // Such a global would start initializing again, and run its effects twice.
        let pending: BTreeSet<&Name> = state.initializing().collect();
        let read = (incoming.functions.values()).find_map(|f| first_read(&f.body, &pending));
        if let Some(name) = read {
            let message = format!("`{}.{}` is still being computed", name.module, name.name);
            return fault(message, String::new());
        }
        let program = self.program.program();
        let mut values = Vec::with_capacity(names.len());
        for name in names {
            let copy = state
                .frame_value(program, frame, name)
                .ok_or_else(|| format!("frame {frame} has no value `{name}`"))
                .and_then(|value| self.heap.dup(value).map_err(|error| error.to_string()));
            match copy {
                Ok(value) => values.push(value),
                Err(message) => {
                    let _ = self.heap.drop_values(values);
                    return fault(message, String::new());
                }
            }
        }
        let argument = match values.len() {
            0 => Ok(Value::Unit),
            1 => Ok(values.remove(0)),
            _ => self.heap.construct("$tuple", values),
        };
        let argument = match argument {
            Ok(argument) => argument,
            Err(error) => return fault(error.to_string(), String::new()),
        };
        if let Some(denied) = self.check_link_capabilities(incoming, slice::from_ref(entry)) {
            let _ = self.heap.drop_value(argument);
            return PrintableEvalOutcome::Other(denied);
        }
        self.program.load(incoming);
        // The paused evaluation holds the session's globals while it runs.
        let Some(ActiveEval::Reference(mut paused)) = self.active_eval.take() else {
            unreachable!("checked Reference active evaluation above");
        };
        paused.lend_persistent(&mut self.persistent);
        let report = self.run_apply(entry, argument, interrupt);
        let outcome = match report.outcome {
            ProgramOutcome::Returned(value) => {
                let view = extract_value(&self.heap, &value, value_type, type_ctx, limits);
                match (view, self.heap.drop_value(value)) {
                    (Ok(value), Ok(())) => PrintableEvalOutcome::Value {
                        value,
                        stdout: report.stdout,
                    },
                    (Err(error), _) | (_, Err(error)) => fault(error.to_string(), report.stdout),
                }
            }
            other => {
                PrintableEvalOutcome::Other(self.classify_non_value_outcome(other, report.stdout))
            }
        };
        // The phrase's module only served this call.
        let _ = self.unload_module(&entry.module);
        paused.reclaim_persistent(&mut self.persistent);
        self.active_eval = Some(ActiveEval::Reference(paused));
        outcome
    }
}

/// The first global of `pending` that `block` or a branch of it reads.
fn first_read<'p>(block: &'p Block, pending: &BTreeSet<&Name>) -> Option<&'p Name> {
    let read = block
        .instructions
        .iter()
        .find_map(|instruction| match instruction {
            Instruction::Let {
                value: Operation::Global(name),
                ..
            } if pending.contains(name) => Some(name),
            _ => None,
        });
    read.or_else(|| match &block.exit {
        Exit::Branch { then_, else_, .. } => {
            first_read(then_, pending).or_else(|| first_read(else_, pending))
        }
        Exit::Return(_) => None,
    })
}
