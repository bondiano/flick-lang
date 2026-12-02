//! ANF block and function builder with pre-order source span tracking.

use crate::ir::memory::{Block, Exit, Instruction, Local, MemorySpan, Operation};
use crate::source::Span;

use super::LowerError;

/// A lowered memory-IR block paired with pre-order source spans for each `emit`.
pub(super) struct SpannedBlock {
    pub(super) block: Block,
    pub(super) spans: Vec<MemorySpan>,
}

/// A lowered memory-IR function paired with pre-order source spans for each `emit`.
pub(super) struct SpannedFunction {
    pub(super) params: Vec<Local>,
    pub(super) body: SpannedBlock,
}

/// One ANF function under construction. Branches get their own builders,
/// never copies of the caller's continuation.
pub(super) struct Code {
    pub(super) params: Vec<Local>,
    pub(super) next: Local,
    pub(super) instructions: Vec<Instruction>,
    pub(super) spans: Vec<MemorySpan>,
}

impl Code {
    pub(super) fn new(params: Vec<Local>) -> Self {
        let next = params
            .iter()
            .copied()
            .max()
            .map_or(0, |last| last.saturating_add(1));
        Self {
            params,
            next,
            instructions: Vec::new(),
            spans: Vec::new(),
        }
    }

    pub(super) fn emit(&mut self, value: Operation, span: Span) -> Result<Local, LowerError> {
        let binding = self.next;
        self.next = self.next.checked_add(1).ok_or(LowerError::Limit(span))?;
        self.instructions.push(Instruction::Let { binding, value });
        self.spans.push(MemorySpan {
            file: span.file.index(),
            start: span.start,
            end: span.end,
        });
        Ok(binding)
    }

    pub(super) fn finish(self, value: Local) -> SpannedFunction {
        SpannedFunction {
            params: self.params,
            body: SpannedBlock {
                block: Block {
                    instructions: self.instructions,
                    exit: Exit::Return(value),
                },
                spans: self.spans,
            },
        }
    }

    pub(super) fn branch(
        mut self,
        condition: Local,
        then_: SpannedBlock,
        else_: SpannedBlock,
    ) -> SpannedBlock {
        self.spans.extend(then_.spans);
        self.spans.extend(else_.spans);
        SpannedBlock {
            block: Block {
                instructions: self.instructions,
                exit: Exit::Branch {
                    condition,
                    then_: Box::new(then_.block),
                    else_: Box::new(else_.block),
                },
            },
            spans: self.spans,
        }
    }

    /// A successor inherits the allocated local namespace, but not the
    /// instructions or continuation of its predecessor.
    pub(super) fn successor(&self) -> Self {
        Self {
            params: self.params.clone(),
            next: self.next,
            instructions: vec![],
            spans: vec![],
        }
    }
}
