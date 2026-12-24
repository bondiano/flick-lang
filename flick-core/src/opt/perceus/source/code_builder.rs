//! ANF block and function builder with pre-order source span tracking.

use flick_ir::MemoryEvidence;
#[cfg(not(target_arch = "wasm32"))]
use flick_ir::OwnershipEvidence;

use crate::ir::memory::{Block, Exit, Instruction, Local, MemorySpan, Operation};
use crate::source::Span;

use super::LowerError;

/// A lowered memory-IR block paired with pre-order source spans for each `emit`.
pub(super) struct SpannedBlock {
    pub(super) block: Block,
    pub(super) spans: Vec<MemorySpan>,
    pub(super) evidence: Vec<(usize, MemoryEvidence)>,
    #[cfg(not(target_arch = "wasm32"))]
    pub(super) ownership: Vec<(usize, OwnershipEvidence)>,
    /// Source binders of parameters and of `emit`s, numbered as `spans`.
    pub(super) names: Vec<(NameSite, String)>,
}

/// What a source binder names: a parameter, or the value of an `emit`.
#[derive(Clone, Copy)]
pub(super) enum NameSite {
    Param(Local),
    Emit(usize),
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
    pub(super) evidence: Vec<(usize, MemoryEvidence)>,
    #[cfg(not(target_arch = "wasm32"))]
    pub(super) ownership: Vec<(usize, OwnershipEvidence)>,
    names: Vec<(NameSite, String)>,
    pub(super) saturation: Option<Saturation>,
}

/// A call that hands a foreign function all its arguments at once.
pub(super) enum Saturation {
    /// The arguments, until the operation behind the function takes them.
    Waiting(Vec<Local>),
    /// What the operation gave.
    Done(Local),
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
            evidence: Vec::new(),
            #[cfg(not(target_arch = "wasm32"))]
            ownership: Vec::new(),
            names: Vec::new(),
            saturation: None,
        }
    }

    /// The waiting arguments of a foreign function, when an operation of
    /// `arity` takes them all.
    pub(super) fn take_waiting(&mut self, arity: usize) -> Option<Vec<Local>> {
        match self.saturation.take() {
            Some(Saturation::Waiting(arguments)) if arguments.len() == arity => Some(arguments),
            other => {
                self.saturation = other;
                None
            }
        }
    }

    /// Records that source binder `name` denotes `local`, when this builder
    /// defines it. A local of a predecessor block keeps the name it has there.
    pub(super) fn name(&mut self, local: Local, name: &str) {
        let site = if self.params.contains(&local) {
            NameSite::Param(local)
        } else if let Some(emit) = self.instructions.iter().rposition(
            |instruction| matches!(instruction, Instruction::Let { binding, .. } if *binding == local),
        ) {
            NameSite::Emit(emit)
        } else {
            return;
        };
        self.names.push((site, name.to_owned()));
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

    /// A storage expression emits its payload operation after its operands.
    pub(super) fn record_evidence(&mut self, local: Local, evidence: &MemoryEvidence) {
        debug_assert!(
            matches!(self.instructions.last(), Some(Instruction::Let { binding, .. }) if *binding == local)
        );
        self.evidence.push((self.spans.len() - 1, evidence.clone()));
    }

    /// Records validated ownership/exclusivity evidence attached to `local`'s emitting instruction.
    #[cfg(not(target_arch = "wasm32"))]
    pub(super) fn record_ownership(&mut self, local: Local, claim: &OwnershipEvidence) {
        debug_assert!(
            matches!(self.instructions.last(), Some(Instruction::Let { binding, .. }) if *binding == local)
        );
        self.ownership.push((self.spans.len() - 1, claim.clone()));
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
                evidence: self.evidence,
                #[cfg(not(target_arch = "wasm32"))]
                ownership: self.ownership,
                names: self.names,
            },
        }
    }

    pub(super) fn branch(
        mut self,
        condition: Local,
        then_: SpannedBlock,
        else_: SpannedBlock,
    ) -> SpannedBlock {
        let then_base = self.spans.len();
        let else_base = then_base + then_.spans.len();
        for (offset, names) in [(then_base, then_.names), (else_base, else_.names)] {
            self.names
                .extend(names.into_iter().map(|(site, name)| match site {
                    NameSite::Emit(emit) => (NameSite::Emit(offset + emit), name),
                    param @ NameSite::Param(_) => (param, name),
                }));
        }
        for (offset, sites) in [(then_base, then_.evidence), (else_base, else_.evidence)] {
            self.evidence
                .extend(sites.into_iter().map(|(i, e)| (offset + i, e)));
        }
        #[cfg(not(target_arch = "wasm32"))]
        for (offset, sites) in [(then_base, then_.ownership), (else_base, else_.ownership)] {
            self.ownership
                .extend(sites.into_iter().map(|(i, e)| (offset + i, e)));
        }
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
            evidence: self.evidence,
            #[cfg(not(target_arch = "wasm32"))]
            ownership: self.ownership,
            names: self.names,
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
            evidence: vec![],
            #[cfg(not(target_arch = "wasm32"))]
            ownership: vec![],
            names: vec![],
            saturation: None,
        }
    }
}
