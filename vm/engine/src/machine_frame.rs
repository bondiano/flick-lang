//! Frame state and main-entry stage types for the Engine register VM.

use std::mem;

use flick_vm_core::flat::FlatVal;
use flick_vm_kernel::OwnerEvidence;

use super::machine_state::{End, RegVal};

/// Sparse frame-owned resources allocated only when a frame creates `let mut`
/// vars, opens iterators, or runs inside a recovery helper.
#[derive(Default)]
pub(super) struct FrameExtras {
    pub(super) vars: Vec<FlatVal>,
    pub(super) iterators: Vec<FlatVal>,
    pub(super) recovery_id: Option<usize>,
    pub(super) scratch_scope: Option<u64>,
}

pub(super) struct Frame {
    pub(super) code: usize,
    pub(super) pc: usize,
    pub(super) base: usize,
    pub(super) extras: Option<Box<FrameExtras>>,
    pub(super) evidence: Option<OwnerEvidence>,
    pub(super) end: End,
}

impl Frame {
    #[inline]
    pub(super) fn new(code: usize, base: usize, evidence: Option<OwnerEvidence>, end: End) -> Self {
        Self {
            code,
            pc: 0,
            base,
            extras: None,
            evidence,
            end,
        }
    }

    #[inline]
    pub(super) fn with_recovery(
        code: usize,
        base: usize,
        recovery_id: Option<usize>,
        evidence: Option<OwnerEvidence>,
        end: End,
    ) -> Self {
        let extras = recovery_id.map(|id| {
            Box::new(FrameExtras {
                vars: Vec::new(),
                iterators: Vec::new(),
                recovery_id: Some(id),
                scratch_scope: None,
            })
        });
        Self {
            code,
            pc: 0,
            base,
            extras,
            evidence,
            end,
        }
    }

    #[inline]
    pub(super) fn recovery_id(&self) -> Option<usize> {
        self.extras.as_deref().and_then(|e| e.recovery_id)
    }

    #[inline]
    pub(super) fn scratch_scope(&self) -> Option<u64> {
        self.extras.as_deref().and_then(|e| e.scratch_scope)
    }

    #[inline]
    pub(super) fn set_scratch_scope(&mut self, scope: Option<u64>) {
        if let Some(id) = scope {
            self.extras
                .get_or_insert_with(|| Box::new(FrameExtras::default()))
                .scratch_scope = Some(id);
        } else if let Some(extras) = self.extras.as_deref_mut() {
            extras.scratch_scope = None;
        }
    }

    #[inline]
    pub(super) fn has_resources(&self) -> bool {
        self.extras.as_deref().is_some_and(|e| {
            !e.vars.is_empty() || !e.iterators.is_empty() || e.scratch_scope.is_some()
        })
    }

    #[inline]
    pub(super) fn has_tail_blockers(&self) -> bool {
        self.extras.as_deref().is_some_and(|e| {
            !e.vars.is_empty() || !e.iterators.is_empty() || e.recovery_id.is_some()
        })
    }

    #[inline]
    pub(super) fn push_var(&mut self, root: FlatVal) {
        self.extras
            .get_or_insert_with(|| Box::new(FrameExtras::default()))
            .vars
            .push(root);
    }

    #[inline]
    pub(super) fn push_iterator(&mut self, root: FlatVal) {
        self.extras
            .get_or_insert_with(|| Box::new(FrameExtras::default()))
            .iterators
            .push(root);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum MainStage {
    Root { main: usize },
    RootValue { main: usize },
    Function,
    Task,
    Done,
}

const _: () = assert!(
    mem::size_of::<FlatVal>() <= 16,
    "FlatVal size regressed above 16 bytes"
);
const _: () = assert!(
    mem::size_of::<FlatVal>() == 8,
    "FlatVal should remain 8 bytes"
);
const _: () = assert!(
    mem::size_of::<RegVal>() <= 8,
    "RegVal size regressed above 8 bytes"
);
const _: () = assert!(
    mem::size_of::<End>() <= 24,
    "End enum size regressed above 24 bytes"
);
const _: () = assert!(
    mem::size_of::<Frame>() <= 96,
    "Frame size regressed above 96 bytes"
);
