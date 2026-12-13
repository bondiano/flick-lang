//! Shared non-owning lexical owner evidence and owner handle validation.

use flick_vm_core::{Error, Heap, OwnerHandle, Value};

/// Non-owning lexical owner identity retained by evidence operations and
/// recovery/handler scopes.
#[derive(Clone, Copy, Debug)]
pub struct OwnerEvidence {
    pub heap: usize,
    pub execution: usize,
    pub index: usize,
}

impl OwnerEvidence {
    /// Captures identity metadata from an active [`OwnerHandle`].
    pub const fn from_owner(owner: &OwnerHandle) -> Self {
        Self {
            heap: owner.heap(),
            execution: owner.execution(),
            index: owner.index(),
        }
    }

    /// Reconstructs an inert [`Value::Owner`] token for this evidence.
    pub const fn value(self) -> Value {
        Value::Owner(OwnerHandle::from_raw(self.heap, self.execution, self.index))
    }
}

/// Constructs an [`OwnerHandle`] scoped to `heap` and `execution`.
pub const fn owner_handle(heap: &Heap, execution: usize, index: usize) -> OwnerHandle {
    OwnerHandle::from_raw(heap.identity, execution, index)
}

/// Validates that `value` is a live [`Value::Owner`] belonging to `(heap, execution)`
/// and `owner_count`, returning its owner index.
pub fn owner_index(
    heap: &Heap,
    execution: usize,
    owner_count: usize,
    value: &Value,
) -> Result<usize, Error> {
    let Value::Owner(owner) = value else {
        return Err(Error::ExpectedOwner);
    };
    if owner.heap() != heap.identity || owner.execution() != execution {
        return Err(Error::ForeignOwner);
    }
    if owner.index() >= owner_count {
        return Err(Error::ForeignOwner);
    }
    Ok(owner.index())
}

/// Extracts optional [`OwnerEvidence`] from a `Value::Unit | Value::Owner(_)` operand.
pub fn decode_owner_evidence(value: &Value) -> Result<Option<OwnerEvidence>, Error> {
    match value {
        Value::Unit => Ok(None),
        Value::Owner(owner) => Ok(Some(OwnerEvidence::from_owner(owner))),
        _ => Err(Error::ExpectedOwner),
    }
}
