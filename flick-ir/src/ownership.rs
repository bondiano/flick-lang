//! Checked ownership, storage exclusivity, and bounded read-loan evidence
//! carried from the type checker and interfaces to backend optimizers.
//!
//! Three situations are kept strictly distinct:
//! 1. [`OwnershipFact::NonDuplicableMove`]: the source cannot duplicate a handle
//!    (`!Dup`: `linear` / `affine` / `Owned` / `Once`). Moving transfers the
//!    logical handle without introducing a runtime ownership box, but does not
//!    by itself prove the backing storage is writable-exclusive.
//! 2. [`OwnershipFact::ExclusiveAllocation`]: an exact writable allocation (or
//!    tracked subobject path) is proven exclusively owned with no escaping
//!    alias, shared subtree, retained slice, captured old version, retained
//!    foreign pointer, or unknown callback.
//! 3. [`OwnershipFact::ReadOnlyLoan`]: a field or record may be read for a
//!    bounded synchronous lifetime (such as `borrow_read` or a non-escaping
//!    field projection). Safe even when its parent is shared, and never
//!    authorizes mutation or destructive reuse.

use serde::{Deserialize, Serialize};

use crate::{StorageOp, StorageOwner};

/// Wire schema version for [`OwnershipEvidence`] and [`OwnershipSummary`].
pub const OWNERSHIP_EVIDENCE_VERSION: u8 = 1;

/// One navigation step into an aggregate or storage allocation.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum SubobjectStep {
    Field(String),
    Tuple(usize),
    CtorField { ctor: String, index: usize },
}

/// Target-independent subobject path from an allocation root.
/// An empty path addresses the root allocation itself.
#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct SubobjectPath(pub Vec<SubobjectStep>);

impl SubobjectPath {
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    #[must_use]
    pub fn root() -> Self {
        Self(Vec::new())
    }

    #[must_use]
    pub fn field(name: impl Into<String>) -> Self {
        Self(vec![SubobjectStep::Field(name.into())])
    }

    #[must_use]
    pub fn push(&self, step: SubobjectStep) -> Self {
        let mut next = self.0.clone();
        next.push(step);
        Self(next)
    }
}

/// Optional target capability required when an ownership/zero-copy contract is
/// mandatory rather than an optional optimization opportunity.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum OwnershipCapability {
    ZeroCopyMove,
    ExclusiveTransfer,
    ScratchSlot,
    ReadOnlyLoan,
}

impl OwnershipCapability {
    /// Capability name verified by backend handshake and target preflight.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ZeroCopyMove => "ownership.zero-copy-move",
            Self::ExclusiveTransfer => "ownership.exclusive-transfer",
            Self::ScratchSlot => "ownership.scratch-slot",
            Self::ReadOnlyLoan => "ownership.read-loan",
        }
    }
}

/// The three target-independent ownership/exclusivity/loan situations carried
/// to release lowering and backend optimizers.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum OwnershipFact {
    /// Source cannot duplicate this handle (`!Dup`); transfer without runtime box.
    NonDuplicableMove,
    /// Exact writable allocation or subobject proven exclusively owned.
    ExclusiveAllocation {
        #[serde(default, skip_serializing_if = "SubobjectPath::is_empty")]
        path: SubobjectPath,
    },
    /// Bounded read-only field/record loan; safe even on a shared parent, never writable.
    ReadOnlyLoan {
        #[serde(default, skip_serializing_if = "SubobjectPath::is_empty")]
        path: SubobjectPath,
        #[serde(default, skip_serializing_if = "std::ops::Not::not")]
        parent_may_be_shared: bool,
    },
}

/// Site binding an [`OwnershipEvidence`] claim to a concrete IR construct so
/// copying a stale claim onto another site or rewritten expression fails closed.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum OwnershipSite {
    /// Last-use move of a local binding.
    MoveLocal { binding: String },
    /// Closed record update or overlay over a local/storage root.
    RecordUpdate {
        binding: String,
        fields: Vec<String>,
    },
    /// Checked storage instruction (`Alloc`, `Load`, `Store`, `Borrow`, `Array*`).
    Storage { op: StorageOp, read_only: bool },
    /// Private aggregate returned destination or loop/tail-call scratch slot.
    AggregateSlot { binding: String },
    /// Call argument `index` passed to `(module, callee)` under its checked summary.
    CallArg {
        module: String,
        callee: String,
        index: usize,
    },
}

/// Validated ownership, exclusivity, or loan claim for one IR site.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OwnershipEvidence {
    pub version: u8,
    pub item: String,
    pub fact: OwnershipFact,
    pub site: OwnershipSite,
    /// When `Some`, backend capability preflight must enforce the contract;
    /// when `None`, backends may safely keep ordinary persistent storage.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub required_capability: Option<OwnershipCapability>,
}

impl OwnershipEvidence {
    /// Validates intrinsic version and fact-to-site compatibility without
    /// inspecting the surrounding module body.
    pub fn validate_shape(&self) -> Result<(), &'static str> {
        if self.version != OWNERSHIP_EVIDENCE_VERSION {
            return Err("unsupported ownership evidence version");
        }
        if self.item.is_empty() {
            return Err("ownership evidence requires a non-empty item name");
        }
        match (&self.fact, &self.site) {
            (
                OwnershipFact::ExclusiveAllocation { .. },
                OwnershipSite::Storage {
                    op,
                    read_only: true,
                },
            ) => {
                let _ = op;
                return Err("exclusive writable claim cannot bind a read-only storage loan");
            }
            (OwnershipFact::ExclusiveAllocation { .. }, OwnershipSite::Storage { op, .. }) => {
                if matches!(
                    op,
                    StorageOp::Load { .. }
                        | StorageOp::ArrayLoad { .. }
                        | StorageOp::ArrayLength
                        | StorageOp::ArrayToList { .. }
                        | StorageOp::SlotLoad { .. }
                        | StorageOp::SlotLength
                        | StorageOp::SlotToList { .. }
                        | StorageOp::StackBufferLength
                        | StorageOp::StackBufferLoad { .. }
                        | StorageOp::StackBufferCopyOut { .. }
                        | StorageOp::StackBufferAddr { .. }
                ) {
                    return Err("read-only storage operation cannot certify writable exclusivity");
                }
                if is_shared_storage_op(op) {
                    return Err("shared storage cannot carry an exclusive writable claim");
                }
            }
            (
                OwnershipFact::ReadOnlyLoan { .. },
                OwnershipSite::RecordUpdate { .. } | OwnershipSite::AggregateSlot { .. },
            ) => {
                return Err("read-only loan cannot authorize record update or scratch-slot writes");
            }
            (
                OwnershipFact::ReadOnlyLoan { .. },
                OwnershipSite::Storage {
                    op:
                        StorageOp::Store { .. }
                        | StorageOp::ArrayStore { .. }
                        | StorageOp::StackBufferStore { .. }
                        | StorageOp::Transfer
                        | StorageOp::Atomic { .. },
                    ..
                },
            ) => {
                return Err("read-only loan cannot bind a mutating or atomic storage operation");
            }
            (
                OwnershipFact::ReadOnlyLoan { .. },
                OwnershipSite::Storage {
                    op: StorageOp::Borrow { .. },
                    read_only: false,
                },
            ) => {
                return Err("mutable borrow cannot carry a read-only loan claim");
            }
            (
                OwnershipFact::NonDuplicableMove,
                OwnershipSite::RecordUpdate { .. } | OwnershipSite::AggregateSlot { .. },
            ) => {
                return Err(
                    "non-duplicable move fact does not by itself authorize writable exclusivity",
                );
            }
            _ => {}
        }
        match &self.site {
            OwnershipSite::MoveLocal { binding } | OwnershipSite::AggregateSlot { binding }
                if binding.is_empty() =>
            {
                return Err("ownership site requires a non-empty binding name");
            }
            OwnershipSite::RecordUpdate { binding, fields }
                if binding.is_empty() || fields.is_empty() =>
            {
                return Err("record update ownership site requires a binding and updated fields");
            }
            OwnershipSite::CallArg { module, callee, .. }
                if module.is_empty() || callee.is_empty() =>
            {
                return Err("call-argument ownership site requires a qualified callee");
            }
            _ => {}
        }
        Ok(())
    }
}

fn is_shared_storage_op(op: &StorageOp) -> bool {
    matches!(
        op,
        StorageOp::Alloc {
            owner: StorageOwner::Shared,
            ..
        } | StorageOp::Load {
            owner: StorageOwner::Shared,
            ..
        } | StorageOp::Store {
            owner: StorageOwner::Shared,
            ..
        } | StorageOp::ArrayMake {
            owner: StorageOwner::Shared,
        } | StorageOp::ArrayFromList {
            owner: StorageOwner::Shared,
        } | StorageOp::ArrayLoad {
            owner: StorageOwner::Shared,
        } | StorageOp::ArrayStore {
            owner: StorageOwner::Shared,
        } | StorageOp::ArrayToList {
            owner: StorageOwner::Shared,
        } | StorageOp::SlotLoad {
            owner: StorageOwner::Shared,
        } | StorageOp::SlotStore {
            owner: StorageOwner::Shared,
        } | StorageOp::SlotToList {
            owner: StorageOwner::Shared,
        } | StorageOp::StackBufferMake {
            owner: StorageOwner::Shared,
            ..
        } | StorageOp::StackBufferLoad {
            owner: StorageOwner::Shared,
        } | StorageOp::StackBufferStore {
            owner: StorageOwner::Shared,
        } | StorageOp::StackBufferCopyOut {
            owner: StorageOwner::Shared,
        } | StorageOp::StackBufferAddr {
            owner: StorageOwner::Shared,
        } | StorageOp::Atomic {
            owner: StorageOwner::Shared,
            ..
        }
    )
}

/// How a separately compiled callee treats one argument with respect to
/// aliasing, retention, slices, captures, and unknown callbacks.
#[derive(
    Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize,
)]
pub enum ParamRetention {
    /// Consumed or returned directly without retaining an alias, slice, closure
    /// capture, foreign retention, or passing to an unknown callback.
    ConsumedNoRetain,
    /// Only read for bounded field projections during the call; never escapes or mutates.
    ReadLoanOnly,
    /// Proven-exclusive writable storage or aggregate updated without aliasing.
    ExclusiveWrite,
    /// Conservative default: may be duplicated, sliced, captured, stored, or passed to unknown code.
    #[default]
    RetainedOrShared,
}

/// Checked ownership and retention behavior for one function parameter.
#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ParamOwnership {
    /// Checked `!Dup` handle (`linear` / `affine` / `Owned` / `Once`).
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub non_duplicable: bool,
    pub retention: ParamRetention,
    /// Specific subobjects proven exclusive even when siblings or the parent are shared.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub exclusive_subobjects: Vec<SubobjectPath>,
    /// Plain fields read under bounded read-only loans during the call.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub read_loan_fields: Vec<String>,
}

/// Provenance of a separately compiled callee's return value.
#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ResultOwnership {
    /// Freshly allocated, non-escaping aggregate or exclusive storage handle.
    FreshExclusive,
    /// Returns parameter `index` (or an exclusive update of it) without creating aliases.
    PassthroughParam(usize),
    #[default]
    SharedOrUnknown,
}

/// Cross-module ownership, exclusivity, and retention summary of a top-level
/// value, published in `.iface` (`Summary.ownership`) and portable IR
/// (`Exported.ownership`).
#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OwnershipSummary {
    pub version: u8,
    pub params: Vec<ParamOwnership>,
    pub result: ResultOwnership,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub required_capabilities: Vec<OwnershipCapability>,
}

impl OwnershipSummary {
    /// Validates intrinsic summary invariants independently of the module body.
    pub fn validate_shape(&self) -> Result<(), &'static str> {
        if self.version != OWNERSHIP_EVIDENCE_VERSION {
            return Err("unsupported ownership summary version");
        }
        if let ResultOwnership::PassthroughParam(idx) = self.result
            && idx >= self.params.len()
        {
            return Err("ownership summary passthrough parameter index is out of range");
        }
        for param in &self.params {
            if param.retention == ParamRetention::ReadLoanOnly
                && !param.exclusive_subobjects.is_empty()
            {
                return Err(
                    "read-only loan parameter summary cannot claim exclusive writable subobjects",
                );
            }
        }
        Ok(())
    }

    /// True when the summary carries at least one ownership-relevant fact beyond
    /// an ordinary scalar/shared signature (non-duplicable handle, read-only loan,
    /// exclusive write, passthrough/fresh result, or required capability).
    #[must_use]
    pub fn is_informative(&self) -> bool {
        self.result != ResultOwnership::SharedOrUnknown
            || !self.required_capabilities.is_empty()
            || self.params.iter().any(|p| {
                p.non_duplicable
                    || matches!(
                        p.retention,
                        ParamRetention::ReadLoanOnly | ParamRetention::ExclusiveWrite
                    )
                    || !p.exclusive_subobjects.is_empty()
                    || !p.read_loan_fields.is_empty()
            })
    }
}
