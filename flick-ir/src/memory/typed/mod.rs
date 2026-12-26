//! Versioned typed Memory IR envelope shared between the VM Engine and
//! layout-aware backend components (`#2526`).
//!
//! Unlike host-specific side tables, [`TypedMemoryProgram`] carries the same
//! schema, signatures, ownership evidence, and suspension metadata regardless
//! of whether the compiler itself runs on a native or `wasm32` host.

#[cfg(test)]
mod tests;
mod validate;

pub use validate::{
    TypedMemoryError, validate_typed_memory_program, validate_typed_memory_program_with_externals,
};

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use super::{
    CellLayout, CodeId, DebugFunctionKind, Local, MemorySpan, Name, Program, ValueRep,
    op_metadata_serde,
};
use crate::{OwnershipEvidence, TypeRef};

/// Projection schema name declared in `Descriptor.projections` (`flick:backend@0.1.0`).
pub const TYPED_MEMORY_IR_SCHEMA: &str = "flick.memory-ir";

/// Projection schema version negotiated through `Descriptor.projections`.
pub const TYPED_MEMORY_IR_VERSION: &str = "0.1.0";

/// Monotonically versioned contract for representation/layout metadata carried
/// in [`TypedMemoryProgram`].
pub const TYPED_MEMORY_LAYOUT_VERSION: u32 = 1;

/// Target capability profile used when lowering and validating a
/// [`TypedMemoryProgram`], decoupled from the compiler host architecture.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct TargetMemoryProfile {
    /// Target pointer width in bits (`32` for wasm32/ILP32, `64` for LP64).
    pub pointer_bits: u8,
    /// When `true`, missing ownership evidence on a lowering that requires it
    /// fails validation; when `false`, consumers fall back to conservative RC.
    #[serde(default)]
    pub require_ownership_evidence: bool,
    /// When `true`, suspension metadata must be present for call/perform sites;
    /// when `false`, consumers treat unclassified sites conservatively.
    #[serde(default)]
    pub require_suspension_facts: bool,
}

impl TargetMemoryProfile {
    /// Standard 64-bit native target profile with optional evidence.
    pub const fn target_64() -> Self {
        Self {
            pointer_bits: 64,
            require_ownership_evidence: false,
            require_suspension_facts: false,
        }
    }

    /// Standard 32-bit target profile (e.g. `wasm32`) with optional evidence.
    pub const fn target_32() -> Self {
        Self {
            pointer_bits: 32,
            require_ownership_evidence: false,
            require_suspension_facts: false,
        }
    }
}

impl Default for TargetMemoryProfile {
    fn default() -> Self {
        Self::target_64()
    }
}

/// Checked signature metadata for one parameter of a lowered memory-IR function.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TypedParam {
    pub local: Local,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub name: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ty: Option<TypeRef>,
    #[serde(default, skip_serializing_if = "ValueRep::is_cell")]
    pub rep: ValueRep,
}

/// Checked function signature attached to a [`CodeId`] in [`TypedMemoryProgram`].
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TypedFunctionSig {
    pub params: Vec<TypedParam>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub result: Option<TypeRef>,
    #[serde(default, skip_serializing_if = "ValueRep::is_cell")]
    pub result_rep: ValueRep,
}

/// Stable semantic identity of a lowered [`CodeId`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CodeIdentity {
    pub owner: Name,
    pub kind: DebugFunctionKind,
    /// Deterministic per-owner counter separating curried stages and helpers.
    pub ordinal: u32,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub span: Option<MemorySpan>,
}

/// Checked type and storage facts for one local (parameter or `Let` binding).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct LocalFact {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub name: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ty: Option<TypeRef>,
    #[serde(default, skip_serializing_if = "ValueRep::is_cell")]
    pub rep: ValueRep,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub layout: Option<CellLayout>,
}

/// Checked top-level type of a lowered global (encoded as a vector entry to keep
/// JSON and CBOR serialization uniform).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct GlobalType {
    pub name: Name,
    pub ty: TypeRef,
}

/// Conservative suspension classification for one call or `Perform` site (`#2529`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SuspensionClass {
    /// Provably synchronous direct call needing no continuation frame.
    Direct,
    /// Closed covering handler arm whose sole action is a single pure tail `resume`.
    ClosedTailResume {
        handler_site: usize,
        arm_code: CodeId,
    },
    /// Reachable suspension point requiring a continuation frame or runtime dispatch.
    MaySuspend,
    /// Unknown higher-order or external target; consumers must keep the general path.
    Unknown,
}

/// Suspension analysis decision recorded at `(CodeId, pre_order_instruction_index)`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SuspensionFact {
    pub class: SuspensionClass,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub live_locals: Vec<Local>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unwind_targets: Vec<usize>,
}

mod local_facts_serde {
    use std::collections::BTreeMap;

    use serde::de::Error as _;
    use serde::{Deserialize, Deserializer, Serialize, Serializer};

    use super::{CodeId, Local, LocalFact};

    pub(super) fn serialize<S>(
        facts: &BTreeMap<(CodeId, Local), LocalFact>,
        serializer: S,
    ) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        let entries: Vec<_> = facts.iter().collect();
        entries.serialize(serializer)
    }

    pub(super) fn deserialize<'de, D>(
        deserializer: D,
    ) -> Result<BTreeMap<(CodeId, Local), LocalFact>, D::Error>
    where
        D: Deserializer<'de>,
    {
        let entries = Vec::<((CodeId, Local), LocalFact)>::deserialize(deserializer)?;
        let mut facts = BTreeMap::new();
        for (key, value) in entries {
            if facts.insert(key, value).is_some() {
                return Err(D::Error::custom("duplicate local fact key"));
            }
        }
        Ok(facts)
    }
}

/// Versioned, host-architecture-independent typed Memory IR payload shared by
/// the VM Engine and layout-aware backend components (`flick.memory-ir@0.1.0`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TypedMemoryProgram {
    pub schema_version: String,
    pub layout_version: u32,
    pub target_profile: TargetMemoryProfile,
    pub program: Program,
    /// Checked top-level types of lowered globals, in deterministic order.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub global_types: Vec<GlobalType>,
    /// Checked parameter and return signatures for lowered [`CodeId`]s.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub signatures: BTreeMap<CodeId, TypedFunctionSig>,
    /// Stable identities for lowered [`CodeId`]s.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub code_identities: BTreeMap<CodeId, CodeIdentity>,
    /// Checked local type and storage facts keyed by `(CodeId, Local)`.
    #[serde(
        default,
        skip_serializing_if = "BTreeMap::is_empty",
        with = "local_facts_serde"
    )]
    pub local_facts: BTreeMap<(CodeId, Local), LocalFact>,
    /// Host-independent ownership/exclusivity claims keyed by
    /// `(CodeId, pre_order_instruction_index)`.
    #[serde(
        default,
        skip_serializing_if = "BTreeMap::is_empty",
        with = "op_metadata_serde"
    )]
    pub ownership_evidence: BTreeMap<(CodeId, usize), OwnershipEvidence>,
    /// Suspension analysis decisions keyed by `(CodeId, pre_order_instruction_index)`.
    #[serde(
        default,
        skip_serializing_if = "BTreeMap::is_empty",
        with = "op_metadata_serde"
    )]
    pub suspension_sites: BTreeMap<(CodeId, usize), SuspensionFact>,
}

impl TypedMemoryProgram {
    /// Constructs a new envelope for `program` at the current schema and layout versions.
    pub fn new(program: Program, target_profile: TargetMemoryProfile) -> Self {
        Self {
            schema_version: TYPED_MEMORY_IR_VERSION.into(),
            layout_version: TYPED_MEMORY_LAYOUT_VERSION,
            target_profile,
            program,
            global_types: Vec::new(),
            signatures: BTreeMap::new(),
            code_identities: BTreeMap::new(),
            local_facts: BTreeMap::new(),
            ownership_evidence: BTreeMap::new(),
            suspension_sites: BTreeMap::new(),
        }
    }

    /// Looks up the checked top-level type of global `name`, if present.
    pub fn global_type(&self, name: &Name) -> Option<&TypeRef> {
        self.global_types
            .iter()
            .find(|entry| &entry.name == name)
            .map(|entry| &entry.ty)
    }

    /// Encodes this typed memory program to CBOR.
    #[cfg(feature = "cbor")]
    pub fn to_cbor(&self) -> Result<Vec<u8>, TypedMemoryError> {
        let mut bytes = Vec::new();
        ciborium::into_writer(self, &mut bytes)
            .map_err(|err| TypedMemoryError::Codec(err.to_string()))?;
        Ok(bytes)
    }

    /// Decodes a [`TypedMemoryProgram`] from CBOR, rejecting trailing bytes.
    /// Callers must still validate with [`validate_typed_memory_program`] before
    /// relying on its metadata for code generation.
    #[cfg(feature = "cbor")]
    pub fn from_cbor(bytes: &[u8]) -> Result<Self, TypedMemoryError> {
        let mut slice = bytes;
        let program: Self = ciborium::from_reader(&mut slice)
            .map_err(|err| TypedMemoryError::Codec(err.to_string()))?;
        if !slice.is_empty() {
            return Err(TypedMemoryError::Codec(format!(
                "trailing {} bytes after typed memory IR payload",
                slice.len()
            )));
        }
        Ok(program)
    }
}
