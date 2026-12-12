//! Data types for Level 3 concrete instance implementation fingerprints (`flick:instance:v1`).

use std::collections::BTreeMap;

use flick_ir::{Expr, InstanceInfo};

use crate::types::Type;

use super::instance_decode;
use super::model::{DynamicDictRef, InstanceId};
use crate::ir::identity::address::{BodyHash, EvidenceHash, InstanceHash};
use crate::ir::identity::cbor::{CborValue, DecodeLimits, FrameError};
use crate::ir::identity::logical::DefId;

/// A nested evidence dependency inside a [`CanonicalInstance`], explicitly separating dynamic
/// parameters, declaration/lookup hashes, concrete implementation hashes, and computed slot bodies.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum EvidenceRef {
    /// Level 1: dynamic runtime dictionary parameter (`Given` / `Field` / `Opened`).
    Dynamic(DynamicDictRef),
    /// Level 2: declaration/lookup evidence address (`EvidenceHash`).
    Declaration(EvidenceHash),
    /// Level 3: concrete implementation fingerprint (`InstanceHash`).
    Implementation(InstanceHash),
    /// Direct executable expression body (`BodyHash`) for a computed superclass dictionary slot.
    Body(BodyHash),
}

/// Logical identity of a concrete dictionary implementation (`flick:instance:v1`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum InstanceIdentity {
    /// Tag `0`: declared or derived class `instance`.
    Declared {
        instance: InstanceId,
        class: DefId,
        type_args: Vec<CborValue>,
    },
    /// Tag `1`: explicit dictionary value (`Class.dictionary { ... }`).
    ExplicitDictionary {
        def_id: Option<DefId>,
        class: Option<DefId>,
        type_args: Vec<CborValue>,
    },
}

/// Pre-canonicalization logical identity input for [`InstanceFingerprintInput`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum InstanceIdentityInput {
    /// Declared or derived class `instance`.
    Declared {
        module: String,
        name: String,
        class: DefId,
        type_args: Vec<Type>,
    },
    /// Explicit dictionary value (`Class.dictionary { ... }`).
    ExplicitDictionary {
        def_id: Option<DefId>,
        class: Option<DefId>,
        type_args: Vec<Type>,
    },
}

/// Canonical record of one instance method delegated to its class's default implementation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DefaultMethodEvidence {
    /// Class method name.
    pub method: String,
    /// Number of extra dictionaries the method's own signature takes.
    pub own_dicts: u64,
    /// Additional default-signature evidence arguments in semantic order.
    pub evidence: Vec<EvidenceRef>,
}

/// Complete input for Level 3 concrete implementation fingerprinting (`flick:instance:v1`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InstanceFingerprintInput {
    pub identity: InstanceIdentityInput,
    /// Enclosing type variable names for canonicalizing `identity.type_args`.
    pub type_vars: Vec<String>,
    /// Number of enclosing dictionary context parameters (independent of binder spelling).
    pub context_arity: u64,
    /// Positional nested evidence arguments applied to instantiate this implementation.
    pub applied_args: Vec<EvidenceRef>,
    /// Superclass slot evidence (normalized to strict UTF-16 slot order).
    pub supers: Vec<(String, EvidenceRef)>,
    /// Method body hashes (normalized to strict UTF-16 method-name order).
    pub methods: Vec<(String, BodyHash)>,
    /// Class default method delegations (normalized to strict UTF-16 method-name order).
    pub defaults: Vec<DefaultMethodEvidence>,
    /// Positional field evidence for derived instances.
    pub derived_fields: Vec<EvidenceRef>,
    /// Enumerated type [`DefId`] for compiler-generated `Enum` instances.
    pub enumerates: Option<DefId>,
}

/// Inputs for fingerprinting a lowered [`ItemKind::Instance`](flick_ir::ItemKind::Instance).
pub struct InstanceItemInput<'a> {
    pub info: &'a InstanceInfo,
    pub methods: &'a [(String, Expr)],
    /// Enclosing instance type parameter names in declaration order (e.g. from `Instance.vars`).
    pub type_params: &'a [String],
    /// Canonical head type arguments, when supplied from the checked instance declaration.
    pub head_type_args: &'a [Type],
    /// Nested evidence arguments applied to instantiate this instance (empty for unapplied template).
    pub applied_args: Vec<EvidenceRef>,
    /// Optional resolved concrete superclass evidence overrides keyed by superclass slot name.
    pub resolved_supers: &'a BTreeMap<String, EvidenceRef>,
}

/// Inputs for fingerprinting an explicit dictionary value (`ExprKind::Dictionary`).
pub struct ExplicitDictionaryInput<'a> {
    pub def_id: Option<DefId>,
    pub class: Option<DefId>,
    pub type_args: &'a [Type],
    pub type_params: &'a [String],
    pub dicts: &'a [String],
    pub body: &'a Expr,
    /// Optional resolved concrete superclass evidence overrides keyed by superclass slot name (without `$`).
    pub resolved_supers: &'a BTreeMap<String, EvidenceRef>,
}

/// Level 3 identity: framed canonical D04 CBOR and [`InstanceHash`] for a concrete implementation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalInstance {
    pub(super) bytes: Vec<u8>,
    pub(super) hash: InstanceHash,
    pub(super) identity: InstanceIdentity,
    pub(super) context_arity: u64,
    pub(super) applied_args: Vec<EvidenceRef>,
    pub(super) supers: Vec<(String, EvidenceRef)>,
    pub(super) methods: Vec<(String, BodyHash)>,
    pub(super) defaults: Vec<DefaultMethodEvidence>,
    pub(super) derived_fields: Vec<EvidenceRef>,
    pub(super) enumerates: Option<DefId>,
}

impl CanonicalInstance {
    /// Decodes and validates framed `"flick:instance:v1"` bytes under strict D04 CBOR rules.
    ///
    /// # Errors
    ///
    /// Returns [`FrameError`] if the frame, canonical CBOR rules, 36-byte address envelopes,
    /// UTF-16 sorting, or semantic invariants fail.
    pub fn decode(bytes: &[u8], limits: DecodeLimits) -> Result<Self, FrameError> {
        instance_decode::decode_instance(bytes, limits)
    }

    /// Framed deterministic CBOR (`["flick:instance:v1", 1, payload]`).
    #[must_use]
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// Typed [`InstanceHash`] address derived from these canonical bytes.
    #[must_use]
    pub const fn hash(&self) -> InstanceHash {
        self.hash
    }

    /// Logical identity of this instance or explicit dictionary.
    #[must_use]
    pub fn identity(&self) -> &InstanceIdentity {
        &self.identity
    }

    /// Number of enclosing context dictionary parameters.
    #[must_use]
    pub const fn context_arity(&self) -> u64 {
        self.context_arity
    }

    /// Positional nested evidence arguments applied to this implementation.
    #[must_use]
    pub fn applied_args(&self) -> &[EvidenceRef] {
        &self.applied_args
    }

    /// Superclass evidence entries in canonical UTF-16 slot order.
    #[must_use]
    pub fn supers(&self) -> &[(String, EvidenceRef)] {
        &self.supers
    }

    /// Looks up one superclass slot's canonical evidence reference.
    #[must_use]
    pub fn super_evidence(&self, slot: &str) -> Option<&EvidenceRef> {
        self.supers
            .iter()
            .find(|(name, _)| name == slot)
            .map(|(_, evidence)| evidence)
    }

    /// Method [`BodyHash`] entries in canonical UTF-16 method-name order.
    #[must_use]
    pub fn methods(&self) -> &[(String, BodyHash)] {
        &self.methods
    }

    /// Looks up the canonical [`BodyHash`] of a selected method by name.
    #[must_use]
    pub fn method(&self, name: &str) -> Option<BodyHash> {
        self.methods
            .iter()
            .find(|(method, _)| method == name)
            .map(|(_, hash)| *hash)
    }

    /// Class default method entries in canonical UTF-16 method-name order.
    #[must_use]
    pub fn defaults(&self) -> &[DefaultMethodEvidence] {
        &self.defaults
    }

    /// Positional field evidence for derived instances.
    #[must_use]
    pub fn derived_fields(&self) -> &[EvidenceRef] {
        &self.derived_fields
    }

    /// Enumerated type [`DefId`] when this is a compiler-generated `Enum` instance.
    #[must_use]
    pub fn enumerates(&self) -> Option<&DefId> {
        self.enumerates.as_ref()
    }

    /// Returns `true` when any applied argument, superclass, default, or derived field is dynamic.
    #[must_use]
    pub fn has_dynamic_dependencies(&self) -> bool {
        let is_dyn = |r: &EvidenceRef| matches!(r, EvidenceRef::Dynamic(_));
        self.applied_args.iter().any(is_dyn)
            || self.supers.iter().any(|(_, r)| is_dyn(r))
            || self.defaults.iter().any(|d| d.evidence.iter().any(is_dyn))
            || self.derived_fields.iter().any(is_dyn)
    }
}
