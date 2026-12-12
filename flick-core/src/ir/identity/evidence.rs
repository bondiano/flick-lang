//! Canonical D04 CBOR encoding and decoding for selected dictionary evidence (`flick:evidence:v1`)
//! and concrete instance implementation fingerprints (`flick:instance:v1`).
//!
//! Dictionary evidence explicitly distinguishes three identity levels:
//! 1. **Dynamic dictionary parameter** ([`DynamicDictRef`]): runtime-supplied `Given`, `Field`, or
//!    `Opened` dictionary parameters canonicalized by lexical De Bruijn position (`0` = innermost),
//!    independent of binder spelling and allocation order.
//! 2. **Declaration / lookup evidence** ([`CanonicalEvidence`] -> [`EvidenceHash`]): the selected
//!    instance or named dictionary, positional type arguments and substitutions, explicit
//!    type-relation witnesses (`TypeEq`, functional dependencies, compiler relations), and nested
//!    evidence trees, excluding method implementation bodies.
//! 3. **Concrete implementation fingerprint** ([`CanonicalInstance`] -> [`InstanceHash`]): the
//!    instance or explicit dictionary's logical identity, applied nested evidence references,
//!    superclass evidence, and canonical method [`BodyHash`](super::BodyHash)es, so two
//!    dictionaries with identical constraint and type arguments but distinct implementations
//!    receive distinct static identities.
//!
//! Error recovery dictionaries (`Dict::Error`) are never shareable and always return
//! `Err(NonCanonical::ErrorDict)`.
//!
//! # Examples
//!
//! ```
//! # fn main() -> Result<(), Box<dyn std::error::Error>> {
//! use std::collections::BTreeMap;
//! use flick_core::ir::identity::{
//!     CanonicalEvidence, DecodeLimits, EvidenceMode, EvidenceScope, ModuleId, ModuleIdentity,
//!     NonCanonical, canonical_dict_evidence,
//! };
//! use flick_ir::Dict;
//!
//! let provenance = BTreeMap::from([(
//!     "Prelude".to_owned(),
//!     ModuleIdentity::Source(ModuleId::try_new("std", "Prelude").ok_or("invalid module")?),
//! )]);
//!
//! let scope_a = EvidenceScope::new().with_givens(["$d0", "$d1"]);
//! let scope_b = EvidenceScope::new().with_givens(["outer_eq", "inner_ord"]);
//! let dyn_a = canonical_dict_evidence(&Dict::Given("$d1".into()), &scope_a, &provenance)?;
//! let dyn_b = canonical_dict_evidence(&Dict::Given("inner_ord".into()), &scope_b, &provenance)?;
//! assert_eq!(dyn_a.bytes(), dyn_b.bytes());
//! assert_eq!(dyn_a.hash(), dyn_b.hash());
//! assert_eq!(dyn_a.mode(), EvidenceMode::Dynamic);
//!
//! let static_eq = canonical_dict_evidence(
//!     &Dict::Instance {
//!         module: "Prelude".into(),
//!         name: "Eq Int".into(),
//!         args: vec![],
//!     },
//!     &scope_a,
//!     &provenance,
//! )?;
//! assert_eq!(static_eq.mode(), EvidenceMode::Static);
//! assert_ne!(dyn_a.hash(), static_eq.hash());
//! assert_eq!(
//!     CanonicalEvidence::decode(static_eq.bytes(), DecodeLimits::DEFAULT)?,
//!     static_eq
//! );
//! assert_eq!(
//!     canonical_dict_evidence(&Dict::Error, &scope_a, &provenance),
//!     Err(NonCanonical::ErrorDict)
//! );
//! # Ok(())
//! # }
//! ```

mod body_dict;
mod decode;
mod encode;
mod instance_decode;
mod instance_encode;
mod instance_model;
mod model;

use std::collections::BTreeMap;

use super::address::{EvidenceHash, InstanceHash};
use super::logical::{ModuleId, ModuleIdentity};
use super::types::NonCanonical;

pub(in crate::ir::identity) use body_dict::{
    def_id_from_provenance, encode_dict_for_body, origins_from_provenance,
};
pub use body_dict::{provenance_from_origins, substitutions_for_binders};
pub use encode::{canonical_dict_evidence, canonical_evidence};
pub use instance_encode::{
    canonical_explicit_dictionary, canonical_instance_fingerprint, canonical_instance_item,
};
pub use instance_model::{
    CanonicalInstance, DefaultMethodEvidence, EvidenceRef, ExplicitDictionaryInput,
    InstanceFingerprintInput, InstanceIdentity, InstanceIdentityInput, InstanceItemInput,
};
pub use model::{
    CanonicalEvidence, CanonicalEvidenceNode, CanonicalWitness, DynamicDictRef, EvidenceInput,
    EvidenceMode, InstanceId, TypeRelationWitness,
};

/// Lexical binder scopes for canonicalizing dictionary parameters, local binders, and type variables.
///
/// Every stack places the innermost binder at the end so its De Bruijn index is `0`.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct EvidenceScope {
    /// Enclosing class-dictionary parameters (`Dict::Given`), innermost last.
    pub givens: Vec<String>,
    /// Enclosing local value binders (`Dict::Field` and `Dict::Opened`), innermost last.
    pub locals: Vec<String>,
    /// Enclosing type variable binders for type arguments, substitutions, and witnesses.
    pub type_vars: Vec<String>,
}

impl EvidenceScope {
    /// Creates an empty lexical scope.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Sets the enclosing class-dictionary parameter stack (outermost to innermost).
    #[must_use]
    pub fn with_givens(mut self, givens: impl IntoIterator<Item = impl Into<String>>) -> Self {
        self.givens = givens.into_iter().map(Into::into).collect();
        self
    }

    /// Sets the enclosing local binder stack (outermost to innermost).
    #[must_use]
    pub fn with_locals(mut self, locals: impl IntoIterator<Item = impl Into<String>>) -> Self {
        self.locals = locals.into_iter().map(Into::into).collect();
        self
    }

    /// Sets the enclosing type variable stack (outermost to innermost).
    #[must_use]
    pub fn with_type_vars(
        mut self,
        type_vars: impl IntoIterator<Item = impl Into<String>>,
    ) -> Self {
        self.type_vars = type_vars.into_iter().map(Into::into).collect();
        self
    }
}

/// Explicit consumer-facing separation between a dynamic runtime dictionary parameter (Level 1)
/// and statically resolved concrete dictionary evidence (Levels 2 and 3).
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum DictionaryEvidence {
    /// Level 1: dynamic runtime dictionary parameter; specialization must keep runtime passing.
    Runtime(DynamicDictRef),
    /// Levels 2 & 3: statically resolved dictionary carrying both lookup and implementation hashes.
    Static {
        declaration: EvidenceHash,
        implementation: InstanceHash,
    },
}

impl DictionaryEvidence {
    /// Returns `true` if this dictionary is passed dynamically at runtime.
    #[must_use]
    pub const fn is_runtime(&self) -> bool {
        matches!(self, Self::Runtime(_))
    }

    /// Returns `true` if this dictionary is statically resolved to a concrete implementation.
    #[must_use]
    pub const fn is_static(&self) -> bool {
        matches!(self, Self::Static { .. })
    }

    /// Returns the Level 2 declaration/lookup [`EvidenceHash`] for statically resolved evidence.
    #[must_use]
    pub const fn declaration(&self) -> Option<EvidenceHash> {
        match self {
            Self::Static { declaration, .. } => Some(*declaration),
            Self::Runtime(_) => None,
        }
    }

    /// Returns the Level 3 concrete implementation [`InstanceHash`] for statically resolved evidence.
    #[must_use]
    pub const fn implementation(&self) -> Option<InstanceHash> {
        match self {
            Self::Static { implementation, .. } => Some(*implementation),
            Self::Runtime(_) => None,
        }
    }

    /// Returns the Level 1 [`DynamicDictRef`] for a runtime dictionary parameter.
    #[must_use]
    pub fn dynamic_ref(&self) -> Option<&DynamicDictRef> {
        match self {
            Self::Runtime(reference) => Some(reference),
            Self::Static { .. } => None,
        }
    }
}

fn validate_module_id_from_provenance(
    module: &str,
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> Result<(String, String, Option<ModuleId>), NonCanonical> {
    match provenance
        .get(module)
        .ok_or_else(|| NonCanonical::MissingProvenance(module.to_owned()))?
    {
        ModuleIdentity::Source(id) if id.is_resolved() && id.name == module => {
            Ok((id.package.clone(), id.name.clone(), None))
        }
        ModuleIdentity::Application { template, site }
            if template.is_resolved() && site.is_resolved() =>
        {
            Ok((
                template.package.clone(),
                template.name.clone(),
                Some(site.clone()),
            ))
        }
        _ => Err(NonCanonical::InvalidIdentity(format!(
            "unresolved provenance entry for module `{module}`"
        ))),
    }
}
