//! Canonical D04 CBOR encoding for closed checker types, schemes, rows, qualifiers, and definitions.
//!
//! Every accepted checker type or interface contract produces a single deterministic
//! [`CborValue`] framed under `"flick:type:v1"` ([`TypeHash`]) or `"flick:interface:v1"`
//! ([`InterfaceHash`]):
//! - quantified type, row, region, existential, static-module, and kind variables use
//!   lexical De Bruijn indices (`0` = innermost);
//! - record fields are ordered strictly by ECMAScript UTF-16 code units (`cmp_utf16`),
//!   matching Flick's runtime `Record.labels` ordering;
//! - unordered effect/service/error/capture/provided rows, `Without.gone` sets, and
//!   commutative `Union` members are canonically sorted after De Bruijn indexing;
//! - presentation-only and checker-local fields (`Effects.written`, `Row.written`,
//!   `Captured.elided`, `Type::Exists.scope`, `Body.at`, `Body.branches`, `Export.at`,
//!   `Export.via`, `Instance.name`) are excluded;
//! - unresolved metavariables, rigid skolems, and error recovery markers are rejected
//!   explicitly with [`NonCanonical`] and never hashed.
//!
//! # Examples
//!
//! ```
//! # fn main() -> Result<(), Box<dyn std::error::Error>> {
//! use flick_core::ir::identity::{NonCanonical, canonical_type};
//! use flick_core::types::{Binder, Kind, Ownership, Type};
//!
//! let scheme_a = Type::Forall {
//!     vars: vec![Binder::with_ownership("a".into(), Kind::Type, Ownership::Unrestricted)],
//!     constraints: vec![],
//!     body: Box::new(Type::pure_fun(Type::Var("a".into()), Type::Var("a".into()))),
//! };
//! let scheme_b = Type::Forall {
//!     vars: vec![Binder::with_ownership("x".into(), Kind::Type, Ownership::Unrestricted)],
//!     constraints: vec![],
//!     body: Box::new(Type::pure_fun(Type::Var("x".into()), Type::Var("x".into()))),
//! };
//! let a = canonical_type(&scheme_a)?;
//! let b = canonical_type(&scheme_b)?;
//! assert_eq!(a.bytes(), b.bytes());
//! assert_eq!(a.hash(), b.hash());
//! assert_eq!(canonical_type(&Type::Error), Err(NonCanonical::Error));
//! # Ok(())
//! # }
//! ```

mod def;
mod encoder;
mod index;
mod row;

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fmt;

use crate::iface::Export;
use crate::types::{Instance, ModuleSignature, Type, TypeDef};

use super::address::{InterfaceHash, TypeHash};
use super::cbor::{CborValue, encode_frame};
use super::logical::ModuleIdentity;
use encoder::{Encoder, node};

pub(in crate::ir::identity) const INTERFACE_TAG_SCHEME: u8 = 0;
pub(in crate::ir::identity) const INTERFACE_TAG_TYPE_DEF: u8 = 1;
pub(in crate::ir::identity) const INTERFACE_TAG_EXPORT: u8 = 2;
pub(in crate::ir::identity) const INTERFACE_TAG_INSTANCE: u8 = 3;
pub(in crate::ir::identity) const INTERFACE_TAG_MODULE_SIGNATURE: u8 = 4;

/// Why a checker type, kind, dictionary evidence tree, or declaration contract cannot receive
/// a shareable identity.
///
/// Unresolved solver metavariables, rigid checking skolems, error placeholders, unbound
/// dictionary binders, and missing logical provenance belong to a single checking run and are
/// never admitted as a [`TypeHash`], [`InterfaceHash`], [`EvidenceHash`](super::EvidenceHash),
/// or [`InstanceHash`](super::InstanceHash).
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum NonCanonical {
    /// Encountered an unresolved type, kind, row-atom, or subtraction metavariable.
    UnresolvedMeta,
    /// Encountered a checker-local rigid skolem (`Type::Skolem` or `Atom::Skolem`).
    Skolem,
    /// Encountered an error-recovery placeholder (`Type::Error`).
    Error,
    /// Encountered an error-recovery dictionary (`Dict::Error`).
    ErrorDict,
    /// Encountered an unbound dictionary (`Dict::Given`) or local (`Dict::Field` / `Dict::Opened`) binder.
    UnboundBinder(String),
    /// Encountered an unsupported or non-canonical method or dictionary body.
    NonCanonicalBody(String),
    /// Encountered a malformed logical identifier or duplicate canonical entry.
    InvalidIdentity(String),
    /// Encountered a module reference absent from the supplied logical provenance map.
    MissingProvenance(String),
}

impl fmt::Display for NonCanonical {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnresolvedMeta => f.write_str("unresolved metavariable cannot be canonicalized"),
            Self::Skolem => f.write_str("rigid skolem variable cannot be canonicalized"),
            Self::Error => f.write_str("error recovery type cannot be canonicalized"),
            Self::ErrorDict => f.write_str("error recovery dictionary cannot be canonicalized"),
            Self::UnboundBinder(name) => {
                write!(f, "unbound dictionary or local binder `{name}`")
            }
            Self::NonCanonicalBody(name) => {
                write!(f, "non-canonical implementation body for `{name}`")
            }
            Self::InvalidIdentity(reason) => write!(f, "invalid canonical identity: {reason}"),
            Self::MissingProvenance(module) => {
                write!(f, "missing logical provenance for module `{module}`")
            }
        }
    }
}

impl Error for NonCanonical {}

/// Framed canonical D04 CBOR and typed addresses for a closed checker [`Type`] or scheme.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalType {
    bytes: Vec<u8>,
    hash: TypeHash,
    interface_bytes: Vec<u8>,
    interface_hash: InterfaceHash,
}

impl CanonicalType {
    fn from_cbor(payload: &CborValue) -> Self {
        let bytes = encode_frame(TypeHash::DOMAIN, TypeHash::SCHEMA, payload)
            .expect("TypeHash uses a valid non-empty domain and schema >= 1");
        let hash = TypeHash::from_payload(&bytes);
        let interface_payload = node(INTERFACE_TAG_SCHEME, [payload.clone()]);
        let interface_bytes = encode_frame(
            InterfaceHash::DOMAIN,
            InterfaceHash::SCHEMA,
            &interface_payload,
        )
        .expect("InterfaceHash uses a valid non-empty domain and schema >= 1");
        let interface_hash = InterfaceHash::from_payload(&interface_bytes);
        Self {
            bytes,
            hash,
            interface_bytes,
            interface_hash,
        }
    }

    /// Framed deterministic CBOR (`["flick:type:v1", 1, payload]`).
    #[must_use]
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// Typed [`TypeHash`] address derived from these canonical bytes.
    #[must_use]
    pub const fn hash(&self) -> TypeHash {
        self.hash
    }

    /// Framed deterministic CBOR (`["flick:interface:v1", 1, [0, payload]]`) for this
    /// scheme as an exposed checker contract.
    #[must_use]
    pub fn interface_bytes(&self) -> &[u8] {
        &self.interface_bytes
    }

    /// Typed [`InterfaceHash`] address for this scheme as an exposed checker contract.
    #[must_use]
    pub const fn interface_hash(&self) -> InterfaceHash {
        self.interface_hash
    }

    /// Projects this canonical scheme into a standalone [`CanonicalInterface`].
    #[must_use]
    pub fn to_interface(&self) -> CanonicalInterface {
        CanonicalInterface {
            bytes: self.interface_bytes.clone(),
            hash: self.interface_hash,
        }
    }
}

/// Framed canonical D04 CBOR and [`InterfaceHash`] for a checked declaration contract.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalInterface {
    bytes: Vec<u8>,
    hash: InterfaceHash,
}

impl CanonicalInterface {
    fn from_cbor(tag: u8, payload: CborValue) -> Self {
        let wrapped = node(tag, [payload]);
        let bytes = encode_frame(InterfaceHash::DOMAIN, InterfaceHash::SCHEMA, &wrapped)
            .expect("InterfaceHash uses a valid non-empty domain and schema >= 1");
        let hash = InterfaceHash::from_payload(&bytes);
        Self { bytes, hash }
    }

    /// Framed deterministic CBOR (`["flick:interface:v1", 1, [tag, payload]]`).
    #[must_use]
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// Typed [`InterfaceHash`] address derived from these canonical bytes.
    #[must_use]
    pub const fn hash(&self) -> InterfaceHash {
        self.hash
    }
}

/// Encodes a checker [`Type`] inside an enclosing lexical `type_vars` binder scope.
pub(super) fn encode_type_in_scope(
    ty: &Type,
    type_vars: &[String],
    provenance: Option<&BTreeMap<String, ModuleIdentity>>,
) -> Result<CborValue, NonCanonical> {
    let mut encoder = Encoder::new(provenance);
    if type_vars.is_empty() {
        encoder.encode_type(ty)
    } else {
        encoder.with_type_binders(type_vars.iter().cloned(), |enc| enc.encode_type(ty))
    }
}

/// Canonicalizes a closed checker [`Type`] or scheme using module names directly.
///
/// # Errors
///
/// Returns [`NonCanonical`] if `ty` contains an unresolved metavariable, rigid skolem,
/// or error marker anywhere inside its types, kinds, rows, or type-level terms.
pub fn canonical_type(ty: &Type) -> Result<CanonicalType, NonCanonical> {
    let mut encoder = Encoder::new(None);
    let value = encoder.encode_type(ty)?;
    Ok(CanonicalType::from_cbor(&value))
}

/// Canonicalizes a closed checker [`Type`] or scheme, resolving module references through `provenance`.
///
/// # Errors
///
/// Returns [`NonCanonical`] if `ty` contains an unresolved metavariable, rigid skolem,
/// error marker, or a module absent from `provenance`.
pub fn canonical_type_with_provenance(
    ty: &Type,
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> Result<CanonicalType, NonCanonical> {
    let mut encoder = Encoder::new(Some(provenance));
    let value = encoder.encode_type(ty)?;
    Ok(CanonicalType::from_cbor(&value))
}

/// Canonicalizes a closed [`TypeDef`] contract (`Form`, kind, variance, `@stores`, `@native`, `waits`, ownership).
///
/// # Errors
///
/// Returns [`NonCanonical`] if `def` contains any unresolved metavariable, skolem, or error marker.
pub fn canonical_type_def(def: &TypeDef) -> Result<CanonicalInterface, NonCanonical> {
    let mut encoder = Encoder::new(None);
    let value = encoder.encode_type_def(def)?;
    Ok(CanonicalInterface::from_cbor(INTERFACE_TAG_TYPE_DEF, value))
}

/// Canonicalizes a closed [`TypeDef`] contract, resolving module references through `provenance`.
///
/// # Errors
///
/// Returns [`NonCanonical`] if `def` contains a non-canonical node or lacks provenance for a module.
pub fn canonical_type_def_with_provenance(
    def: &TypeDef,
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> Result<CanonicalInterface, NonCanonical> {
    let mut encoder = Encoder::new(Some(provenance));
    let value = encoder.encode_type_def(def)?;
    Ok(CanonicalInterface::from_cbor(INTERFACE_TAG_TYPE_DEF, value))
}

/// Canonicalizes a checked [`Export`] contract, excluding source spans (`at`) and re-export chains (`via`).
///
/// # Errors
///
/// Returns [`NonCanonical`] if `export`'s scheme or definition contains any non-canonical node.
pub fn canonical_export(export: &Export) -> Result<CanonicalInterface, NonCanonical> {
    let mut encoder = Encoder::new(None);
    let value = encoder.encode_export(export)?;
    Ok(CanonicalInterface::from_cbor(INTERFACE_TAG_EXPORT, value))
}

/// Canonicalizes a checked [`Export`] contract, resolving module references through `provenance`.
///
/// # Errors
///
/// Returns [`NonCanonical`] if `export` contains a non-canonical node or lacks provenance for a module.
pub fn canonical_export_with_provenance(
    export: &Export,
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> Result<CanonicalInterface, NonCanonical> {
    canonical_export_reading(export, provenance).map(|(contract, _)| contract)
}

/// [`canonical_export_with_provenance`] and the modules whose provenance it
/// read, so a sidecar keeps every module its contracts name.
///
/// # Errors
///
/// As [`canonical_export_with_provenance`].
pub(in crate::ir::identity) fn canonical_export_reading(
    export: &Export,
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> Result<(CanonicalInterface, BTreeSet<String>), NonCanonical> {
    let mut encoder = Encoder::new(Some(provenance));
    let value = encoder.encode_export(export)?;
    let contract = CanonicalInterface::from_cbor(INTERFACE_TAG_EXPORT, value);
    Ok((contract, encoder.into_read()))
}

/// Canonicalizes a checked class [`Instance`] contract, excluding its diagnostic display `name`.
///
/// # Errors
///
/// Returns [`NonCanonical`] if `instance` contains any non-canonical node.
pub fn canonical_instance(instance: &Instance) -> Result<CanonicalInterface, NonCanonical> {
    let mut encoder = Encoder::new(None);
    let value = encoder.encode_instance(instance)?;
    Ok(CanonicalInterface::from_cbor(INTERFACE_TAG_INSTANCE, value))
}

/// Canonicalizes a checked class [`Instance`] contract, resolving module references through `provenance`.
///
/// # Errors
///
/// Returns [`NonCanonical`] if `instance` contains a non-canonical node or lacks provenance for a module.
pub fn canonical_instance_with_provenance(
    instance: &Instance,
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> Result<CanonicalInterface, NonCanonical> {
    let mut encoder = Encoder::new(Some(provenance));
    let value = encoder.encode_instance(instance)?;
    Ok(CanonicalInterface::from_cbor(INTERFACE_TAG_INSTANCE, value))
}

/// Canonicalizes a checked [`ModuleSignature`] contract.
///
/// # Errors
///
/// Returns [`NonCanonical`] if `signature` contains any non-canonical node.
pub fn canonical_module_signature(
    signature: &ModuleSignature,
) -> Result<CanonicalInterface, NonCanonical> {
    let mut encoder = Encoder::new(None);
    let value = encoder.encode_module_signature(signature)?;
    Ok(CanonicalInterface::from_cbor(
        INTERFACE_TAG_MODULE_SIGNATURE,
        value,
    ))
}

/// Canonicalizes a checked [`ModuleSignature`] contract, resolving module references through `provenance`.
///
/// # Errors
///
/// Returns [`NonCanonical`] if `signature` contains a non-canonical node or lacks provenance for a module.
pub fn canonical_module_signature_with_provenance(
    signature: &ModuleSignature,
    provenance: &BTreeMap<String, ModuleIdentity>,
) -> Result<CanonicalInterface, NonCanonical> {
    let mut encoder = Encoder::new(Some(provenance));
    let value = encoder.encode_module_signature(signature)?;
    Ok(CanonicalInterface::from_cbor(
        INTERFACE_TAG_MODULE_SIGNATURE,
        value,
    ))
}
