//! Versioned semantic sidecar (`"flick:sidecar:v1"`, schema `1`) carrying checked semantic facts
//! alongside an untouched portable [`flick_ir::Program`] (Q2).
//!
//! Executable IR lowering deliberately erases non-layout type parameters, service/error/capture/
//! region rows, ownership qualifiers, and checker-only constraints so portable `Program` files
//! stay lean and backward-compatible. [`SemanticSidecar`] attaches three independently inspectable
//! projections to an untouched `Program` via stable [`DefId`](super::DefId),
//! [`ValueId`](super::ValueId), [`ItemRef`], and [`NodeRef`] coordinates:
//!
//! 1. **Semantic contracts ([`ContractsProjection`]):** exposed & private [`InterfaceHash`](super::InterfaceHash),
//!    canonical [`TypeHash`](super::TypeHash), `TypeDef` contracts, nominal [`TypeId`](super::TypeId)s,
//!    module signatures, support types, and erased effect/error/service/capture/region/ownership facts.
//! 2. **Dictionary evidence ([`EvidenceProjection`]):** selected static, dynamic, and parameterized
//!    [`EvidenceHash`](super::EvidenceHash) trees linked to exact [`NodeRef`] sites plus concrete
//!    Level 3 [`InstanceHash`](super::InstanceHash) fingerprints for instances and explicit dictionaries.
//! 3. **Bodies & Source metadata ([`BodiesProjection`], [`MetadataProjection`]):** canonical
//!    [`BodyHash`](super::BodyHash) and runtime `ValueId` references per lowered value item alongside
//!    separately keyed [`SourceMetadata`](super::SourceMetadata) (`SourceHash`, spans, docs, expansions).
//!
//! Legacy consumers continue materializing `Program` unchanged; semantic consumers load both and
//! cross-check every reference and derived hash via [`validate_sidecar`].
//!
//! # Examples
//!
//! ```
//! # fn main() -> Result<(), Box<dyn std::error::Error>> {
//! use std::collections::BTreeMap;
//! use flick_core::iface::Interface;
//! use flick_core::ir::identity::{
//!     DecodeLimits, ModuleId, ModuleIdentity, SemanticSidecar, SidecarModuleInput,
//!     build_sidecar, validate_sidecar,
//! };
//! use flick_ir::{Exports, Initialization, Module, Program};
//!
//! let ir_module = Module {
//!     name: "App.Empty".into(),
//!     items: Vec::new(),
//!     types: Vec::new(),
//!     preambles: Vec::new(),
//!     labels: BTreeMap::new(),
//!     initialization: Initialization::default(),
//!     records: BTreeMap::new(),
//!     package: None,
//!     exports: Exports::default(),
//!     builtin: false,
//! };
//! let program = Program::new("flick doc", vec![ir_module], Vec::new(), &|_| String::new());
//! let interface = Interface {
//!     module: "App.Empty".into(),
//!     ..Interface::default()
//! };
//! let provenance = BTreeMap::from([(
//!     "App.Empty".into(),
//!     ModuleIdentity::Source(ModuleId::try_new("workspace:doc", "App.Empty").ok_or("bad id")?),
//! )]);
//! let sidecar = build_sidecar(
//!     &program,
//!     &[SidecarModuleInput {
//!         module_index: 0,
//!         interface: &interface,
//!         declarations: &interface,
//!         metadata: None,
//!     }],
//!     &provenance,
//! )?;
//! let bytes = sidecar.encode_canonical()?;
//! let decoded = SemanticSidecar::decode_canonical(&bytes, DecodeLimits::DEFAULT)?;
//! assert_eq!(decoded, sidecar);
//! validate_sidecar(&program, &decoded)?;
//! # Ok(())
//! # }
//! ```

mod build;
mod build_contracts;
mod build_evidence;
mod codec_decode;
mod codec_decode_entries;
mod codec_encode;
mod error;
mod model;
mod refs;
mod scope;
mod validate;
mod validate_contracts;
mod validate_evidence;

use std::collections::BTreeMap;

use super::address::FactHash;
use super::cbor::DecodeLimits;
use super::logical::ModuleIdentity;

pub use build::build_sidecar;
pub use error::SidecarError;
pub use model::{
    BodiesProjection, BodyEntry, CanonicalContractBytes, ContractVisibility, ContractsProjection,
    DeclarationContract, EvidenceProjection, EvidenceSite, EvidenceSiteKind, ExprRoot,
    InstanceContract, InstanceEvidenceEntry, InstanceEvidenceKind, ItemRef, MetadataProjection,
    ModuleContracts, ModuleMetadataEntry, NodeRef, SidecarModuleInput, SupportTypeContract,
    TypeDeclRef,
};
pub use validate::validate_sidecar;

/// Canonical CBOR frame domain for v1 semantic sidecar objects.
pub const SIDECAR_DOMAIN: &str = "flick:sidecar:v1";

/// Supported sidecar wire envelope protocol version.
pub const SIDECAR_PROTOCOL: u8 = 1;

/// Supported sidecar schema version across all v1 projections.
pub const SIDECAR_SCHEMA: u8 = 1;

/// Versioned semantic fact sidecar paired with an untouched portable [`flick_ir::Program`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SemanticSidecar {
    /// Sidecar envelope protocol version (v1 = `1`).
    pub protocol: u8,
    /// Sidecar schema version (v1 = `1`).
    pub schema: u8,
    /// Portable IR version (`Program.ir_version`) this sidecar is bound to.
    pub ir_version: String,
    /// Minimal closed logical provenance map covering compiled and referenced modules.
    pub provenance: BTreeMap<String, ModuleIdentity>,
    /// Projection 1: Exposed & private checked semantic contracts.
    pub contracts: ContractsProjection,
    /// Projection 2: Selected static/local dictionary evidence and concrete instance fingerprints.
    pub evidence: EvidenceProjection,
    /// Projection 3a: Canonical local executable body hashes and runtime references.
    pub bodies: BodiesProjection,
    /// Projection 3b: Separately keyed source metadata (`SourceHash`, spans, docs, expansions).
    pub metadata: MetadataProjection,
}

impl SemanticSidecar {
    /// Canonical CBOR frame domain (`"flick:sidecar:v1"`).
    pub const DOMAIN: &'static str = SIDECAR_DOMAIN;

    /// Supported sidecar envelope protocol version (`1`).
    pub const PROTOCOL: u8 = SIDECAR_PROTOCOL;

    /// Supported sidecar schema version (`1`).
    pub const SCHEMA: u8 = SIDECAR_SCHEMA;

    /// Independently inspects Projection 1 (exposed & private semantic contracts).
    #[must_use]
    pub const fn contracts(&self) -> &ContractsProjection {
        &self.contracts
    }

    /// Independently inspects Projection 2 (dictionary evidence & concrete instance fingerprints).
    #[must_use]
    pub const fn evidence(&self) -> &EvidenceProjection {
        &self.evidence
    }

    /// Independently inspects Projection 3a (canonical executable bodies per item).
    #[must_use]
    pub const fn bodies(&self) -> &BodiesProjection {
        &self.bodies
    }

    /// Independently inspects Projection 3b (separately keyed source metadata).
    #[must_use]
    pub const fn metadata(&self) -> &MetadataProjection {
        &self.metadata
    }

    /// Encodes this sidecar into a strict D04 canonical CBOR frame
    /// `["flick:sidecar:v1", 1, payload]`.
    ///
    /// # Errors
    ///
    /// Returns [`SidecarError`] if protocol/schema versions are unsupported, any canonical
    /// collection is unsorted, or nested metadata/provenance fails validation.
    pub fn encode_canonical(&self) -> Result<Vec<u8>, SidecarError> {
        codec_encode::encode_sidecar(self)
    }

    /// Decodes and validates a framed `"flick:sidecar:v1"` CBOR byte slice under `limits`.
    ///
    /// Preserves byte-for-byte round-trip invariance (`decode_canonical(bytes)?.encode_canonical()? == bytes`).
    /// Call [`validate_sidecar`] afterward to cross-check against the linked [`flick_ir::Program`].
    ///
    /// # Errors
    ///
    /// Returns [`SidecarError`] on malformed CBOR, unknown domain/protocol/schema, invalid
    /// address envelopes, or non-canonical ordering.
    pub fn decode_canonical(bytes: &[u8], limits: DecodeLimits) -> Result<Self, SidecarError> {
        codec_decode::decode_sidecar(bytes, limits)
    }

    /// Computes the content-addressed [`FactHash`] (`"flick:fact:v1"`, domain 8, schema 1) of
    /// the complete canonical sidecar bytes (including separately keyed source metadata).
    pub fn fact_hash(&self) -> Result<FactHash, SidecarError> {
        let bytes = self.encode_canonical()?;
        Ok(FactHash::from_payload(&bytes))
    }

    /// Computes the content-addressed [`FactHash`] (`"flick:fact:v1"`, domain 8, schema 1) of
    /// the semantic projections alone (`contracts`, `evidence`, `bodies`), invariant under
    /// comments, formatting, and source-path changes.
    pub fn semantic_fact_hash(&self) -> Result<FactHash, SidecarError> {
        let bytes = codec_encode::encode_semantic_core(self)?;
        Ok(FactHash::from_payload(&bytes))
    }
}
