//! Typed compiler identities, their canonical CBOR and a verified content
//! store, plus the executable body projection of native projects.
//!
//! The caller supplies locked origins for every referenced module. These keys
//! describe executable code; checker interfaces and runtime state carry their
//! own dependencies. Unsupported forms cannot be admitted to the store.
//!
//! Rust distinguishes a body, a closure and an action even before serialization.
//!
//! ```compile_fail,E0308
//! use flick_core::ir::identity::{BodyHash, CodeRef};
//! fn member(body: BodyHash) -> CodeRef {
//!     CodeRef { group: body, member: 0 }
//! }
//! ```
//!
//! ```compile_fail,E0308
//! use flick_core::ir::identity::{ActionKey, BodyHash};
//! fn submit(_: ActionKey) {}
//! fn submit_body(body: BodyHash) { submit(body) }
//! ```
#[cfg(feature = "native-project")]
use std::collections::{BTreeMap, BTreeSet};

#[cfg(feature = "native-project")]
use flick_ir::{Item, ItemKind};

#[cfg(feature = "native-project")]
mod action;
mod address;
#[cfg(feature = "native-project")]
mod body;
mod cbor;
#[cfg(feature = "native-project")]
mod closed;
#[cfg(feature = "native-project")]
mod evidence;
#[cfg(feature = "native-project")]
mod logical;
#[cfg(feature = "native-project")]
mod manifest;
#[cfg(feature = "native-project")]
mod metadata;
#[cfg(feature = "native-project")]
mod package;
#[cfg(feature = "native-project")]
mod program;
#[cfg(feature = "native-project")]
mod provenance;
#[cfg(feature = "native-project")]
mod sidecar;
mod store;
#[cfg(feature = "native-project")]
mod store_directory;
#[cfg(feature = "native-project")]
mod store_layered;
#[cfg(feature = "native-project")]
mod types;
#[cfg(feature = "native-project")]
pub use action::{
    ACTION_RECORD_DOMAIN, ACTION_RECORD_SCHEMA, ACTION_RESULT_DOMAIN, ACTION_RESULT_SCHEMA,
    ActionError, ActionHit, ActionHost, ActionPart, ActionResult,
};
pub use address::{
    ActionKey, AddressError, ArtifactHash, BodyHash, CodeHash, EvidenceHash, FactHash,
    InstanceHash, InterfaceHash, LayoutHash, ManifestHash, ProofHash, QueryKey, SemanticRef,
    SourceHash, SpecializationKey, TypeHash,
};
pub use cbor::{
    CANONICAL_F32_NAN_BITS, CANONICAL_F64_NAN_BITS, CanonicalBigInt, CanonicalKey, CborError,
    CborValue, DecodeLimits, DecodedFrame, FrameError, LimitKind, Sign, TAG_BIGINT, TAG_FLOAT32,
    TAG_FLOAT64, decode_canonical, decode_frame, encode_canonical, encode_canonical_into,
    encode_frame,
};
#[cfg(feature = "native-project")]
pub use closed::{
    ClosedCode, CodeGraphNode, CodeGroup, CodeGroupMember, CodeMemberId, CodeRef, CodeTarget,
    LocalCodeDigest, ValueId, close_modules, close_modules_with_external,
    close_program_with_sidecar, close_program_with_sidecar_and_external, closed_code,
    condense_code_graph, visit_code_groups,
};
#[cfg(feature = "native-project")]
pub use evidence::{
    CanonicalEvidence, CanonicalEvidenceNode, CanonicalInstance, CanonicalWitness,
    DefaultMethodEvidence, DictionaryEvidence, DynamicDictRef, EvidenceInput, EvidenceMode,
    EvidenceRef, EvidenceScope, ExplicitDictionaryInput, InstanceFingerprintInput, InstanceId,
    InstanceIdentity, InstanceIdentityInput, InstanceItemInput, TypeRelationWitness,
    canonical_dict_evidence, canonical_evidence, canonical_explicit_dictionary,
    canonical_instance_fingerprint, canonical_instance_item, provenance_from_origins,
    substitutions_for_binders,
};
#[cfg(feature = "native-project")]
pub use logical::{DefId, ModuleId, ModuleIdentity, TypeId, is_valid_logical_package};
#[cfg(feature = "native-project")]
pub use manifest::{
    DeclarationEntry, InitStep, InstanceEntry, MODULE_MANIFEST_DOMAIN, MODULE_MANIFEST_SCHEMA,
    MODULE_SIGNATURE_DOMAIN, ManifestBuild, ManifestError, ManifestExport, ManifestLocation,
    MaterializedModule, ModuleManifest, Resource, build_module_manifest,
};
#[cfg(feature = "native-project")]
pub use metadata::{
    ByteRange, ExpansionProvenance, MetadataError, ModuleMetadataInput, NodePath,
    RemappedDebugLocations, RemappedExpansion, RemappedLocation, SOURCE_METADATA_DOMAIN,
    SOURCE_METADATA_SCHEMA, SourceLocation, SourceMetadata, SourceMetadataKey, SourcePosition,
    TextInputKind, TextObservation, debug_output_action_key, expansion_action_key,
    semantic_query_key,
};
#[cfg(feature = "native-project")]
pub use package::{
    ForeignResource, Lineage, PACKAGE_MANIFEST_DOMAIN, PACKAGE_MANIFEST_SCHEMA, PackageBuild,
    PackageClosure, PackageError, PackageIdentity, PackageLocation, PackageManifest, PluginPin,
    SemanticProfile, reconstruct_package,
};
#[cfg(feature = "native-project")]
pub use program::{
    Entrypoint, PROGRAM_MANIFEST_DOMAIN, PROGRAM_MANIFEST_SCHEMA, ProgramBuild, ProgramClosure,
    ProgramError, ProgramManifest, ProgramPlace, code_text, parse_code, parse_root,
    publish_program, resolve_program, root_text,
};
#[cfg(feature = "native-project")]
pub use provenance::{
    ModuleRecord, PackageOrigins, SiteOrigin, builtin_provenance, extract_provenance,
    interface_def_ids, interface_type_ids,
};
#[cfg(feature = "native-project")]
pub use sidecar::{
    BodiesProjection, BodyEntry, CanonicalContractBytes, ContractVisibility, ContractsProjection,
    DeclarationContract, EvidenceProjection, EvidenceSite, EvidenceSiteKind, ExprRoot,
    InstanceContract, InstanceEvidenceEntry, InstanceEvidenceKind, ItemRef, MetadataProjection,
    ModuleContracts, ModuleMetadataEntry, NodeRef, SIDECAR_DOMAIN, SIDECAR_PROTOCOL,
    SIDECAR_SCHEMA, SemanticSidecar, SidecarError, SidecarModuleInput, SupportTypeContract,
    TypeDeclRef, build_sidecar, validate_sidecar,
};
pub use store::{
    ContentId, ContentStore, MemoryHost, Mismatch, StoreError, StoreHost, VerifiedObject,
};
#[cfg(feature = "native-project")]
pub use store_directory::DirectoryHost;
#[cfg(feature = "native-project")]
pub use store_layered::LayeredHost;
#[cfg(feature = "native-project")]
pub use types::{
    CanonicalInterface, CanonicalType, NonCanonical, canonical_export,
    canonical_export_with_provenance, canonical_instance, canonical_instance_with_provenance,
    canonical_module_signature, canonical_module_signature_with_provenance, canonical_type,
    canonical_type_def, canonical_type_def_with_provenance, canonical_type_with_provenance,
};
#[cfg(all(test, feature = "native-project"))]
mod tests;

/// The local body's framed bytes and digest.
#[cfg(feature = "native-project")]
#[derive(Debug)]
pub struct CanonicalBody {
    bytes: Vec<u8>,
    hash: BodyHash,
    references: BTreeSet<ValueId>,
    pub(in crate::ir::identity) instance_references: BTreeSet<ValueId>,
}

#[cfg(feature = "native-project")]
impl CanonicalBody {
    /// Deterministic CBOR containing the domain, schema and payload.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// The typed address of these bytes.
    pub fn hash(&self) -> BodyHash {
        self.hash
    }
}

#[cfg(feature = "native-project")]
fn frame(domain: &str, schema: u8, payload: &CborValue) -> Option<Vec<u8>> {
    encode_frame(domain, schema, payload).ok()
}

/// Canonicalizes a checked value with resolved module origins.
///
/// Returns `None` if a node or its provenance cannot be represented by this
/// schema. The result excludes declaration names, spans and external bodies.
#[cfg(feature = "native-project")]
pub fn canonical_body(item: &Item, origins: &BTreeMap<String, String>) -> Option<CanonicalBody> {
    let ItemKind::Value {
        type_params,
        dicts,
        dict_constraints,
        ty,
        body,
        ..
    } = &item.kind
    else {
        return None;
    };
    if !dicts.is_empty() || !dict_constraints.is_empty() {
        return None;
    }
    let mut encoder = body::Encoder::new(origins, type_params);
    let scheme = encoder.optional_type(ty.as_ref())?;
    let expression = encoder.expr(body)?;
    let bytes = frame(
        BodyHash::DOMAIN,
        BodyHash::SCHEMA,
        &CborValue::Array(vec![
            CborValue::Unsigned(u64::try_from(type_params.len()).ok()?),
            scheme,
            expression,
        ]),
    )?;
    let hash = BodyHash::from_frame(&bytes);
    Some(CanonicalBody {
        bytes,
        hash,
        references: encoder.references,
        instance_references: encoder.instance_references,
    })
}

#[cfg(all(test, feature = "native-project"))]
mod vectors;

#[cfg(all(test, feature = "native-project"))]
mod vectors_tests;

#[cfg(all(test, feature = "native-project"))]
mod address_tests;

#[cfg(all(test, feature = "native-project"))]
mod body_tests;

#[cfg(all(test, feature = "native-project"))]
mod cbor_tests;

#[cfg(all(test, feature = "native-project"))]
mod closed_tests;

#[cfg(all(test, feature = "native-project"))]
mod evidence_tests;

#[cfg(all(test, feature = "native-project"))]
mod logical_tests;

#[cfg(all(test, feature = "native-project"))]
mod metadata_tests;

#[cfg(all(test, feature = "native-project"))]
mod sidecar_tests;

#[cfg(all(test, feature = "native-project"))]
mod types_tests;

#[cfg(test)]
pub(crate) mod store_conformance;

#[cfg(test)]
mod store_tests;

#[cfg(all(test, feature = "native-project"))]
mod store_directory_tests;

#[cfg(all(test, feature = "native-project"))]
mod store_layered_tests;

#[cfg(all(test, feature = "native-project"))]
mod manifest_tests;

#[cfg(all(test, feature = "native-project"))]
mod package_tests;

#[cfg(all(test, feature = "native-project"))]
mod action_tests;

#[cfg(all(test, feature = "native-project"))]
mod program_tests;
