//! Module manifests (`"flick:module-manifest:v1"`, schema `1`; RFC §16.1, CACI-08.1).
//!
//! A [`ModuleManifest`] binds the source names of one checked module to the
//! typed objects that define it: its exposed contract, the declarations it
//! exports or keeps private, its instances, the order of its initializers,
//! the host code it carries and a reference to its source metadata. It is an
//! immutable object of the verified store under a [`ManifestHash`], so two
//! modules with identical code still have their own manifests and their own
//! initialization (D21).
//!
//! Documentation, spans and paths stay in the [`SourceMetadata`](super::SourceMetadata)
//! artifact the manifest references. A comment changes that reference and the
//! [`ManifestHash`], while [`semantic_hash`](ModuleManifest::semantic_hash) and
//! [`signature_hash`](ModuleManifest::signature_hash) stay equal, so consumers
//! keyed by them keep their results.
mod build;
pub(super) mod codec;
mod materialize;

use std::error::Error;
use std::fmt;

pub use build::{ManifestBuild, build_module_manifest};
pub use materialize::{ManifestLocation, MaterializedModule};

use super::address::{
    AddressError, ArtifactHash, BodyHash, FactHash, InstanceHash, InterfaceHash, ManifestHash,
    SemanticRef,
};
use super::cbor::{CborError, DecodeLimits, FrameError};
use super::evidence::InstanceId;
use super::logical::{DefId, ModuleIdentity, namespace_tag};
use super::sidecar::SidecarError;
use super::store::{ContentId, Mismatch, StoreError, VerifiedObject};
use super::types::NonCanonical;
use crate::iface::Namespace;

/// Frame domain of a module manifest, the payload of its [`ManifestHash`].
pub const MODULE_MANIFEST_DOMAIN: &str = "flick:module-manifest:v1";
/// Frame domain of a module's signature projection, the payload of its [`FactHash`].
pub const MODULE_SIGNATURE_DOMAIN: &str = "flick:module-signature:v1";
/// Schema of both frames.
pub const MODULE_MANIFEST_SCHEMA: u8 = 1;

/// The immutable map from a module's source names to its typed objects.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModuleManifest {
    /// The module, or the application of a parameterized one.
    pub module: ModuleIdentity,
    /// The exposed contract: exported declarations, support types, instances
    /// and suspended positions, as importers check against it.
    pub interface: InterfaceHash,
    /// Sorted by [`ManifestExport::key`].
    pub exports: Vec<ManifestExport>,
    /// Every declaration the module defines, exposed or private, sorted by [`DefId`].
    pub declarations: Vec<DeclarationEntry>,
    /// Sorted by [`InstanceId`].
    pub instances: Vec<InstanceEntry>,
    /// The initializers in the order of the lowered items, where the backends
    /// start their schedule, then the lexical scopes ascribed module
    /// expressions capture, in source order.
    pub initialization: Vec<InitStep>,
    /// Host code the module carries, in source order.
    pub resources: Vec<Resource>,
    /// The module's [`SourceMetadata`](super::SourceMetadata) artifact.
    pub metadata: Option<ArtifactHash>,
}

/// A name importers or the host reach the module by.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ManifestExport {
    /// A declaration of this module or a re-exported one of another.
    Entity {
        namespace: Namespace,
        name: String,
        def_id: DefId,
        interface: InterfaceHash,
    },
    /// A function the host calls by its `@export` name.
    Host { name: String, def_id: DefId },
    /// An imported module re-exported as `module M`.
    Module {
        path: String,
        module: ModuleIdentity,
    },
}

impl ManifestExport {
    /// The wire tag and name exports are sorted and looked up by.
    #[must_use]
    pub fn key(&self) -> (u64, &str) {
        match self {
            Self::Entity {
                namespace, name, ..
            } => (namespace_tag(*namespace), name),
            Self::Host { name, .. } => (EXPORT_HOST, name),
            Self::Module { path, .. } => (EXPORT_MODULE, path),
        }
    }
}

pub(super) const EXPORT_HOST: u64 = 3;
pub(super) const EXPORT_MODULE: u64 = 4;

/// A declaration's checked contract and, for a value, its local body.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DeclarationEntry {
    pub def_id: DefId,
    pub interface: InterfaceHash,
    pub body: Option<BodyHash>,
}

/// An instance's checked contract and its implementation fingerprint.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InstanceEntry {
    pub id: InstanceId,
    pub interface: InterfaceHash,
    pub implementation: InstanceHash,
}

/// One step of a module's initialization.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum InitStep {
    /// A top-level value.
    Value(DefId),
    /// An instance dictionary.
    Instance(InstanceId),
    /// The bindings of the module a lexical capture sees, which the backends
    /// initialize in a phase of their own. Its source offset stays out.
    Scope(Vec<String>),
}

/// Host code a module carries.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Resource {
    /// A `foreign module inline` preamble: its exact bytes.
    Preamble(ArtifactHash),
}

impl ModuleManifest {
    /// The framed canonical CBOR `["flick:module-manifest:v1", 1, payload]`.
    pub fn encode(&self) -> Result<Vec<u8>, ManifestError> {
        codec::encode_manifest(self, self.metadata)
    }

    /// Decodes a frame [`encode`](Self::encode) produced; unsorted or duplicate entries are errors.
    pub fn decode(bytes: &[u8], limits: DecodeLimits) -> Result<Self, ManifestError> {
        codec::decode_manifest(bytes, limits)
    }

    /// The address of the manifest, metadata reference included.
    pub fn hash(&self) -> Result<ManifestHash, ManifestError> {
        Ok(ManifestHash::from_payload(&self.encode()?))
    }

    /// The manifest as an object of the verified store.
    pub fn object(&self) -> Result<VerifiedObject, ManifestError> {
        let bytes = self.encode()?;
        let id = ContentId::from(ManifestHash::from_payload(&bytes));
        Ok(VerifiedObject::from_payload(id, &bytes)?)
    }

    /// The manifest a verified store object holds.
    pub fn from_object(
        object: &VerifiedObject,
        limits: DecodeLimits,
    ) -> Result<Self, ManifestError> {
        let id = ManifestHash::try_from(SemanticRef::from(object.id()))?;
        let frame = super::cbor::decode_frame(
            object.bytes(),
            ManifestHash::DOMAIN,
            ManifestHash::SCHEMA,
            limits,
        )?;
        let manifest = Self::decode(
            frame
                .payload
                .as_bytes()
                .ok_or(ManifestError::InvalidStructure(
                    "a manifest object holds a byte string",
                ))?,
            limits,
        )?;
        debug_assert_eq!(manifest.hash().ok(), Some(id));
        Ok(manifest)
    }

    /// The digest of everything but the metadata reference: what executing
    /// or linking the module depends on.
    pub fn semantic_hash(&self) -> Result<FactHash, ManifestError> {
        Ok(FactHash::from_payload(&codec::encode_manifest(self, None)?))
    }

    /// The digest of what importers check against: the module, its exposed
    /// contract and its exports, `["flick:module-signature:v1", 1, payload]`.
    pub fn signature_hash(&self) -> Result<FactHash, ManifestError> {
        Ok(FactHash::from_payload(&codec::encode_signature(self)?))
    }

    /// The entity importers reach by `namespace` and `name`.
    #[must_use]
    pub fn export(&self, namespace: Namespace, name: &str) -> Option<&ManifestExport> {
        let key = (namespace_tag(namespace), name);
        self.exports
            .binary_search_by(|entry| entry.key().cmp(&key))
            .ok()
            .map(|index| &self.exports[index])
    }

    /// The declaration of this module a source name in it reaches: an export
    /// first, else a private declaration.
    #[must_use]
    pub fn lookup(&self, namespace: Namespace, name: &str) -> Option<&DeclarationEntry> {
        if let Some(ManifestExport::Entity { def_id, .. }) = self.export(namespace, name) {
            return self.declaration(def_id);
        }
        self.declarations.iter().find(|entry| {
            let entity = entry.def_id.entity();
            entity.namespace == namespace && entity.name == name
        })
    }

    /// The declaration of this module `id` names.
    #[must_use]
    pub fn declaration(&self, id: &DefId) -> Option<&DeclarationEntry> {
        self.declarations
            .binary_search_by(|entry| entry.def_id.cmp(id))
            .ok()
            .map(|index| &self.declarations[index])
    }

    /// The instance of this module `id` names.
    #[must_use]
    pub fn instance(&self, id: &InstanceId) -> Option<&InstanceEntry> {
        self.instances
            .binary_search_by(|entry| entry.id.cmp(id))
            .ok()
            .map(|index| &self.instances[index])
    }
}

/// Why a module has no manifest, or a manifest no objects.
#[derive(Debug)]
pub enum ManifestError {
    Frame(FrameError),
    Cbor(CborError),
    Address(AddressError),
    Sidecar(SidecarError),
    NonCanonical(NonCanonical),
    /// The payload does not have the v1 shape.
    InvalidStructure(&'static str),
    /// A sorted table is out of order or repeats an entry.
    NonCanonicalOrder(&'static str),
    /// An item of the module has no canonical identity yet, so the module
    /// keeps the compiler's ordinary path.
    Unsupported {
        module: String,
        item: u32,
        name: Option<String>,
        reason: &'static str,
    },
    /// An export or re-exported module whose identity provenance lacks.
    UnresolvedExport(String),
    /// The store has no object for a reference.
    Dangling {
        location: ManifestLocation,
        id: ContentId,
    },
    /// The store failed or held other bytes for a reference.
    Store {
        location: ManifestLocation,
        error: StoreError,
    },
    /// The producer's bytes are not the object it addressed.
    Mismatch(Mismatch),
}

impl fmt::Display for ManifestError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Frame(error) => write!(f, "manifest frame: {error}"),
            Self::Cbor(error) => write!(f, "manifest CBOR: {error}"),
            Self::Address(error) => write!(f, "manifest reference: {error}"),
            Self::Sidecar(error) => write!(f, "manifest input: {error}"),
            Self::NonCanonical(error) => write!(f, "manifest input: {error}"),
            Self::InvalidStructure(message) => write!(f, "invalid manifest: {message}"),
            Self::NonCanonicalOrder(field) => write!(f, "manifest `{field}` is not sorted"),
            Self::Unsupported {
                module,
                name: Some(name),
                reason,
                ..
            } => write!(f, "`{module}` has no manifest: `{name}` is {reason}"),
            Self::Unsupported {
                module,
                item,
                name: None,
                reason,
            } => write!(f, "`{module}` has no manifest: item {item} is {reason}"),
            Self::UnresolvedExport(name) => write!(f, "export `{name}` has no identity"),
            Self::Dangling { location, id } => {
                write!(
                    f,
                    "{location} names {}, which the store lacks",
                    SemanticRef::from(*id)
                )
            }
            Self::Store { location, error } => write!(f, "{location}: {error}"),
            Self::Mismatch(error) => write!(f, "manifest object: {error}"),
        }
    }
}

impl Error for ManifestError {}

macro_rules! from_error {
    ($($variant:ident($error:ty)),+) => {$(
        impl From<$error> for ManifestError {
            fn from(error: $error) -> Self {
                Self::$variant(error)
            }
        }
    )+};
}

from_error!(
    Frame(FrameError),
    Cbor(CborError),
    Address(AddressError),
    Sidecar(SidecarError),
    NonCanonical(NonCanonical),
    Mismatch(Mismatch)
);
