//! Package manifests (`"flick:package-manifest:v1"`, schema `1`).
//!
//! A [`PackageManifest`] pins the contents of one resolved package: the
//! manifests of its modules, the snapshots of the packages it depends on, the
//! VM plugins it requires and the foreign libraries its bindings name, under
//! the semantic profile they were checked in. Its name, version and lineage
//! stay what the lock resolves; the content pin is added beside them.
//!
//! A manifest has two digests:
//! - the **snapshot**, [`hash`](PackageManifest::hash), a [`ManifestHash`] of
//!   everything, the identity included. Dependents, locks and caches pin a
//!   package by it, and [`reconstruct_package`] reads a package back from it.
//! - the **root**, [`root`](PackageManifest::root), a [`FactHash`] of the same
//!   frame with the package's own identity left out. Identical content from
//!   two lineages shares a root while their snapshots differ.
//!
//! No checkout path enters either: modules are named by their module names,
//! foreign libraries by the specifier their binding writes, and a package
//! from a path or from the local filesystem has the lineage `local`.
pub(super) mod codec;
mod foreign;
mod reconstruct;

use std::collections::BTreeMap;
use std::error::Error;
use std::{fmt, io};

pub use reconstruct::{PackageClosure, reconstruct_package};

use super::address::{ArtifactHash, FactHash, ManifestHash, SemanticRef};
use super::cbor::DecodeLimits;
use super::manifest::ManifestError;
use super::store::{ContentId, StoreError, VerifiedObject};
use crate::iface::IFACE_VERSION;

/// Frame domain of a package manifest, the payload of its [`ManifestHash`].
pub const PACKAGE_MANIFEST_DOMAIN: &str = "flick:package-manifest:v1";
/// Schema of the frame.
pub const PACKAGE_MANIFEST_SCHEMA: u8 = 1;

/// What one resolved package contains, under its logical identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackageManifest {
    pub identity: PackageIdentity,
    pub semantics: SemanticProfile,
    /// The manifest of each module, by module name.
    pub modules: BTreeMap<String, ManifestHash>,
    /// The snapshot of each package it depends on, by dependency name.
    pub dependencies: BTreeMap<String, ManifestHash>,
    /// Sorted by id.
    pub plugins: Vec<PluginPin>,
    /// Sorted by [`ForeignResource::key`].
    pub foreign: Vec<ForeignResource>,
}

/// The name, version and lineage a package resolves under.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackageIdentity {
    pub name: String,
    pub version: String,
    pub lineage: Lineage,
}

/// Where a package comes from, without what pins it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Lineage {
    /// A path dependency, a project built in place or a source on the local
    /// filesystem: nothing beyond its name and version.
    Local,
    /// A fetched package, by the lock's source key: `git+<url>?tag=…` or `url+<url>`.
    Fetched(String),
}

impl Lineage {
    /// The text the frame holds for a local lineage.
    pub const LOCAL: &'static str = "local";

    /// The lineage of a package the lock names by the source key `key`
    /// (`git+…` or `url+…`, without `#` and a commit). A source on the local
    /// filesystem is [`Lineage::Local`], so its path never enters.
    #[must_use]
    pub fn of_source_key(key: &str) -> Self {
        if is_remote_key(key) {
            Self::Fetched(key.to_owned())
        } else {
            Self::Local
        }
    }

    fn as_str(&self) -> &str {
        match self {
            Self::Local => Self::LOCAL,
            Self::Fetched(key) => key,
        }
    }

    fn parse(text: &str) -> Option<Self> {
        if text == Self::LOCAL {
            Some(Self::Local)
        } else {
            is_remote_key(text).then(|| Self::Fetched(text.to_owned()))
        }
    }
}

/// Whether `key` is a `git+` or `url+` source key whose URL is not a file.
fn is_remote_key(key: &str) -> bool {
    let url = if let Some(rest) = key.strip_prefix("git+") {
        rest.split_once("?tag=").map_or(rest, |(url, _)| url)
    } else if let Some(url) = key.strip_prefix("url+") {
        url
    } else {
        return false;
    };
    if url.chars().any(|c| c.is_whitespace() || c.is_control()) {
        return false;
    }
    match url.split_once("://") {
        Some((scheme, rest)) => {
            !scheme.eq_ignore_ascii_case("file") && !rest.is_empty() && !rest.starts_with('/')
        }
        // scp-like `user@host:path`; a Windows drive has no `@`
        None => url
            .split_once(':')
            .is_some_and(|(host, _)| host.contains('@') && !host.contains('/')),
    }
}

/// The semantics a package's modules were checked and lowered under. It is
/// its own versioned field, so a later input is a new profile version.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SemanticProfile {
    /// The version of the portable IR, `flick_ir::VERSION`.
    pub ir: String,
    /// The version of checked interfaces, `IFACE_VERSION`.
    pub interface: u32,
}

impl SemanticProfile {
    /// The version of this profile's shape in the frame.
    pub const VERSION: u64 = 1;

    /// The profile of this compiler.
    #[must_use]
    pub fn current() -> Self {
        Self {
            ir: flick_ir::VERSION.to_owned(),
            interface: IFACE_VERSION,
        }
    }
}

/// A VM plugin a package ships, by the pin beside its component
/// (`vm-plugin.json`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PluginPin {
    pub id: String,
    pub version: String,
    /// SHA-256 of the component.
    pub sha256: [u8; 32],
    /// The `flick:vm-plugin` versions it speaks, `[minimum, maximum_exclusive)`.
    pub api: (String, String),
}

/// A foreign library a binding of the package names.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ForeignResource {
    /// A file beside its module (`from "./lib"`), pinned by its bytes.
    Present {
        module: String,
        specifier: String,
        library: ArtifactHash,
    },
    /// A file beside its module that was missing when the manifest was built.
    /// Its package root differs from one with the file present, and linking
    /// reports the missing library as it would without a manifest.
    Absent { module: String, specifier: String },
    /// A library the system loader finds by name, which the package does not ship.
    System { name: String },
}

impl ForeignResource {
    /// The wire tag, module and specifier (or name) resources are sorted by.
    #[must_use]
    pub fn key(&self) -> (u64, &str, &str) {
        match self {
            Self::Present {
                module, specifier, ..
            } => (0, module, specifier),
            Self::Absent { module, specifier } => (1, module, specifier),
            Self::System { name } => (2, "", name),
        }
    }
}

/// A package manifest and the objects it references that its producer
/// holds: its module manifests and theirs, and its present libraries.
#[derive(Debug)]
pub struct PackageBuild {
    pub manifest: PackageManifest,
    /// One per address, sorted; publish them with the manifest's own object.
    pub objects: Vec<VerifiedObject>,
}

impl PackageManifest {
    /// The framed canonical CBOR `["flick:package-manifest:v1", 1, payload]`.
    pub fn encode(&self) -> Result<Vec<u8>, PackageError> {
        Ok(codec::encode(self, true)?)
    }

    /// Decodes a frame [`encode`](Self::encode) produced.
    pub fn decode(bytes: &[u8], limits: DecodeLimits) -> Result<Self, PackageError> {
        Ok(codec::decode(bytes, limits)?)
    }

    /// The snapshot: the address of the whole manifest, identity included.
    pub fn hash(&self) -> Result<ManifestHash, PackageError> {
        Ok(ManifestHash::from_payload(&self.encode()?))
    }

    /// The root: the digest of the manifest without the package's own
    /// identity, the same frame with a null identity.
    pub fn root(&self) -> Result<FactHash, PackageError> {
        Ok(FactHash::from_payload(&codec::encode(self, false)?))
    }

    /// The manifest as an object of the verified store.
    pub fn object(&self) -> Result<VerifiedObject, PackageError> {
        let bytes = self.encode()?;
        let id = ContentId::from(ManifestHash::from_payload(&bytes));
        VerifiedObject::from_payload(id, &bytes)
            .map_err(|error| PackageError::Manifest(error.into()))
    }

    /// The manifest a verified store object holds; a module manifest or any
    /// other frame is an error.
    pub fn from_object(
        object: &VerifiedObject,
        limits: DecodeLimits,
    ) -> Result<Self, PackageError> {
        let id = ManifestHash::try_from(SemanticRef::from(object.id()))
            .map_err(|error| PackageError::Manifest(error.into()))?;
        let frame = super::cbor::decode_frame(
            object.bytes(),
            ManifestHash::DOMAIN,
            ManifestHash::SCHEMA,
            limits,
        )
        .map_err(|error| PackageError::Manifest(error.into()))?;
        let bytes = frame.payload.as_bytes().ok_or(PackageError::Manifest(
            ManifestError::InvalidStructure("a manifest object holds a byte string"),
        ))?;
        let manifest = Self::decode(bytes, limits)?;
        debug_assert_eq!(manifest.hash().ok(), Some(id));
        Ok(manifest)
    }
}

/// Where a package manifest holds a reference.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PackageLocation {
    /// The package manifest itself.
    Snapshot,
    Module(String),
    Dependency(String),
    Foreign(usize),
}

impl fmt::Display for PackageLocation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Snapshot => f.write_str("the package manifest"),
            Self::Module(name) => write!(f, "modules[{name}]"),
            Self::Dependency(name) => write!(f, "dependencies[{name}]"),
            Self::Foreign(i) => write!(f, "foreign[{i}]"),
        }
    }
}

/// Why a package has no manifest, or a manifest no objects.
#[derive(Debug)]
pub enum PackageError {
    /// The manifest's frame, or a module manifest it reads.
    Manifest(ManifestError),
    /// A module of the package has no manifest, or its manifest no objects.
    Module {
        module: String,
        error: ManifestError,
    },
    /// The store has no object for a reference of the package `package`.
    Dangling {
        package: String,
        location: PackageLocation,
        id: ContentId,
    },
    /// The store failed or held other bytes for a reference.
    Store {
        package: String,
        location: PackageLocation,
        error: StoreError,
    },
    /// Packages that depend on each other.
    Cycle(String),
    /// A package or module the build named but did not load.
    Unresolved(String),
    /// A package without the name and version a manifest needs.
    Identity(String),
    /// A package's VM plugin has no readable pin.
    Plugin { package: String, reason: String },
    /// A foreign library could not be read.
    Foreign { specifier: String, error: io::Error },
}

impl fmt::Display for PackageError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Manifest(error) => write!(f, "package manifest: {error}"),
            Self::Module { module, error } => write!(f, "module `{module}`: {error}"),
            Self::Dangling {
                package,
                location,
                id,
            } => write!(
                f,
                "`{package}`: {location} names {:?}, which the store lacks",
                SemanticRef::from(*id)
            ),
            Self::Store {
                package,
                location,
                error,
            } => write!(f, "`{package}`: {location}: {error}"),
            Self::Cycle(name) => write!(f, "package `{name}` depends on itself"),
            Self::Unresolved(name) => write!(f, "`{name}` was not loaded"),
            Self::Identity(name) => {
                write!(f, "package `{name}` has no `[package]` name and version")
            }
            Self::Plugin { package, reason } => {
                write!(f, "the VM plugin of `{package}` has no pin: {reason}")
            }
            Self::Foreign { specifier, error } => {
                write!(f, "foreign library `{specifier}`: {error}")
            }
        }
    }
}

impl Error for PackageError {}

impl From<ManifestError> for PackageError {
    fn from(error: ManifestError) -> Self {
        Self::Manifest(error)
    }
}
