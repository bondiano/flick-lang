//! Program manifests (`"flick:program-manifest:v1"`, schema `1`).
//!
//! A [`ProgramManifest`] pins one program from its entry points: the
//! snapshot of each package it loads, the manifest of each module in the
//! order the modules initialize, and each entry point by its definition and,
//! when closed code has one, its [`CodeRef`]. Its address is the program's
//! root. [`resolve_program`] reads the program back from a root and a store
//! alone and checks the whole required closure, so a checkout that moved on
//! cannot lend a newer helper or initializer to an older program, and
//! [`publish_program`] stores a root only after that check passes.
mod closure;
mod codec;

use std::collections::BTreeMap;
use std::error::Error;
use std::fmt;

pub use closure::ProgramClosure;

use super::address::{CodeHash, ManifestHash, SemanticRef};
use super::cbor::{DecodeLimits, decode_frame};
use super::closed::CodeRef;
use super::logical::DefId;
use super::manifest::ManifestError;
use super::package::{PackageError, SemanticProfile};
use super::store::{ContentId, ContentStore, StoreError, StoreHost, VerifiedObject};

/// Frame domain of a program manifest, the payload of its [`ManifestHash`].
pub const PROGRAM_MANIFEST_DOMAIN: &str = "flick:program-manifest:v1";
/// Schema of the frame.
pub const PROGRAM_MANIFEST_SCHEMA: u8 = 1;

/// One program, pinned from its entry points.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProgramManifest {
    pub semantics: SemanticProfile,
    /// The snapshot of each package the program loads, by package name.
    pub packages: BTreeMap<String, ManifestHash>,
    /// The manifest of each module the program loads, in the order the
    /// modules initialize: each after the modules it imports.
    pub modules: Vec<(String, ManifestHash)>,
    /// Sorted by module, then name.
    pub entrypoints: Vec<Entrypoint>,
}

/// A definition the program starts from.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Entrypoint {
    pub module: String,
    pub name: String,
    pub def_id: DefId,
    /// The closed code of the definition. Closed code withholds a definition
    /// that reaches one without a canonical body, such as a host primitive,
    /// so such an entry is pinned by its module's manifest alone.
    pub code: Option<CodeRef>,
}

impl Entrypoint {
    /// The key entries are sorted by.
    #[must_use]
    pub fn key(&self) -> (&str, &str) {
        (&self.module, &self.name)
    }
}

/// A program manifest and every object its closure needs that its producer holds.
#[derive(Debug)]
pub struct ProgramBuild {
    pub manifest: ProgramManifest,
    /// One per address; publish them with [`publish_program`].
    pub objects: Vec<VerifiedObject>,
}

impl ProgramManifest {
    /// The framed canonical CBOR `["flick:program-manifest:v1", 1, payload]`.
    pub fn encode(&self) -> Result<Vec<u8>, ProgramError> {
        Ok(codec::encode(self)?)
    }

    /// Decodes a frame [`encode`](Self::encode) produced.
    pub fn decode(bytes: &[u8], limits: DecodeLimits) -> Result<Self, ProgramError> {
        Ok(codec::decode(bytes, limits)?)
    }

    /// The program's root: the address of the whole manifest.
    pub fn hash(&self) -> Result<ManifestHash, ProgramError> {
        Ok(ManifestHash::from_payload(&self.encode()?))
    }

    /// The manifest as an object of the verified store.
    pub fn object(&self) -> Result<VerifiedObject, ProgramError> {
        let bytes = self.encode()?;
        let id = ContentId::from(ManifestHash::from_payload(&bytes));
        VerifiedObject::from_payload(id, &bytes)
            .map_err(|error| ProgramError::Manifest(error.into()))
    }

    /// The manifest a verified store object holds; a package or module
    /// manifest is an error.
    pub fn from_object(
        object: &VerifiedObject,
        limits: DecodeLimits,
    ) -> Result<Self, ProgramError> {
        let frame = decode_frame(
            object.bytes(),
            ManifestHash::DOMAIN,
            ManifestHash::SCHEMA,
            limits,
        )
        .map_err(|error| ProgramError::Manifest(error.into()))?;
        let bytes = frame.payload.as_bytes().ok_or(ProgramError::Manifest(
            ManifestError::InvalidStructure("a manifest object holds a byte string"),
        ))?;
        Self::decode(bytes, limits)
    }

    /// Reads every object the program needs from `store` and checks it.
    ///
    /// # Errors
    ///
    /// The first problem in a fixed order: packages by name, then modules in
    /// initialization order, then entry points, each followed depth first.
    pub fn closure<H: StoreHost>(
        &self,
        store: &ContentStore<H>,
        limits: DecodeLimits,
    ) -> Result<ProgramClosure, ProgramError> {
        closure::read(self, store, limits)
    }
}

/// Reads the program `root` names from `store` alone and checks its whole closure.
///
/// # Errors
///
/// As [`ProgramManifest::closure`]; a root the store lacks is
/// [`ProgramError::Dangling`] at [`ProgramPlace::Root`], and a root that
/// names another kind of manifest is [`ProgramError::Manifest`].
pub fn resolve_program<H: StoreHost>(
    store: &ContentStore<H>,
    root: ManifestHash,
    limits: DecodeLimits,
) -> Result<ProgramClosure, ProgramError> {
    let object = closure::fetch(store, ProgramPlace::Root, root.into())?;
    ProgramManifest::from_object(&object, limits)?.closure(store, limits)
}

/// Stores the objects of `build`, checks the program's closure in `store`
/// and only then stores its root, which it returns.
///
/// # Errors
///
/// A failed write, or the first problem [`ProgramManifest::closure`] finds;
/// the root is not stored then.
pub fn publish_program<H: StoreHost>(
    store: &ContentStore<H>,
    build: &ProgramBuild,
) -> Result<ManifestHash, ProgramError> {
    let put = |object: &VerifiedObject| {
        store.put(object).map_err(|error| ProgramError::Store {
            place: ProgramPlace::Root,
            error,
        })
    };
    for object in &build.objects {
        put(object)?;
    }
    build.manifest.closure(store, DecodeLimits::DEFAULT)?;
    let root = build.manifest.object()?;
    put(&root)?;
    build.manifest.hash()
}

/// The text a root is printed and passed as: its 36-byte wire address in
/// lowercase hexadecimal.
#[must_use]
pub fn root_text(root: ManifestHash) -> String {
    SemanticRef::from(root).to_string()
}

/// The root [`root_text`] printed, or `None` for other text.
#[must_use]
pub fn parse_root(text: &str) -> Option<ManifestHash> {
    ManifestHash::from_wire(&wire(text)?).ok()
}

/// The text a code reference is printed and passed as: its group as
/// [`root_text`] prints a root, a colon and the member's index.
#[must_use]
pub fn code_text(code: CodeRef) -> String {
    format!("{}:{}", SemanticRef::from(code.group), code.member)
}

/// The code reference [`code_text`] printed, or `None` for other text.
#[must_use]
pub fn parse_code(text: &str) -> Option<CodeRef> {
    let (group, member) = text.split_once(':')?;
    if member.is_empty() || !member.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    Some(CodeRef {
        group: CodeHash::from_wire(&wire(group)?).ok()?,
        member: member.parse().ok()?,
    })
}

/// The 36-byte wire address `text` spells in hexadecimal.
pub(super) fn wire(text: &str) -> Option<Vec<u8>> {
    if text.len() != 72 || !text.is_ascii() {
        return None;
    }
    (0..36)
        .map(|i| u8::from_str_radix(&text[2 * i..2 * i + 2], 16).ok())
        .collect()
}

/// Where a program's closure holds a reference.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProgramPlace {
    /// The program manifest itself.
    Root,
    /// `modules[name]`.
    Module(String),
    /// A code group an entry point reaches, or an object one of its members names.
    Code(CodeHash),
}

impl fmt::Display for ProgramPlace {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Root => f.write_str("the program manifest"),
            Self::Module(name) => write!(f, "modules[{name}]"),
            Self::Code(group) => write!(f, "code group {}", SemanticRef::from(*group)),
        }
    }
}

/// Why a program has no manifest, or a root no complete closure.
#[derive(Debug)]
pub enum ProgramError {
    /// The root's frame: undecodable, or another kind of manifest.
    Manifest(ManifestError),
    /// A package of the program could not be pinned.
    Unpinned(Box<PackageError>),
    /// The package `name` names does not reconstruct.
    Package {
        name: String,
        error: Box<PackageError>,
    },
    /// A module manifest is missing an object, undecodable or of another kind.
    Module {
        module: String,
        error: ManifestError,
    },
    /// The store has no object for a reference.
    Dangling { place: ProgramPlace, id: ContentId },
    /// The store failed or held other bytes for a reference.
    Store {
        place: ProgramPlace,
        error: StoreError,
    },
    /// The program pins `module` at another manifest than its package does.
    Mixed {
        module: String,
        program: ManifestHash,
        package: ManifestHash,
    },
    /// An entry point its module does not export as a value.
    Entry { module: String, name: String },
    /// A code group that does not decode or lacks the member named.
    Code { group: CodeHash, reason: String },
}

impl fmt::Display for ProgramError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Manifest(error) => write!(f, "program manifest: {error}"),
            Self::Unpinned(error) => write!(f, "a package has no manifest: {error}"),
            Self::Package { name, error } => write!(f, "package `{name}`: {error}"),
            Self::Module { module, error } => write!(f, "module `{module}`: {error}"),
            Self::Dangling { place, id } => write!(
                f,
                "{place} names {}, which the store lacks",
                SemanticRef::from(*id)
            ),
            Self::Store { place, error } => write!(f, "{place}: {error}"),
            Self::Mixed {
                module,
                program,
                package,
            } => write!(
                f,
                "module `{module}` is {} in the program but {} in its package",
                SemanticRef::from(*program),
                SemanticRef::from(*package)
            ),
            Self::Entry { module, name } => {
                write!(
                    f,
                    "entry `{module}.{name}` is not a value its module exports"
                )
            }
            Self::Code { group, reason } => {
                write!(f, "code group {}: {reason}", SemanticRef::from(*group))
            }
        }
    }
}

impl Error for ProgramError {}

impl From<ManifestError> for ProgramError {
    fn from(error: ManifestError) -> Self {
        Self::Manifest(error)
    }
}
