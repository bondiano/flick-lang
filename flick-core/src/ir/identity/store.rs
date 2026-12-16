//! A host-provided store of immutable canonical objects (CAS, RFC D13).
//!
//! A host keeps bytes by address through [`StoreHost`]: in memory, in a
//! directory, in a browser database or at a peer. Its answers are untrusted.
//! [`ContentStore`] verifies every object it reads against the digest, domain
//! and schema of the requested address, so a [`VerifiedObject`] holds only the
//! bytes its address names. Queries, specialization requests and actions name
//! computations rather than content: they have no [`ContentId`], and their
//! results belong in a separate action index.
//!
//! ```compile_fail,E0277
//! use flick_core::ir::identity::{ActionKey, ContentId};
//! fn address(action: ActionKey) -> ContentId {
//!     ContentId::from(action)
//! }
//! ```
use std::error::Error;
use std::fmt;
use std::io;

use super::address::{
    ArtifactHash, BodyHash, CodeHash, EvidenceHash, FactHash, InstanceHash, InterfaceHash,
    LayoutHash, ManifestHash, ProofHash, SemanticRef, SourceHash, TypeHash, domain_name,
};
use super::cbor::{DecodeLimits, FrameError, decode_frame};

/// The address of an immutable object: a typed address of any domain except
/// the keys of computations.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ContentId(SemanticRef);

macro_rules! content {
    ($($name:ident),+) => {$(
        impl From<$name> for ContentId {
            fn from(id: $name) -> Self {
                Self(id.into())
            }
        }
    )+};
}

content!(
    SourceHash,
    TypeHash,
    InterfaceHash,
    BodyHash,
    CodeHash,
    InstanceHash,
    EvidenceHash,
    FactHash,
    ProofHash,
    LayoutHash,
    ArtifactHash,
    ManifestHash
);

impl From<ContentId> for SemanticRef {
    fn from(id: ContentId) -> Self {
        id.0
    }
}

/// The canonical bytes of the object an address names.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VerifiedObject {
    id: ContentId,
    bytes: Vec<u8>,
}

impl VerifiedObject {
    /// Checks that `bytes` are the canonical frame `id` names: their BLAKE3
    /// digest, then the domain and schema of their frame.
    pub fn new(id: ContentId, bytes: Vec<u8>) -> Result<Self, Mismatch> {
        let address = id.0;
        if blake3::hash(&bytes).as_bytes() != address.digest() {
            return Err(Mismatch::Digest);
        }
        let domain = domain_name(address.domain()).expect("an address has a known domain");
        // shortcut: the default limits cap an object at 16 MiB; give the store
        // its own limits once it keeps artifacts.
        let frame = decode_frame(&bytes, domain, address.schema(), DecodeLimits::DEFAULT)
            .map_err(Mismatch::Frame)?;
        if frame.schema != address.schema() {
            return Err(Mismatch::Frame(FrameError::UnknownSchema {
                domain: frame.domain,
                found: frame.schema.into(),
                max_supported: address.schema(),
            }));
        }
        Ok(Self { id, bytes })
    }

    /// The address the bytes were verified against.
    pub fn id(&self) -> ContentId {
        self.id
    }

    /// The framed canonical CBOR `[domain, schema, payload]`.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
}

/// Why bytes are not the object an address names.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Mismatch {
    /// The bytes hash to another digest: they were changed or truncated.
    Digest,
    /// The digest matches, but the bytes are not a canonical frame of the
    /// address's domain and schema.
    Frame(FrameError),
}

impl fmt::Display for Mismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Digest => f.write_str("the bytes do not hash to the requested digest"),
            Self::Frame(error) => write!(f, "the bytes are not the requested object: {error}"),
        }
    }
}

impl Error for Mismatch {}

/// Why a store answered no object or kept none. A caller recomputes in each case.
#[derive(Debug)]
pub enum StoreError {
    /// The host keeps no object of this kind.
    Unsupported,
    /// The host could not read or write.
    Io(io::Error),
    /// The host returned bytes other than the requested object.
    Corrupt(Mismatch),
}

impl From<io::Error> for StoreError {
    fn from(error: io::Error) -> Self {
        if error.kind() == io::ErrorKind::Unsupported {
            Self::Unsupported
        } else {
            Self::Io(error)
        }
    }
}

impl fmt::Display for StoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unsupported => f.write_str("the store keeps no object of this kind"),
            Self::Io(error) => write!(f, "the store failed: {error}"),
            Self::Corrupt(mismatch) => write!(f, "the store is corrupt: {mismatch}"),
        }
    }
}

impl Error for StoreError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Unsupported => None,
            Self::Io(error) => Some(error),
            Self::Corrupt(mismatch) => Some(mismatch),
        }
    }
}

/// Where a host keeps the bytes of objects. It reports a kind it does not
/// keep as [`io::ErrorKind::Unsupported`].
pub trait StoreHost {
    /// Whether the host has bytes for `id`. Another process may evict them
    /// before [`read`](Self::read), so this is only a hint.
    fn contains(&self, id: ContentId) -> io::Result<bool>;
    /// The bytes kept for `id`, or `None`.
    fn read(&self, id: ContentId) -> io::Result<Option<Vec<u8>>>;
    /// Keeps the verified `bytes` of `id` in place of any other bytes kept for
    /// it. Equal objects have equal bytes, so writing them again is harmless.
    fn write(&self, id: ContentId, bytes: &[u8]) -> io::Result<()>;
}

/// Verified access to the objects a host keeps.
#[derive(Debug)]
pub struct ContentStore<H> {
    host: H,
}

impl<H: StoreHost> ContentStore<H> {
    pub const fn new(host: H) -> Self {
        Self { host }
    }

    /// The host behind the store.
    pub const fn host(&self) -> &H {
        &self.host
    }

    /// Whether the host may have the object: a hint, since a later
    /// [`get`](Self::get) can still miss.
    pub fn contains(&self, id: ContentId) -> Result<bool, StoreError> {
        Ok(self.host.contains(id)?)
    }

    /// The object `id` names, `None` if the host has none.
    pub fn get(&self, id: ContentId) -> Result<Option<VerifiedObject>, StoreError> {
        let Some(bytes) = self.host.read(id)? else {
            return Ok(None);
        };
        VerifiedObject::new(id, bytes)
            .map(Some)
            .map_err(StoreError::Corrupt)
    }

    /// Keeps `object` and returns its address, the same for equal content.
    pub fn put(&self, object: &VerifiedObject) -> Result<ContentId, StoreError> {
        self.host.write(object.id, &object.bytes)?;
        Ok(object.id)
    }
}
