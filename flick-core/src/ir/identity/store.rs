//! A host-provided store of immutable canonical objects (CAS, RFC D13).
//!
//! A host keeps bytes by address through [`StoreHost`]: in memory, in a
//! directory, in a browser database or at a peer. Its answers are untrusted.
//! [`MemoryHost`] is the reference host, which the browser and tests use.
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
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::error::Error;
use std::fmt;
use std::io;

use tracing::debug;

#[cfg(feature = "native-project")]
use super::action::MemoryActions;
use super::address::{
    ActionKey, AddressError, ArtifactHash, BodyHash, CodeHash, EvidenceHash, FactHash,
    InstanceHash, InterfaceHash, LayoutHash, ManifestHash, ProofHash, QueryKey, SemanticRef,
    SourceHash, SpecializationKey, TypeHash, domain_kind, domain_name,
};
use super::cbor::{CborValue, DecodeLimits, FrameError, byte_payload, encode_frame, verify_frame};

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

impl ContentId {
    /// The address `wire` names, checked before it can name a place in a
    /// store: a malformed address and the key of a computation are refused.
    pub fn from_wire(wire: &[u8]) -> Result<Self, AddressError> {
        let address = SemanticRef::from_wire(wire)?;
        if computation(address.domain()) {
            return Err(AddressError::UnknownDomain(address.domain()));
        }
        Ok(Self(address))
    }

    /// The kind of object the address names, such as `interface`.
    pub fn kind(self) -> &'static str {
        domain_kind(self.0.domain()).expect("an address has a known domain")
    }

    /// Whether `kind` names a kind of object, as [`kind`](Self::kind) does.
    pub fn is_kind(kind: &str) -> bool {
        (0..=u8::MAX).any(|tag| !computation(tag) && domain_kind(tag) == Some(kind))
    }
}

/// Whether the domain `tag` names computations rather than content.
const fn computation(tag: u8) -> bool {
    matches!(
        tag,
        SpecializationKey::DOMAIN_TAG | QueryKey::DOMAIN_TAG | ActionKey::DOMAIN_TAG
    )
}

impl From<ContentId> for SemanticRef {
    fn from(id: ContentId) -> Self {
        id.0
    }
}

/// The ceilings of a verifying read, which walks the frame without building
/// its values. The default depth of 64 is shallower than real bodies (the
/// std's reach 86).
// shortcut: an object deeper than 1024 levels, of more than 1,000,000 items or
// larger than 16 MiB reads as corrupt and is recomputed; raise the ceilings
// once a producer needs more.
pub(super) const VERIFY: DecodeLimits = DecodeLimits {
    max_depth: 1024,
    ..DecodeLimits::DEFAULT
};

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
        verify(id, &bytes)?;
        Ok(Self { id, bytes })
    }

    /// The object of a domain whose producer hashes its canonical octets:
    /// every domain except bodies and code groups.
    pub fn from_payload(id: ContentId, payload: &[u8]) -> Result<Self, Mismatch> {
        let address = id.0;
        let domain = domain_name(address.domain()).expect("an address has a known domain");
        let bytes = encode_frame(
            domain,
            address.schema(),
            &CborValue::Bytes(payload.to_vec()),
        )
        .expect("a known domain and schema frame");
        Self::new(id, bytes)
    }

    /// The address the bytes were verified against.
    pub fn id(&self) -> ContentId {
        self.id
    }

    /// The framed canonical CBOR `[domain, schema, payload]`.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// The octets a [`from_payload`](Self::from_payload) object wraps, or
    /// `None` for an object whose payload is not a byte string.
    #[must_use]
    pub fn payload(&self) -> Option<&[u8]> {
        byte_payload(&self.bytes)
    }

    /// [`payload`](Self::payload) in the memory of the object.
    #[must_use]
    pub fn into_payload(mut self) -> Option<Vec<u8>> {
        let start = self.bytes.len() - self.payload()?.len();
        self.bytes.drain(..start);
        Some(self.bytes)
    }
}

/// Checks that `bytes` are the canonical frame `id` names.
pub(super) fn verify(id: ContentId, bytes: &[u8]) -> Result<(), Mismatch> {
    let address = id.0;
    if blake3::hash(bytes).as_bytes() != address.digest() {
        return Err(Mismatch::Digest);
    }
    let domain = domain_name(address.domain()).expect("an address has a known domain");
    // The domain string names its schema version; the frame's schema
    // field is also bounded by it.
    verify_frame(bytes, domain, address.schema(), VERIFY).map_err(Mismatch::Frame)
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
    /// Sets aside the bytes kept for `id` while they are still `bad`, bytes
    /// a read found to be no object, so later reads miss until a put keeps
    /// the object again. Another process may have replaced them since the
    /// read; its bytes stay. A host that cannot leaves the bytes where they
    /// are: they read as a miss either way.
    fn quarantine(&self, id: ContentId, bad: &[u8]) -> io::Result<()> {
        let _ = (id, bad);
        Err(io::ErrorKind::Unsupported.into())
    }
}

/// The reference host: the bytes of each object, owned and immutable, in
/// memory for as long as the host lives. Two hosts share no objects.
#[derive(Debug, Default)]
pub struct MemoryHost {
    objects: RefCell<BTreeMap<ContentId, Box<[u8]>>>,
    /// The record of each action, kept apart from the objects.
    #[cfg(feature = "native-project")]
    pub(super) actions: MemoryActions,
}

impl StoreHost for MemoryHost {
    fn contains(&self, id: ContentId) -> io::Result<bool> {
        Ok(self.objects.borrow().contains_key(&id))
    }

    fn read(&self, id: ContentId) -> io::Result<Option<Vec<u8>>> {
        Ok(self.objects.borrow().get(&id).map(|bytes| bytes.to_vec()))
    }

    fn write(&self, id: ContentId, bytes: &[u8]) -> io::Result<()> {
        let mut objects = self.objects.borrow_mut();
        // equal bytes are the object already kept: keep its copy
        if objects.get(&id).is_none_or(|kept| **kept != *bytes) {
            objects.insert(id, bytes.into());
        }
        Ok(())
    }

    /// Drops the bad bytes; memory keeps nothing to inspect.
    fn quarantine(&self, id: ContentId, bad: &[u8]) -> io::Result<()> {
        let mut objects = self.objects.borrow_mut();
        if objects.get(&id).is_some_and(|kept| **kept == *bad) {
            objects.remove(&id);
        }
        Ok(())
    }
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

    /// The object `id` names, `None` if the host has none. Bytes that are
    /// not the object are set aside, so the next read misses.
    pub fn get(&self, id: ContentId) -> Result<Option<VerifiedObject>, StoreError> {
        let Some(bytes) = self.host.read(id)? else {
            return Ok(None);
        };
        if let Err(mismatch) = verify(id, &bytes) {
            let kept = match self.host.quarantine(id, &bytes) {
                Ok(()) => "set aside".to_owned(),
                Err(error) => format!("left in place: {error}"),
            };
            debug!(rejected = %format_args!("store object {}: {mismatch}; {kept}", id.0));
            return Err(StoreError::Corrupt(mismatch));
        }
        Ok(Some(VerifiedObject { id, bytes }))
    }

    /// Keeps `object` and returns its address, the same for equal content.
    pub fn put(&self, object: &VerifiedObject) -> Result<ContentId, StoreError> {
        self.host.write(object.id, &object.bytes)?;
        Ok(object.id)
    }
}
