//! The cases every store host passes, whatever keeps its bytes. The test of a
//! host calls [`conformance`] with a constructor of empty hosts.

use super::cbor::{CborValue, FrameError, encode_frame};
use super::{
    ContentId, ContentStore, InterfaceHash, Mismatch, StoreError, StoreHost, TypeHash,
    VerifiedObject,
};

pub(crate) fn type_frame(schema: u8, payload: &[u8]) -> Vec<u8> {
    encode_frame(
        TypeHash::DOMAIN,
        schema,
        &CborValue::Bytes(payload.to_vec()),
    )
    .expect("a frame")
}

/// A canonical type object, addressed by the typed producer's own hash.
pub(crate) fn type_object(payload: &[u8]) -> VerifiedObject {
    let id = TypeHash::from_payload(payload).into();
    VerifiedObject::new(id, type_frame(TypeHash::SCHEMA, payload)).expect("canonical bytes")
}

/// The v1 wire address of domain `tag` with the digest of `bytes`.
pub(crate) fn wire(tag: u8, bytes: &[u8]) -> [u8; 36] {
    let mut wire = [0; 36];
    wire[..4].copy_from_slice(&[1, 1, tag, 1]);
    wire[4..].copy_from_slice(blake3::hash(bytes).as_bytes());
    wire
}

pub(crate) fn interface_id(bytes: &[u8]) -> ContentId {
    let wire = wire(InterfaceHash::DOMAIN_TAG, bytes);
    InterfaceHash::from_wire(&wire)
        .expect("an interface address")
        .into()
}

pub(crate) fn type_id(bytes: &[u8]) -> ContentId {
    let wire = wire(TypeHash::DOMAIN_TAG, bytes);
    TypeHash::from_wire(&wire).expect("a type address").into()
}

/// What a store answers over a host from `new`, which keeps objects of every
/// kind: misses, one object per content, the host's own copies, verification
/// of what it returns, and no state shared between two hosts.
pub(crate) fn conformance<H: StoreHost>(new: impl Fn() -> H) {
    let store = ContentStore::new(new());
    let object = type_object(b"conformance");
    let id = object.id();
    assert!(matches!(store.contains(id), Ok(false)));
    assert!(
        matches!(store.get(id), Ok(None)),
        "an unknown object is a miss"
    );

    assert_eq!(store.put(&object).ok(), Some(id));
    let again = type_object(b"conformance");
    assert_eq!(
        store.put(&again).ok(),
        Some(id),
        "equal content from another buffer keeps its id"
    );
    assert!(matches!(store.contains(id), Ok(true)));
    let read = store.get(id).ok().flatten();
    assert_eq!(read, Some(object.clone()));
    assert_eq!(store.get(id).ok().flatten(), read, "a read again is equal");

    let other = type_object(b"other");
    assert!(matches!(store.get(other.id()), Ok(None)));
    assert_eq!(
        store.get(id).ok().flatten(),
        Some(object.clone()),
        "a miss keeps the objects kept"
    );
    assert_eq!(store.put(&other).ok(), Some(other.id()));
    assert_eq!(store.get(other.id()).ok().flatten(), Some(other));
    assert_eq!(store.get(id).ok().flatten(), Some(object.clone()));

    let copied = type_object(b"copied");
    let mut buffer = copied.bytes().to_vec();
    store.host().write(copied.id(), &buffer).expect("a write");
    buffer.fill(0);
    assert_eq!(
        store.get(copied.id()).ok().flatten(),
        Some(copied),
        "the host keeps its own copy"
    );

    // the right digest, but bytes of another kind or version
    let kind = interface_id(object.bytes());
    store.host().write(kind, object.bytes()).expect("a write");
    assert!(matches!(
        store.get(kind),
        Err(StoreError::Corrupt(Mismatch::Frame(
            FrameError::UnknownDomain { .. }
        )))
    ));
    assert!(
        matches!(store.get(kind), Ok(None)),
        "a read sets bad bytes aside"
    );
    let version = type_frame(2, b"conformance");
    let versioned = type_id(&version);
    store.host().write(versioned, &version).expect("a write");
    assert!(matches!(
        store.get(versioned),
        Err(StoreError::Corrupt(Mismatch::Frame(
            FrameError::UnknownSchema { found: 2, .. }
        )))
    ));
    assert!(matches!(store.get(versioned), Ok(None)));

    let mut flipped = object.bytes().to_vec();
    flipped[4] ^= 1;
    store.host().write(id, &flipped).expect("a write");
    assert!(matches!(
        store.get(id),
        Err(StoreError::Corrupt(Mismatch::Digest))
    ));
    assert!(matches!(store.get(id), Ok(None)));
    assert_eq!(
        store.put(&object).ok(),
        Some(id),
        "a put keeps the object again"
    );
    assert_eq!(store.get(id).ok().flatten(), Some(object.clone()));

    let apart = ContentStore::new(new());
    assert!(
        matches!(apart.get(id), Ok(None)),
        "another host shares nothing"
    );
    let own = type_object(b"apart");
    assert_eq!(apart.put(&own).ok(), Some(own.id()));
    assert!(matches!(store.get(own.id()), Ok(None)));
    assert_eq!(store.get(id).ok().flatten(), Some(object));
}
