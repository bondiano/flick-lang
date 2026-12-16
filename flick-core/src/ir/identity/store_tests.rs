use std::cell::RefCell;
use std::collections::BTreeMap;
use std::io;

use super::cbor::{CborValue, FrameError, encode_frame};
use super::{
    ContentId, ContentStore, InterfaceHash, Mismatch, StoreError, StoreHost, TypeHash,
    VerifiedObject,
};

/// The smallest host: owned bytes in memory, with no file, socket or database.
#[derive(Default)]
struct Memory(RefCell<BTreeMap<ContentId, Vec<u8>>>);

impl StoreHost for Memory {
    fn contains(&self, id: ContentId) -> io::Result<bool> {
        Ok(self.0.borrow().contains_key(&id))
    }

    fn read(&self, id: ContentId) -> io::Result<Option<Vec<u8>>> {
        Ok(self.0.borrow().get(&id).cloned())
    }

    fn write(&self, id: ContentId, bytes: &[u8]) -> io::Result<()> {
        self.0.borrow_mut().insert(id, bytes.to_vec());
        Ok(())
    }
}

/// A host whose every operation fails with one error kind.
struct Failing(io::ErrorKind);

impl StoreHost for Failing {
    fn contains(&self, _: ContentId) -> io::Result<bool> {
        Err(self.0.into())
    }

    fn read(&self, _: ContentId) -> io::Result<Option<Vec<u8>>> {
        Err(self.0.into())
    }

    fn write(&self, _: ContentId, _: &[u8]) -> io::Result<()> {
        Err(self.0.into())
    }
}

fn type_frame(schema: u8, payload: &[u8]) -> Vec<u8> {
    encode_frame(
        TypeHash::DOMAIN,
        schema,
        &CborValue::Bytes(payload.to_vec()),
    )
    .expect("a frame")
}

/// A canonical type object, addressed by the typed producer's own hash.
fn type_object(payload: &[u8]) -> VerifiedObject {
    let id = TypeHash::from_payload(payload).into();
    VerifiedObject::new(id, type_frame(TypeHash::SCHEMA, payload)).expect("canonical bytes")
}

/// The v1 wire address of domain `tag` with the digest of `bytes`.
fn wire(tag: u8, bytes: &[u8]) -> [u8; 36] {
    let mut wire = [0; 36];
    wire[..4].copy_from_slice(&[1, 1, tag, 1]);
    wire[4..].copy_from_slice(blake3::hash(bytes).as_bytes());
    wire
}

fn interface_id(bytes: &[u8]) -> ContentId {
    let wire = wire(InterfaceHash::DOMAIN_TAG, bytes);
    InterfaceHash::from_wire(&wire)
        .expect("an interface address")
        .into()
}

fn type_id(bytes: &[u8]) -> ContentId {
    let wire = wire(TypeHash::DOMAIN_TAG, bytes);
    TypeHash::from_wire(&wire).expect("a type address").into()
}

/// What every host must answer through a `ContentStore`, whatever keeps its bytes.
fn conformance(store: &ContentStore<impl StoreHost>) {
    let object = type_object(b"conformance");
    let id = object.id();
    assert!(
        matches!(store.get(id), Ok(None)),
        "an unknown object is a miss"
    );
    assert_eq!(store.put(&object).ok(), Some(id));
    let again = type_object(b"conformance");
    assert_eq!(
        store.put(&again).ok(),
        Some(id),
        "equal content keeps its id"
    );
    assert!(matches!(store.contains(id), Ok(true)));
    assert_eq!(store.get(id).ok().flatten(), Some(object.clone()));
    let other = type_object(b"other");
    assert_eq!(store.put(&other).ok(), Some(other.id()));
    assert_eq!(store.get(id).ok().flatten(), Some(object.clone()));
    assert_eq!(store.get(other.id()).ok().flatten(), Some(other));
    let kind = interface_id(object.bytes());
    assert!(
        !matches!(store.get(kind), Ok(Some(_))),
        "a digest of another kind never verifies"
    );
}

#[test]
fn a_memory_host_meets_the_conformance_cases() {
    conformance(&ContentStore::new(Memory::default()));
}

#[test]
fn verified_objects_carry_the_bytes_their_address_names() {
    let object = type_object(b"payload");
    let bytes = object.bytes().to_vec();
    let id = object.id();
    let mut flipped = bytes.clone();
    *flipped.last_mut().expect("a payload byte") ^= 1;
    assert_eq!(VerifiedObject::new(id, flipped), Err(Mismatch::Digest));
    let truncated = bytes[..bytes.len() - 1].to_vec();
    assert_eq!(VerifiedObject::new(id, truncated), Err(Mismatch::Digest));
    // the digest of these bytes, but under the interface domain
    let kind = VerifiedObject::new(interface_id(&bytes), bytes.clone());
    assert!(matches!(
        kind,
        Err(Mismatch::Frame(FrameError::UnknownDomain { .. }))
    ));
    // the type domain and the digest of these bytes, but frame schema 2
    let version = type_frame(2, b"payload");
    let schema = VerifiedObject::new(type_id(&version), version);
    assert!(matches!(
        schema,
        Err(Mismatch::Frame(FrameError::UnknownSchema { found: 2, .. }))
    ));
    let garbage = b"not cbor".to_vec();
    let malformed = VerifiedObject::new(type_id(&garbage), garbage);
    assert!(matches!(
        malformed,
        Err(Mismatch::Frame(FrameError::Cbor(_)))
    ));
}

#[test]
fn a_host_returning_other_bytes_is_corrupt_not_verified() {
    let store = ContentStore::new(Memory::default());
    let object = type_object(b"kept");
    let id = object.id();
    let mut flipped = object.bytes().to_vec();
    flipped[4] ^= 1;
    store.host().0.borrow_mut().insert(id, flipped);
    assert!(matches!(
        store.get(id),
        Err(StoreError::Corrupt(Mismatch::Digest))
    ));
    assert_eq!(
        store.put(&object).ok(),
        Some(id),
        "a put replaces bad bytes"
    );
    assert_eq!(store.get(id).ok().flatten(), Some(object.clone()));
    let kind = interface_id(object.bytes());
    store
        .host()
        .0
        .borrow_mut()
        .insert(kind, object.bytes().to_vec());
    assert!(matches!(
        store.get(kind),
        Err(StoreError::Corrupt(Mismatch::Frame(
            FrameError::UnknownDomain { .. }
        )))
    ));
}

#[test]
fn eviction_between_contains_and_get_is_a_miss() {
    let store = ContentStore::new(Memory::default());
    let object = type_object(b"evicted");
    let id = store.put(&object).expect("kept");
    assert!(matches!(store.contains(id), Ok(true)));
    store.host().0.borrow_mut().remove(&id);
    assert!(matches!(store.get(id), Ok(None)));
}

#[test]
fn host_failures_keep_their_class() {
    let object = type_object(b"refused");
    let refusing = ContentStore::new(Failing(io::ErrorKind::Unsupported));
    assert!(matches!(
        refusing.contains(object.id()),
        Err(StoreError::Unsupported)
    ));
    assert!(matches!(
        refusing.get(object.id()),
        Err(StoreError::Unsupported)
    ));
    assert!(matches!(
        refusing.put(&object),
        Err(StoreError::Unsupported)
    ));
    let broken = ContentStore::new(Failing(io::ErrorKind::PermissionDenied));
    let error = broken.get(object.id()).expect_err("a failed read");
    assert!(matches!(&error, StoreError::Io(io) if io.kind() == io::ErrorKind::PermissionDenied));
    assert!(matches!(broken.put(&object), Err(StoreError::Io(_))));
}

/// The interface reaches storage only through its host.
#[test]
fn the_store_source_names_no_file_socket_or_process() {
    let source = include_str!("store.rs");
    for io in ["std::fs", "std::net", "std::process"] {
        assert!(!source.contains(io), "store.rs names {io}");
    }
}

/// Closed code groups and local bodies of a compiled module are stored and
/// read back as the canonical objects their producers addressed.
#[cfg(feature = "native-project")]
#[test]
fn compiled_code_round_trips_through_a_host() {
    use std::slice;

    use super::{CodeGroup, DecodeLimits, canonical_body, visit_code_groups};
    use crate::ir::tests::lower_text;

    let module = lower_text(
        "Calls",
        "module Calls exposing (even, odd)\n\
         rec {\n\
         even : Int -> Bool\n\
         let even n = if n == 0 then true else odd (n - 1)\n\
         odd : Int -> Bool\n\
         let odd n = if n == 0 then false else even (n - 1)\n\
         }\n",
    )
    .expect("a checked module");
    let origins = BTreeMap::from([
        ("Prelude".to_owned(), "std".to_owned()),
        ("Calls".to_owned(), "workspace:calls".to_owned()),
    ]);
    let store = ContentStore::new(Memory::default());
    let mut groups = Vec::new();
    let refs = visit_code_groups(slice::from_ref(&module), &origins, |hash, bytes| {
        let object = VerifiedObject::new(hash.into(), bytes.to_vec()).expect("a canonical group");
        assert_eq!(store.put(&object).ok(), Some(hash.into()));
        groups.push(hash);
    });
    assert_eq!(groups.len(), 1, "even and odd form one group");
    assert!(refs.values().all(|code| code.group == groups[0]));
    let group = store
        .get(groups[0].into())
        .expect("a read")
        .expect("a group");
    CodeGroup::decode(group.bytes(), DecodeLimits::DEFAULT).expect("a decodable group");
    for body in module
        .items
        .iter()
        .filter_map(|item| canonical_body(item, &origins))
    {
        let object = VerifiedObject::new(body.hash().into(), body.bytes().to_vec());
        let id = store.put(&object.expect("a canonical body")).expect("kept");
        let read = store.get(id).expect("a read").expect("a body");
        assert_eq!(read.bytes(), body.bytes());
    }
}
