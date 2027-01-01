use std::io;
use std::iter;

use super::cbor::{CborError, CborValue, FrameError, LimitKind, encode_canonical};
use super::store::VERIFY;
use super::store_conformance::{conformance, interface_id, type_frame, type_id, type_object, wire};
use super::{
    BodyHash, ContentId, ContentStore, MemoryHost, Mismatch, StoreError, StoreHost, VerifiedObject,
};

/// A host whose object is evicted between `contains` and `read`.
struct Evicting;

impl StoreHost for Evicting {
    fn contains(&self, _: ContentId) -> io::Result<bool> {
        Ok(true)
    }

    fn read(&self, _: ContentId) -> io::Result<Option<Vec<u8>>> {
        Ok(None)
    }

    fn write(&self, _: ContentId, _: &[u8]) -> io::Result<()> {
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

#[test]
fn a_memory_host_meets_the_conformance_cases() {
    conformance(MemoryHost::default);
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
fn a_payload_object_is_verified_like_any_other() {
    let object = type_object(b"payload");
    let id = object.id();
    assert_eq!(object.payload(), Some(&b"payload"[..]));
    assert_eq!(object.clone().into_payload(), Some(b"payload".to_vec()));
    assert_eq!(VerifiedObject::from_payload(id, b"payload"), Ok(object));
    assert_eq!(
        VerifiedObject::from_payload(id, b"other"),
        Err(Mismatch::Digest)
    );
    // a body's address is the digest of its own structured frame
    let body = BodyHash::from_wire(&wire(BodyHash::DOMAIN_TAG, b"payload")).expect("an address");
    assert_eq!(
        VerifiedObject::from_payload(body.into(), b"payload"),
        Err(Mismatch::Digest)
    );
}

/// A frame of the body domain `depth` arrays deep, itself one of them, and
/// its address.
fn nested_body(depth: usize) -> (ContentId, Vec<u8>) {
    let mut bytes = encode_canonical(&CborValue::Array(vec![
        CborValue::from(BodyHash::DOMAIN),
        CborValue::Unsigned(1),
        CborValue::Unsigned(0),
    ]));
    // the payload 0, inside arrays of one item
    bytes.pop();
    bytes.extend(iter::repeat_n(0x81, depth - 1));
    bytes.push(0);
    let wire = wire(BodyHash::DOMAIN_TAG, &bytes);
    let id = BodyHash::from_wire(&wire).expect("a body address").into();
    (id, bytes)
}

#[test]
fn objects_as_deep_as_the_store_ceiling_verify() {
    let store = ContentStore::new(MemoryHost::default());
    let (id, bytes) = nested_body(VERIFY.max_depth);
    let object = VerifiedObject::new(id, bytes).expect("a body at the ceiling");
    assert_eq!(store.put(&object).ok(), Some(id));
    assert_eq!(store.get(id).ok().flatten(), Some(object));
    let (id, bytes) = nested_body(VERIFY.max_depth + 1);
    store.host().write(id, &bytes).expect("a write");
    assert!(matches!(
        store.get(id),
        Err(StoreError::Corrupt(Mismatch::Frame(FrameError::Cbor(
            CborError::LimitExceeded(LimitKind::Depth { .. })
        ))))
    ));
}

#[test]
fn eviction_between_contains_and_get_is_a_miss() {
    let store = ContentStore::new(Evicting);
    let id = type_object(b"evicted").id();
    assert!(matches!(store.contains(id), Ok(true)));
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
    use std::collections::BTreeMap;
    use std::slice;

    use super::{CodeGroup, DecodeLimits, canonical_body, visit_code_groups};
    use crate::ir::tests::lower_text;

    let module = lower_text(
        "Calls",
        "module Calls exposing (even, odd)\n\
         even : Int -> Bool\n\
         let even n = if n == 0 then true else odd (n - 1)\n\
         odd : Int -> Bool\n\
         let odd n = if n == 0 then false else even (n - 1)\n",
    )
    .expect("a checked module");
    let origins = BTreeMap::from([
        ("Prelude".to_owned(), "std".to_owned()),
        ("Calls".to_owned(), "workspace:calls".to_owned()),
    ]);
    let store = ContentStore::new(MemoryHost::default());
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

/// A compiled body deeper than the default decode limits, as some of the
/// std's are, is kept and read back.
#[cfg(feature = "native-project")]
#[test]
fn a_deeply_nested_body_round_trips() {
    use std::collections::BTreeMap;
    use std::fmt::Write;

    use super::{DecodeLimits, canonical_body, decode_frame};
    use crate::ir::tests::lower_text;

    let mut source = String::from("module Deep exposing (deep)\ndeep : Int -> Int\nlet deep n = ");
    for k in 0..48 {
        write!(source, "if n == {k} then {k} else ").expect("a string");
    }
    source.push_str("48\n");
    let module = lower_text("Deep", &source).expect("a checked module");
    let origins = BTreeMap::from([
        ("Prelude".to_owned(), "std".to_owned()),
        ("Deep".to_owned(), "workspace:deep".to_owned()),
    ]);
    let body = module
        .items
        .iter()
        .find_map(|item| canonical_body(item, &origins))
        .expect("a body");
    let default = decode_frame(body.bytes(), BodyHash::DOMAIN, 1, DecodeLimits::DEFAULT);
    assert!(
        matches!(
            default,
            Err(FrameError::Cbor(CborError::LimitExceeded(
                LimitKind::Depth { .. }
            )))
        ),
        "the body is deeper than the default limits"
    );
    let object = VerifiedObject::new(body.hash().into(), body.bytes().to_vec());
    let store = ContentStore::new(MemoryHost::default());
    let id = store.put(&object.expect("a canonical body")).expect("kept");
    assert_eq!(
        store
            .get(id)
            .ok()
            .flatten()
            .map(|read| read.bytes().to_vec()),
        Some(body.bytes().to_vec())
    );
}
