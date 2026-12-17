//! Canonical bytes, publication and source lookup.

use super::{SHOP, publish, shop};
use crate::iface::Namespace;
use crate::ir::identity::{
    CborValue, ContentId, DecodeLimits, InitStep, ManifestError, ManifestExport, ModuleManifest,
    Resource, VerifiedObject, decode_canonical, decode_frame, encode_canonical,
};

/// The payload of an object whose domain hashes its producer's octets.
fn payload(object: &VerifiedObject, domain: &str) -> Vec<u8> {
    let frame = decode_frame(object.bytes(), domain, 1, DecodeLimits::DEFAULT).expect("a frame");
    frame.payload.as_bytes().expect("a byte payload").to_vec()
}

#[test]
fn a_manifest_round_trips_through_its_bytes_and_the_store() {
    let build = shop(SHOP).expect("a manifest");
    let manifest = &build.manifest;
    let bytes = manifest.encode().expect("canonical bytes");
    let decoded = ModuleManifest::decode(&bytes, DecodeLimits::DEFAULT).expect("a manifest");
    assert_eq!(&decoded, manifest);
    assert_eq!(decoded.encode().expect("canonical bytes"), bytes);

    let store = publish(&build);
    let id = ContentId::from(manifest.hash().expect("an address"));
    let object = store.get(id).expect("a read").expect("the manifest");
    assert_eq!(payload(&object, "flick:manifest:v1"), bytes);
    let read = ModuleManifest::from_object(&object, DecodeLimits::DEFAULT).expect("a manifest");
    assert_eq!(&read, manifest);
}

#[test]
fn source_names_resolve_to_their_typed_objects() {
    let build = shop(SHOP).expect("a manifest");
    let manifest = &build.manifest;
    let store = publish(&build);
    let get = |id: ContentId| store.get(id).expect("a read").expect("a published object");

    let Some(ManifestExport::Entity {
        def_id, interface, ..
    }) = manifest.export(Namespace::Value, "answer")
    else {
        panic!("`answer` is an exported entity");
    };
    let answer = manifest
        .lookup(Namespace::Value, "answer")
        .expect("a declaration");
    assert_eq!((def_id, *interface), (&answer.def_id, answer.interface));
    let body = get(answer.body.expect("a value has a body").into());
    decode_frame(body.bytes(), "flick:body:v1", 1, DecodeLimits::DEFAULT).expect("a body");
    let contract = payload(&get(answer.interface.into()), "flick:interface:v1");
    decode_frame(&contract, "flick:interface:v1", 1, DecodeLimits::DEFAULT).expect("a contract");

    assert!(manifest.export(Namespace::Value, "step").is_none());
    let step = manifest
        .lookup(Namespace::Value, "step")
        .expect("a private value");
    assert_ne!(step.body, answer.body);
    get(step.body.expect("a body").into());

    let [instance] = &manifest.instances[..] else {
        panic!("one instance");
    };
    assert_eq!(instance.id.name, "Describe Price");
    assert_eq!(manifest.instance(&instance.id), Some(instance));
    let implementation = payload(&get(instance.implementation.into()), "flick:instance:v1");
    assert!(!implementation.is_empty());

    let [Resource::Preamble(code)] = manifest.resources[..] else {
        panic!("one preamble");
    };
    assert_eq!(
        payload(&get(code.into()), "flick:artifact:v1"),
        b"const shop = 1;"
    );

    let Some(ManifestExport::Entity { def_id: price, .. }) =
        manifest.export(Namespace::Type, "Price")
    else {
        panic!("`Price` is re-exported");
    };
    assert_eq!(price.entity().module, "Fixture.Base");
    assert!(manifest.lookup(Namespace::Type, "Price").is_none());
    assert!(manifest.exports.iter().any(|export| matches!(
        export,
        ManifestExport::Module { path, .. } if path == "Fixture.Base"
    )));
    let total = manifest.lookup(Namespace::Value, "total").expect("total");
    assert!(manifest.exports.iter().any(|export| matches!(
        export,
        ManifestExport::Host { name, def_id } if name == "shopTotal" && *def_id == total.def_id
    )));
}

#[test]
fn initialization_follows_the_lowered_items() {
    let build = shop(SHOP).expect("a manifest");
    let steps: Vec<String> = build
        .manifest
        .initialization
        .iter()
        .map(|step| match step {
            InitStep::Value(id) => id.entity().name.clone(),
            InitStep::Instance(id) => id.name.clone(),
            InitStep::Scope(bindings) => format!("scope {}", bindings.join(" ")),
        })
        .collect();
    assert_eq!(
        steps,
        ["answer", "step", "total", "Describe Price", "Inner$inner"]
    );

    let mut scoped = build.manifest.clone();
    scoped
        .initialization
        .push(InitStep::Scope(vec!["answer".into(), "step".into()]));
    let bytes = scoped.encode().expect("canonical bytes");
    assert_eq!(
        ModuleManifest::decode(&bytes, DecodeLimits::DEFAULT).expect("a manifest"),
        scoped
    );
    assert_ne!(
        scoped.semantic_hash().ok(),
        build.manifest.semantic_hash().ok()
    );
}

#[test]
fn decoding_rejects_unsorted_tables_and_unknown_shapes() {
    let build = shop(SHOP).expect("a manifest");
    let bytes = build.manifest.encode().expect("canonical bytes");
    let edit = |change: &dyn Fn(&mut Vec<CborValue>)| {
        let mut frame = decode_canonical(&bytes, DecodeLimits::DEFAULT).expect("CBOR");
        let CborValue::Array(parts) = &mut frame else {
            panic!("a frame");
        };
        let CborValue::Array(payload) = &mut parts[2] else {
            panic!("a payload");
        };
        change(payload);
        ModuleManifest::decode(&encode_canonical(&frame), DecodeLimits::DEFAULT)
    };
    let reverse = |field: usize| {
        move |payload: &mut Vec<CborValue>| {
            let CborValue::Array(entries) = &mut payload[field] else {
                panic!("a table");
            };
            entries.reverse();
        }
    };
    assert!(matches!(
        edit(&reverse(2)),
        Err(ManifestError::NonCanonicalOrder("exports"))
    ));
    assert!(matches!(
        edit(&reverse(3)),
        Err(ManifestError::NonCanonicalOrder("declarations"))
    ));
    assert!(matches!(
        edit(&|payload| {
            payload.pop();
        }),
        Err(ManifestError::InvalidStructure(_))
    ));
    assert!(matches!(
        edit(
            &|payload| payload[6] = CborValue::Array(vec![CborValue::Array(vec![
                CborValue::Unsigned(9),
                CborValue::Null,
            ])])
        ),
        Err(ManifestError::InvalidStructure(_))
    ));

    let mut unsorted = build.manifest.clone();
    unsorted.declarations.reverse();
    assert!(matches!(
        unsorted.encode(),
        Err(ManifestError::NonCanonicalOrder("declarations"))
    ));
}
