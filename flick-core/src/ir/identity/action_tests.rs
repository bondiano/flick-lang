//! The action cache over each host: complete results or misses.

mod atomic;
mod compilation;
mod directory;
mod interrupted;
mod keys;
mod leases;

use std::collections::BTreeMap;

pub(super) use leases::lone_collector;

use super::action::codec::encode_record;
use super::manifest::ManifestError;
use super::package_tests::codec::sample;
use super::vectors::hex;
use super::{
    ActionError, ActionHost, ActionKey, ActionPart, ActionResult, ArtifactHash, ContentId,
    ContentStore, DecodeLimits, FrameError, ManifestHash, MemoryHost, Mismatch, SemanticRef,
    StoreError, StoreHost, VerifiedObject,
};

/// An artifact object holding `bytes`.
pub(super) fn artifact(bytes: &[u8]) -> VerifiedObject {
    let id = ContentId::from(ArtifactHash::from_payload(bytes));
    VerifiedObject::from_payload(id, bytes).expect("an artifact")
}

/// Named artifact outputs.
pub(super) fn outputs(files: &[(&str, &[u8])]) -> BTreeMap<String, VerifiedObject> {
    (files.iter())
        .map(|(name, bytes)| ((*name).to_owned(), artifact(bytes)))
        .collect()
}

/// A key that stands for the computation `label`.
pub(super) fn action(label: &str) -> ActionKey {
    ActionKey::from_payload(label.as_bytes())
}

/// The bytes of every output of a hit, by name.
pub(super) fn bytes(outputs: &BTreeMap<String, VerifiedObject>) -> BTreeMap<String, Vec<u8>> {
    (outputs.iter())
        .map(|(name, object)| (name.clone(), object.bytes().to_vec()))
        .collect()
}

/// What every host answers, over hosts from `new`: misses, complete
/// results, shared outputs with separate records, replacement, and misses
/// for every record or result that is not complete.
pub(super) fn conformance<H: StoreHost + ActionHost>(new: impl Fn() -> H) {
    answers(&ContentStore::new(new()));
    refuses_records(&ContentStore::new(new()));
    refuses_partial_results(&ContentStore::new(new()));
}

/// Misses, complete results, shared outputs and replacement.
fn answers<H: StoreHost + ActionHost>(store: &ContentStore<H>) {
    let (build, test) = (action("build"), action("test"));
    assert!(matches!(
        store.resolve_action(build),
        Err(ActionError::Unrecorded)
    ));

    let files = outputs(&[("app.js", b"main()"), ("app.js.map", b"{}")]);
    let manifest = store.publish_action(build, &files).expect("published");
    let result = ActionResult {
        outputs: files.iter().map(|(n, o)| (n.clone(), o.id())).collect(),
    };
    assert_eq!(result.hash().ok(), Some(manifest));
    let hit = store.resolve_action(build).expect("a hit");
    assert_eq!((hit.manifest, &hit.outputs), (manifest, &files));

    // another action with the same outputs shares the manifest and keeps its own record
    assert_eq!(store.publish_action(test, &files).ok(), Some(manifest));
    assert!(store.host().read_action(build).ok().flatten().is_some());
    assert!(store.resolve_action(test).is_ok());

    // the last complete publication answers
    let rebuilt = outputs(&[("app.js", b"main(1)")]);
    let replaced = store.publish_action(build, &rebuilt).expect("published");
    assert_ne!(replaced, manifest);
    assert_eq!(store.resolve_action(build).expect("a hit").outputs, rebuilt);
    assert_eq!(store.resolve_action(test).expect("a hit").outputs, files);
}

/// Records of another action, of no shape, of a missing manifest or of
/// another kind of manifest.
fn refuses_records<H: StoreHost + ActionHost>(store: &ContentStore<H>) {
    let (build, test) = (action("build"), action("test"));
    let files = outputs(&[("app.js", b"main()"), ("app.js.map", b"{}")]);
    // a record kept under another action's key does not answer for it
    store.publish_action(build, &files).expect("published");
    let record = store
        .host()
        .read_action(build)
        .ok()
        .flatten()
        .expect("a record");
    store.host().write_action(test, &record).expect("written");
    assert!(matches!(
        store.resolve_action(test),
        Err(ActionError::Invalid(
            ActionPart::Record,
            ManifestError::InvalidStructure(_)
        ))
    ));
    store.host().write_action(test, b"\x00").expect("written");
    assert!(matches!(
        store.resolve_action(test),
        Err(ActionError::Invalid(
            ActionPart::Record,
            ManifestError::Frame(_)
        ))
    ));

    // a record naming a manifest the store lacks, or another kind of manifest
    let absent = ManifestHash::from_payload(b"absent");
    store
        .host()
        .write_action(test, &encode_record(test, absent))
        .expect("written");
    assert!(matches!(
        store.resolve_action(test),
        Err(ActionError::Missing(ActionPart::Manifest))
    ));
    let package = sample().object().expect("an object");
    store.put(&package).expect("kept");
    let wrong = ManifestHash::try_from(SemanticRef::from(package.id())).expect("a manifest");
    store
        .host()
        .write_action(test, &encode_record(test, wrong))
        .expect("written");
    assert!(matches!(
        store.resolve_action(test),
        Err(ActionError::Invalid(
            ActionPart::Manifest,
            ManifestError::Frame(_)
        ))
    ));
}

/// Results the store holds only part of, and their repair.
fn refuses_partial_results<H: StoreHost + ActionHost>(store: &ContentStore<H>) {
    let build = action("build");
    // a manifest whose output the store lacks is a miss, not part of a result
    let partial = ActionResult {
        outputs: BTreeMap::from([
            ("app.js".to_owned(), artifact(b"main()").id()),
            ("lost.js".to_owned(), artifact(b"lost").id()),
        ]),
    };
    store
        .put(&partial.object().expect("a manifest"))
        .expect("kept");
    store.put(&artifact(b"main()")).expect("kept");
    let address = partial.hash().expect("an address");
    store
        .host()
        .write_action(build, &encode_record(build, address))
        .expect("written");
    assert!(matches!(
        store.resolve_action(build),
        Err(ActionError::Missing(ActionPart::Output(name))) if name == "lost.js"
    ));
    // so is an output whose bytes are not the object the manifest names
    let lost = artifact(b"lost").id();
    store
        .host()
        .write(lost, artifact(b"found").bytes())
        .expect("written");
    assert!(matches!(
        store.resolve_action(build),
        Err(ActionError::Store(ActionPart::Output(name), StoreError::Corrupt(Mismatch::Digest)))
            if name == "lost.js"
    ));
    // publishing the action again repairs it
    let complete = outputs(&[("app.js", b"main()"), ("lost.js", b"lost")]);
    assert_eq!(store.publish_action(build, &complete).ok(), Some(address));
    assert_eq!(
        store.resolve_action(build).expect("a hit").outputs,
        complete
    );
}

#[test]
fn a_memory_host_meets_the_action_cases() {
    conformance(MemoryHost::default);
}

#[test]
fn a_result_manifest_is_not_another_manifest_and_names_its_outputs() {
    let result = ActionResult {
        outputs: BTreeMap::from([("a".to_owned(), artifact(b"a").id())]),
    };
    let bytes = result.encode().expect("bytes");
    assert_eq!(
        ActionResult::decode(&bytes, DecodeLimits::DEFAULT).ok(),
        Some(result.clone())
    );
    let object = result.object().expect("an object");
    assert_eq!(
        ActionResult::from_object(&object, DecodeLimits::DEFAULT).ok(),
        Some(result)
    );
    // a package manifest is a manifest of another domain
    let package = sample().object().expect("an object");
    assert!(matches!(
        ActionResult::from_object(&package, DecodeLimits::DEFAULT),
        Err(ManifestError::Frame(FrameError::UnknownDomain { .. }))
    ));

    let unnamed = ActionResult {
        outputs: BTreeMap::from([(String::new(), artifact(b"a").id())]),
    };
    assert!(unnamed.encode().is_err());
}

/// The bytes of a result manifest and a record, as the independent encoder in
/// `tools/semantic-identity` builds them from `cbor_d04` and `blake3_ref`.
#[test]
fn the_result_and_record_bytes_are_pinned() {
    let result = ActionResult {
        outputs: BTreeMap::from([("app.js".to_owned(), artifact(b"main()").id())]),
    };
    assert_eq!(
        hex(&result.encode().expect("bytes")),
        "8376666c69636b3a616374696f6e2d726573756c743a7631018182666170702e6a73582401010e011dcf92\
         ddcb2c9c31c1f9f6b8946cc44a85594ece12fd05aa52fbda6d8ff0073f"
    );
    let manifest = result.hash().expect("an address");
    assert_eq!(
        hex(&manifest.to_wire()),
        "01010f01b3e542a187cca06097eecc2f9ecf11fb0fc5e6c414b96a75e16dc867f535d5aa"
    );
    assert_eq!(
        hex(&encode_record(action("build"), manifest)),
        "8376666c69636b3a616374696f6e2d7265636f72643a76310182582401010d01ce69c1366371c4ddf67a3c\
         f5986d8a3a084e63451df4f48e1a6eee35415f23cc582401010f01b3e542a187cca06097eecc2f9ecf11fb\
         0fc5e6c414b96a75e16dc867f535d5aa"
    );
}
