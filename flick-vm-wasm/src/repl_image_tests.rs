//! `.fvm` image save/load unit tests for [`crate::repl::ReplVmSession`].

use std::mem;

use base64::Engine as _;
use base64::engine::general_purpose::STANDARD as BASE64;
use serde_json::json;

use crate::repl::ReplVmSession;
use crate::repl_tests::TestDriver;

#[test]
fn image_save_and_load_round_trip_preserves_live_heap() {
    let mut d = TestDriver::new(None);
    assert_eq!(d.eval("import Ref")["kind"], "declaration");
    assert_eq!(d.eval("let! c = Ref.make 10")["kind"], "letBang");
    assert_eq!(d.eval("Ref.update c (+ 32)")["kind"], "value");
    let bytes = d.vm.save_image_native().expect("save_image");
    assert!(!bytes.is_empty());

    // Restore snapshot into a brand-new ReplVmSession and read the live Ref.
    let mut restored = ReplVmSession::new_native(None).expect("new ReplVmSession");
    let report = restored.load_image_native(&bytes).expect("load_image");
    assert!(
        report["restoredValues"].as_u64().unwrap_or(0) > 0,
        "snapshot should restore live persistent values"
    );

    // Swap restored VM into driver and evaluate a new phrase reading `c`.
    let old_vm = mem::replace(&mut d.vm, restored);
    drop(old_vm);
    let read = d.eval("Ref.get c");
    assert_eq!(read["kind"], "value");
    assert_eq!(read["wireValue"], json!({ "kind": "number", "text": "42" }));

    d.vm.shutdown_native().expect("zero leaked heap slots");
}

#[test]
fn repl_image_round_trip_replaces_dirty_session_and_preserves_session_on_hash_mismatch() {
    let mut d = TestDriver::new(None);
    assert_eq!(d.eval("import Ref")["kind"], "declaration");
    assert_eq!(d.eval("let! c = Ref.make 5")["kind"], "letBang");
    assert_eq!(d.eval("Ref.update c (+ 4)")["kind"], "value");

    let mut ifaces_cbor = Vec::new();
    ciborium::into_writer(&d.core.phrase_interfaces(), &mut ifaces_cbor).expect("ifaces cbor");
    let mut meta_bytes = Vec::new();
    ciborium::into_writer(
        &json!({ "phrases": [], "lost_bindings": {} }),
        &mut meta_bytes,
    )
    .expect("meta cbor");
    let saved_bytes =
        d.vm.save_repl_image_impl(&ifaces_cbor, &meta_bytes)
            .expect("save_repl_image_impl");

    // Mutate `c` in the live session so `Repl.P1` is already loaded with a different value (99).
    assert_eq!(d.eval("Ref.update c (+ 90)")["kind"], "value");
    assert_eq!(
        d.eval("Ref.get c")["wireValue"],
        json!({ "kind": "number", "text": "99" })
    );

    // Corrupting the compiler hash in bytes 8..40 must be refused WITHOUT corrupting live `c = 99`!
    let mut bad_bytes = saved_bytes.clone();
    bad_bytes[8] ^= 0xff;
    let err =
        d.vm.load_repl_image_impl(&bad_bytes)
            .expect_err("mismatched compiler hash must fail");
    assert!(err.contains("compiler hash mismatch"), "{err}");
    assert_eq!(
        d.eval("Ref.get c")["wireValue"],
        json!({ "kind": "number", "text": "99" })
    );

    // Loading `saved_bytes` into the dirty VM atomically swaps to a fresh inner session with `c = 9`.
    let loaded =
        d.vm.load_repl_image_impl(&saved_bytes)
            .expect("load_repl_image_impl on dirty session");
    let decoded_meta = BASE64
        .decode(loaded["replMetaB64"].as_str().expect("replMetaB64 present"))
        .expect("valid base64");
    assert_eq!(decoded_meta, meta_bytes);

    let after = d.eval("Ref.get c");
    assert_eq!(after["wireValue"], json!({ "kind": "number", "text": "9" }));

    d.vm.shutdown_native().expect("zero leaked heap slots");
}
