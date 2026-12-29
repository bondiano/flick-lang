//! Exercise the public C entry points with an encoded Flick library.
#![cfg(feature = "dist-mobile")]

#[path = "../../flick-vm/tests/embed_rust_support/mod.rs"]
mod embed_rust_support;

use std::{ptr, slice};

use embed_rust_support::compile_module_bytes;
use flick_vm_c::{
    flick_ui_abi_version, flick_ui_close, flick_ui_free, flick_ui_new, flick_ui_send,
    flick_ui_snapshot, flick_vm_global_live_handles,
};

const SOURCE: &str = r#"
module Native.Demo exposing (init, dispatch, snapshot)

init : Unit -> String
let init () = "0"

dispatch : String -> String -> String
let dispatch model event =
    if event == "next" then
        if model == "0" then "1" else "2"
    else event

snapshot : String -> String
let snapshot model = model
"#;

#[test]
fn ui_sessions_commit_atomically_and_close_once() {
    let image = compile_module_bytes("/Native/Demo.fl", SOURCE);
    let module = c"Native.Demo".as_ptr();
    let abi = flick_ui_abi_version();
    assert_eq!(abi, 1);
    let handles = flick_vm_global_live_handles();

    // SAFETY: Inputs live through each call. Every session stays on this thread
    // and is freed once. Snapshot slices are consumed before the next mutation.
    unsafe {
        let open =
            |bytes: &[u8], name, version| flick_ui_new(bytes.as_ptr(), bytes.len(), name, version);
        assert!(open(&image, module, abi + 1).is_null());
        assert!(open(&image, ptr::null(), abi).is_null());
        assert!(open(&image, c"Absent".as_ptr(), abi).is_null());
        assert!(open(b"bad image", module, abi).is_null());
        assert!(flick_ui_new(ptr::null(), 0, module, abi).is_null());
        assert!(!flick_ui_close(ptr::null_mut()));
        flick_ui_free(ptr::null_mut());

        let ui = open(&image, module, abi);
        let other = open(&image, module, abi);
        assert!(!ui.is_null() && !other.is_null());
        drop(image);
        assert_eq!(flick_vm_global_live_handles(), handles + 2);
        let check = |session, expected: &[u8]| {
            let mut len = 0;
            let stored = flick_ui_snapshot(session, &raw mut len);
            assert!(!stored.is_null());
            assert_eq!(slice::from_raw_parts(stored, len), expected);
        };
        let send = |bytes: &[u8]| flick_ui_send(ui, bytes.as_ptr(), bytes.len());
        check(ui, b"0");
        assert!(flick_ui_snapshot(ui, ptr::null_mut()).is_null());
        assert!(!flick_ui_send(ui, ptr::null(), 0));
        assert!(!send(b""));
        assert!(!send(&[0xff]));
        assert!(!send(b"broken JSON"));
        check(ui, b"0");
        assert!(send(b"next"));
        check(ui, b"1");
        let text = "\"雪\"".as_bytes();
        assert!(send(text));
        check(ui, text);
        check(other, b"0");
        assert!(flick_ui_close(ui));
        assert!(!send(b"next"));
        assert!(!flick_ui_close(ui));
        let mut len = 42;
        assert!(flick_ui_snapshot(ui, &raw mut len).is_null());
        assert_eq!(len, 0);
        flick_ui_free(ui);
        flick_ui_free(other);
        assert_eq!(flick_vm_global_live_handles(), handles);
    }
}

#[test]
fn ui_rejects_incompatible_exports_and_invalid_first_snapshot() {
    let bad_type = SOURCE
        .replace("String -> String -> String", "String -> Int -> String")
        .replace("event == \"next\"", "event == 1")
        .replace("else event", "else model");
    let impure = SOURCE.replace(
        "String -> String -> String",
        "String -> String ->{Async} String",
    );
    let bad_snapshot = SOURCE.replace("= \"0\"", "= \"invalid\"");
    for source in [bad_type, impure, bad_snapshot] {
        let bytes = compile_module_bytes("/Native/Demo.fl", &source);
        // SAFETY: The encoded image and module name remain readable for this call.
        let ui = unsafe { flick_ui_new(bytes.as_ptr(), bytes.len(), c"Native.Demo".as_ptr(), 1) };
        assert!(ui.is_null(), "unexpectedly accepted {source}");
    }
}
