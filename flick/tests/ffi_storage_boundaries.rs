//! Real foreign-call round trip, explicit retention, and `flick-ffi` opaque
//! handle capability boundary tests (`#1283`).

mod common;

use std::path::Path;
use std::process::{Command, Output};

use common::{APP, flick_in, project};
use flick_core::ffi::{Policy, Surface, import::generate};

const HOST_MJS: &str = r#"// Tries to mutate an ordinary copied record; Flick's boundary copy must protect the original.
export const tryMutateSnapshot = (rec) => {
  rec.count = 999;
  return rec.count;
};

// Explicit mutable Local borrow (`mut s` + `retention call` + `reviewed`): writes in place.
export const bumpBorrowedLocal = (loc, delta) => {
  loc.count = loc.count + delta;
  return loc.count;
};

// Explicit ownership transfer (`Owned` + `owned 0` + `reviewed`): consumes exclusive owner.
export const consumeOwned = (owner) => {
  owner.count = owner.count + 2;
  return owner.id * 100 + owner.count;
};

// Explicit `retention owner`: attaches a scoped callback until the owner closes.
const listeners = new Set();

export const addListener = (_owner, cb) => {
  listeners.add(cb);
  return listeners.size;
};

export const removeListener = (cb) => {
  listeners.delete(cb);
};

export const fireAll = (delta) => {
  let sum = 0;
  for (const cb of listeners) sum += cb(delta);
  return sum;
};

export const listenerCount = () => listeners.size;

// Incoming host values for `Js.snapshot` validation.
export const cleanHostData = () => ({ ok: true, count: 5 });
export const hostileGetterData = () => ({
  get secret() {
    throw new Error("getter must not run");
  },
});
"#;

const MAIN_FL: &str = r#"module App.Main exposing (main)

import Fiber
import Host
import Js
import Platform

type alias Snapshot = { id : Int; count : Int }
type alias Counter = { id : Int; mut count : Int }

try_mutate_snapshot : Snapshot ->{IO} Int
foreign try_mutate_snapshot from "./host.mjs" "tryMutateSnapshot"

bump_borrowed_local : Local s Counter -> Int ->{IO, mut s} Int
foreign bump_borrowed_local from "./host.mjs" "bumpBorrowedLocal"
  arity 2
  retention call
  reviewed "./host.mjs@1.0.0"

consume_owned : Owned Counter ->{IO} Int
foreign consume_owned from "./host.mjs" "consumeOwned"
  owned 0
  reviewed "./host.mjs@1.0.0"

add_listener : Fiber.Owner s -> (Int -> Int)^c ->{IO} Int
foreign add_listener from "./host.mjs" "addListener"
  arity 2
  retention owner

remove_listener : (Int -> Int)^c ->{IO} Unit
foreign remove_listener from "./host.mjs" "removeListener"
  retention call

fire_all : Int ->{IO} Int
foreign fire_all from "./host.mjs" "fireAll"

listener_count : Unit ->{IO} Int
foreign listener_count from "./host.mjs" "listenerCount"
  arity 0

clean_host_data : Unit ->{IO} JsValue
foreign clean_host_data from "./host.mjs" "cleanHostData"
  arity 0

hostile_getter_data : Unit ->{IO} JsValue
foreign hostile_getter_data from "./host.mjs" "hostileGetterData"
  arity 0

main : Unit ->{IO, State, Host.Console} Unit
let main () =
  // 1. Ordinary copied record: host mutation cannot change the original.
  let snap = { id = 1; count = 10 }
  let host_saw = try_mutate_snapshot snap
  Platform.stdout_line ("snapshot: host=" ++ show host_saw ++ " original=" ++ show snap.count)

  // 2. Snapshot copy from Local vs explicit mutable Local (`mut s`): only declared write applies.
  let local_line = mut s {
    let c : Local s Counter = { id = 2; count = 10 }
    let copy_host = try_mutate_snapshot { id = c.id; count = c.count }
    let after_copy = c.count
    let bumped = bump_borrowed_local c 5
    let after_mut = c.count
    "local: copy_host="
      ++ show copy_host
      ++ " after_copy="
      ++ show after_copy
      ++ " bumped="
      ++ show bumped
      ++ " after_mut="
      ++ show after_mut
  }
  Platform.stdout_line local_line

  // 3. Explicit ownership transfer (`Owned` + `owned 0` + `reviewed`).
  let owned_c : Owned Counter = { id = 4; count = 40 }
  let consumed = consume_owned owned_c
  Platform.stdout_line ("owned: " ++ show consumed)

  // 4. Explicit `retention owner`: callback lives for the scope and detaches on close.
  let (during, fired) = scope s {
    let cb = (+ 7)
    defer { remove_listener cb }
    let n = add_listener s cb
    let f = fire_all 3
    (n, f)
  }
  let after_close = listener_count ()
  Platform.stdout_line
    ("retention: during="
      ++ show during
      ++ " fired="
      ++ show fired
      ++ " after="
      ++ show after_close)

  // 5. Incoming `JsValue` requires checked `Js.snapshot` (rejecting hostile getters).
  let ok_snap =
    try
      let _ = Js.snapshot (clean_host_data ())
      "ok"
    with
    | Js.SnapshotError _ -> "err"
  let bad_snap =
    try
      let _ = Js.snapshot (hostile_getter_data ())
      "ok"
    with
    | Js.SnapshotError _ -> "rejected"
  Platform.stdout_line ("incoming: " ++ ok_snap ++ " " ++ bad_snap)
"#;

const USE_AFTER_TRANSFER_FL: &str = r#"module App.Main exposing (bad)

type alias Counter = { id : Int; mut count : Int }

consume_owned : Owned Counter ->{IO} Int
foreign consume_owned from "./host.mjs" "consumeOwned"
  owned 0
  reviewed "./host.mjs@1.0.0"

bad : Unit ->{IO, State} Int
let bad () =
  let c : Owned Counter = { id = 1; count = 2 }
  let first = consume_owned c
  first + consume_owned c
"#;

fn run_node(dir: &Path) -> Output {
    Command::new("node")
        .arg(dir.join("dist/flick-main.js"))
        .current_dir(dir)
        .output()
        .expect("node executes")
}

#[test]
fn ffi_import_generated_opaque_handle_is_never_inferred_deep_immutable_or_share_1283() {
    let surface = Surface::parse(
        r#"{"package": "host-lib", "version": "1.0.0", "declarations": "host-lib/index.d.ts", "exports": [
          {"name": "openToken", "local": "openToken", "kind": "function", "fingerprint": "sha256:aa",
           "signatures": [{"params": [], "this": false, "typeParams": [],
             "result": {"k": "handle", "name": "HostToken"}}]}],
         "types": [{"name": "HostToken", "export": "HostToken"}]}"#,
    )
    .expect("surface parses");
    let generated = generate(&surface, &Policy::default(), None, "Ffi.HostLib.Generated");
    assert!(
        generated.text.contains("type HostToken"),
        "expected generated opaque handle:\n{}",
        generated.text
    );
    assert!(
        !generated.text.contains("@capability"),
        "imported opaque handle must never auto-claim @capability:\n{}",
        generated.text
    );

    let consumer = r"module App.Main exposing (bad_frozen, bad_share, bad_send)

import Ffi.HostLib.Generated exposing (HostToken)

need_frozen : forall (affine a). DeepImmutable a => a -> Unit
let need_frozen _ = ()

need_share : Share a => a -> Unit
let need_share _ = ()

need_send : forall (affine a). Send a => a -> Unit
let need_send _ = ()

bad_frozen : HostToken -> Unit
let bad_frozen h = need_frozen h

bad_share : HostToken -> Unit
let bad_share h = need_share h

bad_send : HostToken -> Unit
let bad_send h = need_send h
";
    let root = project(
        "ffi_boundaries_1283_import_handle",
        &[
            ("flick.toml", APP),
            ("src/Ffi/HostLib/Generated.fl", &generated.text),
            ("src/App/Main.fl", consumer),
        ],
    );
    let out = flick_in(&root, &["check"]);
    assert!(
        !out.status.success(),
        "imported opaque handle without @capability must fail DeepImmutable/Share/Send"
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("FLICK-T122") && stderr.contains("publishes no `DeepImmutable` contract"),
        "expected FLICK-T122 naming missing DeepImmutable contract:\n{stderr}"
    );
    assert!(
        stderr.contains("FLICK-T121") && stderr.contains("publishes no `Share` contract"),
        "expected FLICK-T121 naming missing Share contract:\n{stderr}"
    );
    assert!(
        stderr.contains("FLICK-T120") && stderr.contains("publishes no `Send` contract"),
        "expected FLICK-T120 naming missing Send contract:\n{stderr}"
    );
}

#[test]
fn transferred_owned_cannot_be_used_after_foreign_owned_call_1283() {
    let root = project(
        "ffi_boundaries_1283_use_after_transfer",
        &[
            ("flick.toml", APP),
            ("src/App/host.mjs", HOST_MJS),
            ("src/App/Main.fl", USE_AFTER_TRANSFER_FL),
        ],
    );
    let out = flick_in(&root, &["check"]);
    assert!(
        !out.status.success(),
        "use after foreign owned transfer must fail"
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("FLICK-T106"),
        "expected FLICK-T106 use-after-move:\n{stderr}"
    );
}

#[test]
#[ignore = "runs JS build and Node via official component; run `just e2e-tests`"]
fn foreign_boundary_roundtrip_preserves_copies_borrows_transfer_and_retention_1283() {
    let root = project(
        "ffi_boundaries_1283_roundtrip",
        &[
            ("flick.toml", APP),
            ("src/App/host.mjs", HOST_MJS),
            ("src/App/Main.fl", MAIN_FL),
        ],
    );
    let build = flick_in(&root, &["build", "--target", "js"]);
    assert!(
        build.status.success(),
        "JS build failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let run = run_node(&root);
    assert!(
        run.status.success(),
        "node run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    let stdout = String::from_utf8_lossy(&run.stdout);
    assert_eq!(
        stdout,
        "\
snapshot: host=999 original=10
local: copy_host=999 after_copy=10 bumped=15 after_mut=15
owned: 442
retention: during=1 fired=10 after=0
incoming: ok rejected
"
    );
}
