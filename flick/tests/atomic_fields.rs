//! End-to-end tests for typed scalar atomic fields and explicit RMW (`#1285`)
//! across JS, Go, and VM targets:
//! - all 9 supported scalar representations and wrapping fixed-width arithmetic,
//! - concurrent two-writer `fetch_add_field` producing the exact final count
//!   and the exact set of previous values `0..N`,
//! - interleaved `load_field` + `store_field` losing an increment (proving two
//!   separate atomic events never collapse into an implicit `fetch_add`).

mod common;

use std::process::Command;

use common::{APP, flick_in, project};

const MAIN_FL: &str = r#"module App.Main exposing (main)

import Atomic
import Deferred
import Effect
import Host
import List
import Platform
import Record

type alias Scalars =
  {
    atomic flag : Bool;
    atomic i32 : Int;
    atomic i8 : Int8;
    atomic i16 : Int16;
    atomic i64 : Int64;
    atomic u8 : UInt8;
    atomic u16 : UInt16;
    atomic u32 : UInt32;
    atomic u64 : UInt64;
    label : String;
  }

make_scalars : Unit ->{Alloc} Scalars
let make_scalars () =
  {
    flag = false;
    i32 = 10;
    i8 = 126i8;
    i16 = 32766i16;
    i64 = 100i64;
    u8 = 254u8;
    u16 = 65534u16;
    u32 = 4294967294u32;
    u64 = 18446744073709551614u64;
    label = "v1";
  }

check_bool_and_signed : Scalars ->{State} Bool
let check_bool_and_signed s =
  let b0 = Atomic.load_field (Record.label : Record.Label "flag") s
  let b_prev = Atomic.swap_field (Record.label : Record.Label "flag") true s
  let cas_ok = Atomic.compare_and_set_field (Record.label : Record.Label "flag") true false s
  let cx_err = Atomic.compare_exchange_field (Record.label : Record.Label "flag") true true s
  let cx_ok = Atomic.compare_exchange_field (Record.label : Record.Label "flag") false true s
  let i8_prev = Atomic.fetch_add_field (Record.label : Record.Label "i8") 3i8 s
  let i8_wrapped = Atomic.load_field (Record.label : Record.Label "i8") s
  let i8_sub_prev = Atomic.fetch_sub_field (Record.label : Record.Label "i8") 3i8 s
  let i8_restored = Atomic.load_field (Record.label : Record.Label "i8") s
  let _ = Atomic.fetch_add_field (Record.label : Record.Label "i16") 4i16 s
  let i16_wrapped = Atomic.load_field (Record.label : Record.Label "i16") s
  let _ = Atomic.fetch_add_field (Record.label : Record.Label "i64") 25i64 s
  let i64_cur = Atomic.load_field (Record.label : Record.Label "i64") s
  let bool_ok = b0 == false && b_prev == false && cas_ok && cx_err == Err false && cx_ok == Ok false
  let i8_ok = i8_prev == 126i8 && i8_wrapped == -127i8 && i8_sub_prev == -127i8 && i8_restored == 126i8
  bool_ok && i8_ok && i16_wrapped == -32766i16 && i64_cur == 125i64

check_unsigned_and_spread : Scalars ->{State} Bool
let check_unsigned_and_spread s =
  let _ = Atomic.fetch_add_field (Record.label : Record.Label "u8") 5u8 s
  let u8_wrapped = Atomic.load_field (Record.label : Record.Label "u8") s
  let _ = Atomic.fetch_add_field (Record.label : Record.Label "u16") 4u16 s
  let u16_wrapped = Atomic.load_field (Record.label : Record.Label "u16") s
  let _ = Atomic.fetch_add_field (Record.label : Record.Label "u32") 4u32 s
  let u32_wrapped = Atomic.load_field (Record.label : Record.Label "u32") s
  let _ = Atomic.fetch_add_field (Record.label : Record.Label "u64") 4u64 s
  let u64_wrapped = Atomic.load_field (Record.label : Record.Label "u64") s
  Atomic.store_field (Record.label : Record.Label "i32") 77 s
  let copy : Scalars = { ...s; label = "v2" }
  let copied_i32 = Atomic.load_field (Record.label : Record.Label "i32") copy
  u8_wrapped == 3u8
    && u16_wrapped == 2u16
    && u32_wrapped == 2u32
    && u64_wrapped == 2u64
    && copied_i32 == 77

check_scalars : Unit ->{State} Bool
let check_scalars () =
  let s = make_scalars ()
  check_bool_and_signed s && check_unsigned_and_spread s

worker_bump : { atomic hits : Int } -> Int -> List Int ->{State, Async} List Int
let rec worker_bump counter remaining acc =
  if remaining <= 0 then
    acc
  else
    let prev = Atomic.fetch_add_field (Record.label : Record.Label "hits") 1 counter
    Effect.yield_now ()
    worker_bump counter (remaining - 1) ([prev] ++ acc)

quiet : Failure e -> Unit
let quiet _ = ()

check_two_writers : Unit ->{State, Async} (Int, Bool)
let check_two_writers () = scope s {
  let counter : { atomic hits : Int } = { hits = 0 }
  let f1 = Fiber.spawn s quiet (task { worker_bump counter 15 [] })
  let f2 = Fiber.spawn s quiet (task { worker_bump counter 15 [] })
  let xs = Fiber.join f1
  let ys = Fiber.join f2
  let all = List.sort (xs ++ ys)
  let expected = List.range 0 30
  let final_hits = Atomic.load_field (Record.label : Record.Label "hits") counter
  (final_hits, all == expected)
}

check_interleaved_load_store : Unit ->{State, Async} Int
let check_interleaved_load_store () = scope s {
  let cell : { atomic count : Int } = { count = 0 }
  let a_read = Deferred.make ()
  let b_read = Deferred.make ()
  let fa =
    Fiber.spawn s quiet (task {
      let v = Atomic.load_field (Record.label : Record.Label "count") cell
      let _ = Deferred.succeed () a_read
      Deferred.await_ b_read
      Atomic.store_field (Record.label : Record.Label "count") (v + 1) cell
    })
  let fb =
    Fiber.spawn s quiet (task {
      let v = Atomic.load_field (Record.label : Record.Label "count") cell
      let _ = Deferred.succeed () b_read
      Deferred.await_ a_read
      Atomic.store_field (Record.label : Record.Label "count") (v + 1) cell
    })
  Fiber.join fa
  Fiber.join fb
  Atomic.load_field (Record.label : Record.Label "count") cell
}

main : Unit ->{State, Async, Host.Console} Unit
let main () =
  let scalars_ok = check_scalars ()
  let (final_hits, prev_exact) = check_two_writers ()
  let lost_count = check_interleaved_load_store ()
  Platform.stdout_line
    ("scalars="
      ++ show scalars_ok
      ++ " hits="
      ++ show final_hits
      ++ " exact="
      ++ show prev_exact
      ++ " lost="
      ++ show lost_count)
"#;

const EXPECTED_STDOUT: &str = "scalars=true hits=30 exact=true lost=1\n";

#[test]
fn atomic_fields_program_checks_cleanly_1285() {
    let root = project(
        "atomic_fields_1285_check",
        &[("flick.toml", APP), ("src/App/Main.fl", MAIN_FL)],
    );
    let out = flick_in(&root, &["check"]);
    assert!(
        out.status.success(),
        "check failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
#[ignore = "runs JS build and Node via official component; run `just e2e-tests`"]
fn atomic_fields_run_on_js_1285() {
    let root = project(
        "atomic_fields_1285_js",
        &[("flick.toml", APP), ("src/App/Main.fl", MAIN_FL)],
    );
    let build = flick_in(&root, &["build", "--target", "js"]);
    assert!(
        build.status.success(),
        "JS build failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let run = Command::new("node")
        .arg(root.join("dist/flick-main.js"))
        .current_dir(&root)
        .output()
        .expect("node executes");
    assert!(
        run.status.success(),
        "node failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), EXPECTED_STDOUT);
}

#[test]
#[ignore = "runs Go build and execution via official component; run `just e2e-tests`"]
fn atomic_fields_run_on_go_1285() {
    let root = project(
        "atomic_fields_1285_go",
        &[("flick.toml", APP), ("src/App/Main.fl", MAIN_FL)],
    );
    let run = flick_in(&root, &["run", "--target", "go", "--offline"]);
    assert!(
        run.status.success(),
        "Go run failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), EXPECTED_STDOUT);
}

#[test]
#[ignore = "runs VM execution; run `just e2e-tests`"]
fn atomic_fields_run_on_vm_1285() {
    let root = project(
        "atomic_fields_1285_vm",
        &[("flick.toml", APP), ("src/App/Main.fl", MAIN_FL)],
    );
    let run = flick_in(&root, &["run", "--target", "vm", "--offline"]);
    assert!(
        run.status.success(),
        "VM run failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), EXPECTED_STDOUT);
}
