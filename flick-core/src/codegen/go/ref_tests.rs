//! Codegen and runtime tests for lock-free and single-fiber `Ref` cells on Go (#1857).

use std::env;
use std::fs;
use std::process::{self, Command};
use std::time::Instant;

use super::specialize_tests::{build_go_program, find_go_file, run_emitted_go};

const SINGLE_FIBER_REF_SRC: &str = r#"module App.Main exposing (main)

import Codec
import Host
import Int64
import Json
import Platform
import Ref
import Schema

count : Ref Int -> Int ->{State} Int
let count cell n =
  let mut i = 0
  while i < n do
    Ref.set cell (Ref.get cell + 1)
    i = i + 1
  Ref.get cell

mk_poly : a ->{Alloc} Ref a
let mk_poly = Ref.make _

read_poly : Ref a ->{State} a
let read_poly = Ref.get _

bump64 : Ref Int64 -> Int64 ->{State} Int64
let bump64 cell d =
  Ref.set cell (Ref.get cell + d)
  Ref.get cell

bump_f : Ref Float -> Float ->{State} Float
let bump_f cell d =
  Ref.set cell (Ref.get cell + d)
  Ref.get cell

flip_b : Ref Bool ->{State} Bool
let flip_b cell =
  Ref.set cell (not (Ref.get cell))
  Ref.get cell

main : Unit ->{State, Host.Console, Host.Arguments, Async; AppError} Unit
let main () =
  let ci : Ref Int = Ref.make 0
  let total = count ci 5000
  let c64 : Ref Int64 = Ref.make (Int64.from_int 10)
  let r64 = bump64 c64 (Int64.from_int 5)
  let cf : Ref Float = Ref.make 1.5
  let rf = bump_f cf 2.5
  let cb : Ref Bool = Ref.make false
  let rb = flip_b cb
  let j_out =
    match (
      Codec.encode_result (Codec.json Schema.number) 1.0,
      Codec.encode_result (Codec.json Schema.string) "ok",
    ) with
    | (Ok j1, Ok j2) ->
      let cj : Ref Json = Ref.make j1
      Ref.set cj j2
      Json.stringify (Ref.get cj)
    | _ -> "err"
  let cp : Ref Int = mk_poly 7
  Ref.set cp (Ref.get cp + 3)
  let p_read = read_poly ci
  Platform.stdout_line (
    show total
      ++ " "
      ++ show r64
      ++ " "
      ++ show rf
      ++ " "
      ++ show rb
      ++ " "
      ++ j_out
      ++ " "
      ++ show (Ref.get cp)
      ++ " "
      ++ show p_read
  )
"#;

const REPRO_1857_SRC: &str = r"module App.Main exposing (main)

import Host
import Platform
import Ref

count : Ref Int -> Int ->{State} Int
let count cell n =
  let mut i = 0
  while i < n do
    Ref.set cell (Ref.get cell + 1)
    i = i + 1
  Ref.get cell

main : Unit ->{State, Host.Console, Host.Arguments, Async; AppError} Unit
let main () = Platform.stdout_line (show (count (Ref.make 0) 50000000))
";

const MULTI_FIBER_REF_SRC: &str = r"module App.Main exposing (main)

import Host
import Platform
import Ref
import SynchronizedRef

main : Unit ->{State, Host.Console, Async} Unit
let main () =
  let shared = SynchronizedRef.make 0
  scope s {
    let f1 = Fiber.spawn s (fun _ -> ()) (task {
      let mut i = 0
      while i < 200 do
        SynchronizedRef.modify ((), _ + 1) shared
        i = i + 1
    })
    let f2 = Fiber.spawn s (fun _ -> ()) (task {
      let mut i = 0
      while i < 200 do
        SynchronizedRef.modify ((), _ + 1) shared
        i = i + 1
    })
    Fiber.join f1
    Fiber.join f2
    let cell : Ref Int = Ref.make 0
    Ref.set cell (SynchronizedRef.get shared)
    Ref.modify cell ((), _ + 1)
    Platform.stdout_line (show (Ref.get cell))
  }
";

#[test]
fn single_fiber_program_uses_local_ref_fast_paths_and_matches_debug() {
    let (dbg, dbg_diags) = build_go_program(SINGLE_FIBER_REF_SRC, false);
    assert!(dbg_diags.is_empty(), "debug diagnostics: {dbg_diags:?}");
    let (rel, rel_diags) = build_go_program(SINGLE_FIBER_REF_SRC, true);
    assert!(rel_diags.is_empty(), "release diagnostics: {rel_diags:?}");
    let main_go = find_go_file(&rel, "m_App_Main.go");

    assert!(
        main_go.contains("flickrt.RefMakeIntLocal")
            && main_go.contains("flickrt.RefGetIntLocal")
            && main_go.contains("flickrt.RefSetIntLocal"),
        "single-fiber Int ref should use plain local fast paths:\n{main_go}"
    );
    assert!(
        main_go.contains("flickrt.RefMakeInt64Local")
            && main_go.contains("flickrt.RefMakeFloatLocal")
            && main_go.contains("flickrt.RefMakeBoolLocal"),
        "single-fiber scalar refs should use typed local fast paths:\n{main_go}"
    );
    assert!(
        main_go.contains("flickrt.RefMakeLocal") && main_go.contains("flickrt.RefSetLocal"),
        "single-fiber generic Ref Json should use local Value ref path:\n{main_go}"
    );

    let want = "5000 15 4 true \"ok\" 10 5000\n";
    assert_eq!(run_emitted_go(&dbg), want);
    assert_eq!(run_emitted_go(&rel), want);
}

#[test]
fn multi_fiber_program_never_emits_local_ref_and_keeps_modify_atomic() {
    let (dbg, dbg_diags) = build_go_program(MULTI_FIBER_REF_SRC, false);
    assert!(dbg_diags.is_empty(), "debug diagnostics: {dbg_diags:?}");
    let (rel, rel_diags) = build_go_program(MULTI_FIBER_REF_SRC, true);
    assert!(rel_diags.is_empty(), "release diagnostics: {rel_diags:?}");
    let main_go = find_go_file(&rel, "m_App_Main.go");

    assert!(
        !main_go.contains("RefMakeIntLocal")
            && !main_go.contains("RefGetIntLocal")
            && !main_go.contains("RefSetIntLocal")
            && !main_go.contains("RefMakeLocal")
            && !main_go.contains("RefGetLocal")
            && !main_go.contains("RefSetLocal"),
        "multi-fiber program must never emit unsynchronized local Ref paths:\n{main_go}"
    );
    assert!(
        main_go.contains("flickrt.RefMakeInt(")
            && main_go.contains("flickrt.RefGetInt(")
            && main_go.contains("flickrt.RefSetInt("),
        "multi-fiber program should emit lock-free atomic typed Ref ops:\n{main_go}"
    );

    let want = "401\n";
    assert_eq!(run_emitted_go(&dbg), want);
    assert_eq!(run_emitted_go(&rel), want);
}

const NON_ESCAPING_SCALAR_REF_SRC: &str = r#"module App.Main exposing (main)

import Host
import Int64
import Platform
import Ref

main : Unit ->{State, Host.Console, Async} Unit
let main () =
  let ci : Ref Int = Ref.make 0
  let mut i = 0
  while i < 10 do
    Ref.set ci (Ref.get ci + i)
    i = i + 1
  let c64 : Ref Int64 = Ref.make (Int64.from_int 10)
  Ref.set c64 (Ref.get c64 + Int64.from_int 5)
  let cf : Ref Float = Ref.make 1.5
  Ref.set cf (Ref.get cf + 2.5)
  let cb : Ref Bool = Ref.make false
  Ref.set cb (not (Ref.get cb))
  let result = scope s {
    let f = Fiber.spawn s (fun _ -> ()) (task {
      let cell : Ref Int = Ref.make 0
      Ref.set cell 1
      Ref.modify cell ((), _ + 2)
      Ref.get cell
    })
    Fiber.join f
  }
  Platform.stdout_line (
    show (Ref.get ci)
      ++ " "
      ++ show (Ref.get c64)
      ++ " "
      ++ show (Ref.get cf)
      ++ " "
      ++ show (Ref.get cb)
      ++ " "
      ++ show result
  )
"#;

#[test]
fn non_escaping_local_scalar_refs_unbox_even_in_multi_fiber_program() {
    let (dbg, dbg_diags) = build_go_program(NON_ESCAPING_SCALAR_REF_SRC, false);
    assert!(dbg_diags.is_empty(), "debug diagnostics: {dbg_diags:?}");
    let (rel, rel_diags) = build_go_program(NON_ESCAPING_SCALAR_REF_SRC, true);
    assert!(rel_diags.is_empty(), "release diagnostics: {rel_diags:?}");
    let main_go = find_go_file(&rel, "m_App_Main.go");

    assert!(
        main_go.contains("var l_ci int32")
            && main_go.contains("var l_c64 int64")
            && main_go.contains("var l_cf float64")
            && main_go.contains("var l_cb bool"),
        "non-escaping scalar refs should unbox to plain Go locals:\n{main_go}"
    );
    assert!(
        !main_go.contains("RefMakeInt64")
            && !main_go.contains("RefMakeFloat")
            && !main_go.contains("RefMakeBool"),
        "unboxed scalar refs must not allocate runtime Ref cells:\n{main_go}"
    );
    assert!(
        main_go.contains("flickrt.RefMakeInt(")
            && main_go.contains("flickrt.RefGetInt(")
            && main_go.contains("flickrt.RefSetInt("),
        "Ref Int passed to modify inside a fiber must remain an atomic runtime cell:\n{main_go}"
    );

    let want = "45 15 4 true 3\n";
    assert_eq!(run_emitted_go(&dbg), want);
    assert_eq!(run_emitted_go(&rel), want);
}

#[test]
fn repro_1857_single_fiber_50m_loop_uses_local_ref_and_prints_50000000() {
    let (rel, rel_diags) = build_go_program(REPRO_1857_SRC, true);
    assert!(rel_diags.is_empty(), "release diagnostics: {rel_diags:?}");
    let main_go = find_go_file(&rel, "m_App_Main.go");
    assert!(
        main_go.contains("flickrt.RefMakeIntLocal")
            && main_go.contains("flickrt.RefGetIntLocal")
            && main_go.contains("flickrt.RefSetIntLocal"),
        "expected plain local Ref fast paths in #1857 repro:\n{main_go}"
    );
    let dir = env::temp_dir().join(format!("flick-go-ref1857-{}", process::id()));
    let _ = fs::remove_dir_all(&dir);
    for art in &rel {
        let full = dir.join(&art.path);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).expect("mkdir");
        }
        fs::write(&full, &art.contents).expect("write artifact");
    }
    let bin = dir.join("repro_bin");
    let build_status = Command::new("go")
        .args(["build", "-o", bin.to_str().expect("utf-8 path"), "."])
        .current_dir(dir.join("go/main"))
        .env("GOTOOLCHAIN", "local")
        .env("CGO_ENABLED", "0")
        .status()
        .expect("go build");
    assert!(build_status.success(), "go build failed");
    let started = Instant::now();
    let out = Command::new(&bin).output().expect("run repro");
    let elapsed = started.elapsed();
    let _ = fs::remove_dir_all(&dir);
    assert!(out.status.success(), "repro failed: {:?}", out.stderr);
    assert_eq!(String::from_utf8_lossy(&out.stdout), "50000000\n");
    eprintln!("#1857 50M repro binary runtime: {elapsed:?}");
}
