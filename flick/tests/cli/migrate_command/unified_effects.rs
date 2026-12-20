//! CLI integration tests for `flick migrate unified-effects` (`#2279`).

use std::fs;
use std::path::{Path, PathBuf};

use crate::common::flick_in;

const MANIFEST: &str = "\
schema-version = 1

[project]
kind = \"lib\"
source-dir = \"src\"

[dependencies]
std = \"0.4.0\"
";

const UTIL_BEFORE: &str = "\
module App.Util exposing (inc, bump, now_ms)

import Ref

inc : Int ->{} Int
let inc x = x + 1

bump : Ref Int ->{} Int
let bump r =
  let cur = Ref.get r
  Ref.set r (cur + 1)
  cur

now_ms : Unit ->{} Int
foreign now_ms from \"./clock.mjs\" \"nowMs\"
";

const MAIN_BEFORE: &str = "\
module App.Main exposing (main)

import App.Util exposing (inc, bump, now_ms)
import Ref

main : Unit ->{} Int
let main () =
  let r = Ref.make (inc 1)
  let a = bump r
  let b = now_ms ()
  a + b
";

fn setup_project(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("src/App")).expect("tmp dir");
    fs::write(dir.join("flick.toml"), MANIFEST).expect("manifest");
    fs::write(dir.join("src/App/Util.fl"), UTIL_BEFORE).expect("util");
    fs::write(dir.join("src/App/Main.fl"), MAIN_BEFORE).expect("main");
    fs::write(
        dir.join("src/App/clock.mjs"),
        "export function nowMs() { return 0; }\n",
    )
    .expect("clock");
    dir
}

#[test]
fn migrates_ref_foreign_and_empty_arrows_across_modules_idempotently() {
    let dir = setup_project("migrate_unified_effects");

    // 1. Dry-run preview writes nothing.
    let preview = flick_in(&dir, &["migrate", "unified-effects"]);
    assert_eq!(preview.status.code(), Some(0), "{preview:?}");
    let stdout = String::from_utf8_lossy(&preview.stdout);
    assert!(stdout.contains("run with `--write` to apply"), "{stdout}");
    assert_eq!(
        fs::read_to_string(dir.join("src/App/Util.fl")).expect("read"),
        UTIL_BEFORE
    );
    assert_eq!(
        fs::read_to_string(dir.join("src/App/Main.fl")).expect("read"),
        MAIN_BEFORE
    );

    // 2. Apply with --write.
    let write = flick_in(&dir, &["migrate", "unified-effects", "--write"]);
    assert_eq!(write.status.code(), Some(0), "{write:?}");
    let util_after = fs::read_to_string(dir.join("src/App/Util.fl")).expect("read util");
    let main_after = fs::read_to_string(dir.join("src/App/Main.fl")).expect("read main");
    assert!(
        util_after.contains("inc : Int -> Int"),
        "expected empty arrow stripped on pure helper:\n{util_after}"
    );
    assert!(
        util_after.contains("bump : Ref Int ->{State} Int"),
        "expected State on Ref.get/set helper:\n{util_after}"
    );
    assert!(
        util_after.contains("now_ms : Unit ->{IO} Int"),
        "expected IO on foreign decl:\n{util_after}"
    );
    assert!(
        main_after.contains("main : Unit ->{IO} Int"),
        "expected canonical IO propagated to main:\n{main_after}"
    );

    // 3. Resulting project passes `flick check`.
    let check = flick_in(&dir, &["check"]);
    assert_eq!(
        check.status.code(),
        Some(0),
        "migrated project must check cleanly:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&check.stdout),
        String::from_utf8_lossy(&check.stderr)
    );

    // 4. Second run with --json is idempotent.
    let again = flick_in(&dir, &["migrate", "unified-effects", "--write", "--json"]);
    assert_eq!(again.status.code(), Some(0), "{again:?}");
    let report: serde_json::Value = serde_json::from_slice(&again.stdout).expect("json report");
    assert_eq!(report["files"], serde_json::json!([]));
    assert_eq!(report["written"], serde_json::json!([]));
    assert_eq!(report["remaining"], serde_json::json!([]));
}

#[test]
fn migrates_deprecated_stdlib_effect_aliases_without_touching_retained_apis() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("migrate_unified_effects_stdlib");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("src/App")).expect("tmp dir");
    fs::write(dir.join("flick.toml"), MANIFEST).expect("manifest");
    let before = "\
module App.Stdlib exposing (run_all, keep_retained, keep_check)

import Codec
import Collections
import Effect
import List
import Ref
import Seq

run_all : List Int ->{State} (List Int, Int, Int)
let run_all xs =
  let seen = Ref.make 0
  let mapped =
    List.map_effect
      (fun x ->
        Ref.set seen (Ref.get seen + x)
        x + 1
      )
      xs
  List.each_effect (fun x -> Ref.set seen (Ref.get seen + x)) mapped
  let folded = List.fold_effect (+) 0 mapped
  let col_sum = Collections.fold_effect (+) 0 mapped
  let seq_sum = Seq.fold_effect (+) 0 (Seq.of_list mapped)
  (mapped, folded + col_sum + seq_sum, Ref.get seen)

keep_retained : List Int ->{Async} List Int
let keep_retained =
  Effect.filter_map_effect Effect.Unbounded (fun x -> if x > 0 then Ok x else Err ()) _

keep_check : PureCodec Json Int -> Codec none none Json Int
let keep_check = Codec.check_effect (> 0) _
";
    fs::write(dir.join("src/App/Stdlib.fl"), before).expect("stdlib");

    let write = flick_in(&dir, &["migrate", "unified-effects", "--write"]);
    assert_eq!(write.status.code(), Some(0), "{write:?}");
    let after = fs::read_to_string(dir.join("src/App/Stdlib.fl")).expect("read");
    assert!(after.contains("List.map\n"), "{after}");
    assert!(after.contains("List.each (fun x"), "{after}");
    assert!(after.contains("List.fold_left (+)"), "{after}");
    assert!(after.contains("Collections.fold (+)"), "{after}");
    assert!(after.contains("Seq.fold (+)"), "{after}");
    assert!(
        after.contains("Effect.filter_map_effect"),
        "retained Effect.filter_map_effect must stay untouched:\n{after}"
    );
    assert!(
        after.contains("Codec.check_effect"),
        "retained 2-arg Codec.check_effect must stay untouched:\n{after}"
    );

    let check = flick_in(&dir, &["check"]);
    assert_eq!(
        check.status.code(),
        Some(0),
        "migrated stdlib callers must check cleanly:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&check.stdout),
        String::from_utf8_lossy(&check.stderr)
    );

    let again = flick_in(&dir, &["migrate", "unified-effects", "--write", "--json"]);
    assert_eq!(again.status.code(), Some(0), "{again:?}");
    let report: serde_json::Value = serde_json::from_slice(&again.stdout).expect("json");
    assert_eq!(report["files"], serde_json::json!([]));
}
