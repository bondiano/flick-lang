//! Emitted-code Go verification for automatic transient sessions (`#1055`):
//! confirms `tools/bench/hashmap.fl` lowers its folds to edit-token transient
//! sessions in release, and measures `testing.AllocsPerRun` on emitted Go code
//! to prove `< 1.0` allocation per insert for prebuilt-key `HashMap` and `Trie`
//! folds while keeping escaping intermediate versions persistent.

mod common;

use std::fs;
use std::path::Path;
use std::process::Command;

use common::{APP, flick, flick_in, project};

const ALLOC_TEST_SOURCE: &str = r#"module App.Main exposing (main, fill_map, fill_trie, persistent_snapshot)

import EqHash
import HashMap
import Host
import List
import Platform
import Trie

fill_map : List String -> Int
let fill_map keys =
  let m = List.fold_left (HashMap.insert _2 1 _1) HashMap.empty keys
  HashMap.size m

fill_trie : List String -> Int
let fill_trie keys =
  let t = List.fold_left (Trie.insert _2 1 _1) Trie.empty keys
  Trie.size t

persistent_snapshot : HashMap.HashMap EqHash.Canonical Int Int -> (Option Int, Option Int)
let persistent_snapshot m =
  let a = HashMap.insert 1 10 m
  let b = HashMap.insert 2 20 a
  (HashMap.lookup 2 a, HashMap.lookup 2 b)

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let sample = ["k0", "k1"]
  let snap = persistent_snapshot HashMap.empty
  Platform.stdout_line (show (fill_map sample, fill_trie sample, snap))
"#;

const ALLOC_GO_TEST: &str = r#"package main

import (
	"fmt"
	"testing"
)

func TestEmittedTransientFoldAllocs(t *testing.T) {
	const n = 10000
	keys := make([]string, n)
	for i := range keys {
		keys[i] = fmt.Sprintf("key-%05d", i)
	}
	if got := F_App_Main__fill_map(nil, keys); got != n {
		t.Fatalf("fill_map size = %d, want %d", got, n)
	}
	if got := F_App_Main__fill_trie(nil, keys); got != n {
		t.Fatalf("fill_trie size = %d, want %d", got, n)
	}
	mapAllocs := testing.AllocsPerRun(5, func() {
		if F_App_Main__fill_map(nil, keys) != n {
			t.Fatal("size mismatch")
		}
	})
	trieAllocs := testing.AllocsPerRun(5, func() {
		if F_App_Main__fill_trie(nil, keys) != n {
			t.Fatal("size mismatch")
		}
	})
	t.Logf("emitted fill_map (%d inserts): %.1f allocs (%.4f/insert)", n, mapAllocs, mapAllocs/float64(n))
	t.Logf("emitted fill_trie (%d inserts): %.1f allocs (%.4f/insert)", n, trieAllocs, trieAllocs/float64(n))
	if mapAllocs >= float64(n) {
		t.Fatalf("fill_map allocated %.1f (>= 1 alloc/insert)", mapAllocs)
	}
	if trieAllocs >= float64(n) {
		t.Fatalf("fill_trie allocated %.1f (>= 1 alloc/insert)", trieAllocs)
	}
}
"#;

const HASH_PARITY_SOURCE: &str = r#"module App.Main exposing (main)

import EqHash
import Fail
import HashMap
import HashSet
import Host
import List
import Platform

type error Boom = Boom String

quiet : Failure e ->{} Unit
let quiet _ = ()

inspect_map : HashMap.HashMap EqHash.Canonical Int Int -> HashMap.HashMap EqHash.Canonical Int Int
let inspect_map m =
  let _ = HashMap.size m
  m

tail_fill_map : Int -> HashMap.HashMap EqHash.Canonical Int Int -> HashMap.HashMap EqHash.Canonical Int Int
let tail_fill_map n acc =
  if n <= 0 then
    acc
  else if n == 3 then
    tail_fill_map (n - 1) (HashMap.insert n (n * 100) acc)
  else
    tail_fill_map (n - 1) (HashMap.insert n (n * 10) acc)

fail_if_two : Int ->{; Boom} Int
let fail_if_two x =
  if x == 2 then
    Fail.fail (Boom "at-2")
  else
    x * 10

main : Unit ->{Host.Console, Async; AppError} Unit
let main () =
  let m_fl = List.fold_left (fun m i -> HashMap.insert i (i * 2) m) HashMap.empty [1, 2, 3, 4]
  let m_fr = List.fold_right (fun i m -> HashMap.insert i (i * 3) m) HashMap.empty [1, 2, 3]
  let s_fl = List.fold_left (HashSet.insert _2 _1) HashSet.empty [10, 20, 30]
  let s_rem = List.fold_left (HashSet.remove _2 _1) s_fl [20]
  let tm = tail_fill_map 5 HashMap.empty
  let mut mut_m = HashMap.empty
  let mut idx = 0
  while idx < 5 do
    mut_m = HashMap.insert idx (idx + 1) mut_m
    idx = idx + 1
  let piped =
    HashMap.empty
      |> HashMap.insert "a" 1
      |> HashMap.insert "b" 2
      |> HashMap.modify "a" (+ 9)
      |> HashMap.remove "b"
  let c1 = HashSet.insert "p" HashSet.empty
  let c2 = HashSet.insert "q" c1
  let c3 = HashSet.remove "p" c2
  let a = HashMap.insert 1 1 m_fl
  let b = HashMap.insert 99 99 a
  let snap_m = HashMap.insert 7 70 HashMap.empty
  let read_snap = fun () -> HashMap.lookup 8 snap_m
  let rec_snap = { saved = snap_m }
  let seen_unknown = inspect_map snap_m
  let after_snap = HashMap.insert 8 80 snap_m
  let fiber_seen = scope owner {
    let child = Fiber.spawn owner quiet (task { HashMap.lookup 8 snap_m })
    Fiber.join child
  }
  let orig_map = HashMap.insert 0 100 HashMap.empty
  let map_outcome =
    try
      let x1 = HashMap.insert 1 (fail_if_two 1) orig_map
      let x2 = HashMap.insert 2 (fail_if_two 2) x1
      HashMap.size x2
    with
    | Boom _ -> -1
  Platform.stdout_line
    (show
      ( HashMap.size m_fl
      , HashMap.lookup 3 m_fl
      , HashMap.lookup 2 m_fr
      , HashSet.member 10 s_rem
      , HashSet.member 20 s_rem
      , HashMap.size tm
      , HashMap.lookup 3 tm
      , HashMap.size mut_m
      , HashMap.lookup 4 mut_m
      ))
  Platform.stdout_line
    (show
      ( HashMap.lookup "a" piped
      , HashMap.lookup "b" piped
      , HashSet.member "p" c3
      , HashSet.member "q" c3
      , HashMap.lookup 99 a
      , HashMap.lookup 99 b
      ))
  Platform.stdout_line
    (show
      ( read_snap ()
      , HashMap.lookup 8 rec_snap.saved
      , HashMap.lookup 8 seen_unknown
      , fiber_seen
      , HashMap.lookup 8 after_snap
      , map_outcome
      , HashMap.size orig_map
      , HashMap.lookup 1 orig_map
      ))
"#;

#[test]
#[ignore = "needs Go"]
fn hashmap_bench_emits_transient_sessions_and_no_persistent_loop_updates() {
    let dir = project("go_transient_hashmap_bench", &[]);
    let out = dir.join("dist");
    let bench = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tools/bench/hashmap.fl");
    let build = flick(&[
        "build",
        bench.to_str().expect("utf-8 bench path"),
        "--target",
        "go",
        "--profile",
        "release",
        "--allow-tool",
        "go",
        "--out-dir",
        out.to_str().expect("utf-8 out path"),
    ]);
    assert!(
        build.status.success(),
        "hashmap.fl Go release build failed: {}",
        String::from_utf8_lossy(&build.stderr)
    );
    let emitted = fs::read_to_string(out.join("go/main/m_App_Main/m_App_Main.go"))
        .expect("m_App_Main.go exists");
    let begins = emitted.matches("flickrt.HashMapBeginString[int32]").count();
    assert_eq!(
        begins, 3,
        "expected 3 HashMapBeginString sessions (filled, updated, removed), got {begins}:\n{emitted}"
    );
    assert!(
        emitted.contains(".Set("),
        "expected in-session Set:\n{emitted}"
    );
    assert!(
        emitted.contains(".Modify("),
        "expected in-session Modify:\n{emitted}"
    );
    assert!(
        emitted.contains(".Remove("),
        "expected in-session Remove:\n{emitted}"
    );
    assert!(
        emitted.contains(".Finish()"),
        "expected session Finish:\n{emitted}"
    );
    assert!(
        !emitted.contains("flickrt.HashMapInsertString"),
        "expected no persistent HashMapInsertString in hashmap.fl:\n{emitted}"
    );
}

#[test]
#[ignore = "needs Go"]
fn emitted_transient_folds_allocate_under_one_alloc_per_insert() {
    let dir = project("go_transient_allocs", &[("Main.fl", ALLOC_TEST_SOURCE)]);
    let main_fl = dir.join("Main.fl");
    let out = dir.join("dist");
    // the sources are one package, which the Go test below joins
    let build = flick(&[
        "build",
        main_fl.to_str().expect("utf-8 main path"),
        "--target",
        "go",
        "--profile",
        "release",
        "--sources-only",
        "--out-dir",
        out.to_str().expect("utf-8 out path"),
    ]);
    assert!(
        build.status.success(),
        "Go release build failed: {}",
        String::from_utf8_lossy(&build.stderr)
    );
    let go_dir = out.join("go/main");
    let emitted = fs::read_to_string(go_dir.join("m_App_Main.go")).expect("m_App_Main.go");
    assert!(
        emitted.contains("flickrt.HashMapBeginString[int32]"),
        "fill_map must open HashMapBeginString[int32]:\n{emitted}"
    );
    assert!(
        emitted.contains("flickrt.TrieBegin[int32]"),
        "fill_trie must open TrieBegin[int32]:\n{emitted}"
    );
    // `persistent_snapshot` reads `a` after `b`, so it must stay persistent.
    let snap_fn = emitted
        .split("func F_App_Main__persistent_snapshot")
        .nth(1)
        .and_then(|rest| rest.split("\nfunc ").next())
        .expect("persistent_snapshot emitted");
    assert!(
        !snap_fn.contains("HashMapBegin"),
        "persistent_snapshot must not use a transient session:\n{snap_fn}"
    );
    fs::write(go_dir.join("transient_allocs_test.go"), ALLOC_GO_TEST).expect("write go test");
    let test_out = Command::new("go")
        .args(["test", "-v", "-run", "TestEmittedTransientFoldAllocs", "."])
        .current_dir(&go_dir)
        .output()
        .expect("go test runs");
    assert!(
        test_out.status.success(),
        "go test failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&test_out.stdout),
        String::from_utf8_lossy(&test_out.stderr)
    );
    eprintln!("{}", String::from_utf8_lossy(&test_out.stdout));
}

#[test]
#[ignore = "needs Go"]
fn hashmap_and_hashset_transient_sessions_match_across_js_and_go() {
    let expected = "(4, Some 6, Some 6, true, false, 5, Some 300, 5, Some 5)\n\
                    (Some 10, None, false, true, None, Some 99)\n\
                    (None, None, None, None, Some 80, -1, 1, None)\n";
    let dir = project(
        "go_transient_hash_parity",
        &[("flick.toml", APP), ("src/App/Main.fl", HASH_PARITY_SOURCE)],
    );
    for (target, profile) in [
        ("js", "debug"),
        ("js", "release"),
        ("go", "debug"),
        ("go", "release"),
    ] {
        let ran = flick_in(
            &dir,
            &["run", "--quiet", "--target", target, "--profile", profile],
        );
        assert!(
            ran.status.success(),
            "run failed ({target}, {profile}): {}",
            String::from_utf8_lossy(&ran.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&ran.stdout),
            expected,
            "stdout mismatch ({target}, {profile})"
        );
    }
}
