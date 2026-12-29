//! Issue #1782 tests: typed `HashMap` / `HashSet` Go codegen, zero-`ListFromGo`
//! `insert_many`/`from_list`, allocation-free `Opt` lookups, comparable struct/tuple
//! HAMT keys, custom `EqHash.with` and custom `instance Eq`/`Hash` soundness,
//! streaming traversals, and `#1890` reachability hygiene.

use super::specialize::SpecializeConfig;
use super::specialize_tests::{build_go_program, build_go_with, run_emitted_go};
use crate::build::Artifact;

fn find_go<'a>(artifacts: &'a [Artifact], suffix: &str) -> &'a str {
    artifacts
        .iter()
        .find_map(|a| a.path.ends_with(suffix).then_some(a.contents.as_str()))
        .unwrap_or_else(|| {
            let paths: Vec<_> = artifacts.iter().map(|a| a.path.as_str()).collect();
            panic!("missing `{suffix}` in {paths:?}")
        })
}

fn flickrt_names(artifacts: &[Artifact]) -> Vec<&str> {
    artifacts
        .iter()
        .filter_map(|a| a.path.split("/flickrt/").nth(1))
        .collect()
}

#[test]
fn insert_many_bench_drops_list_from_go_and_uses_typed_int_hamt() {
    let src = include_str!("../../../../tools/bench/insert_many.fl");
    let (rel_art, rel_diags, reports) = build_go_with(src, &[], true, &SpecializeConfig::default());
    assert!(rel_diags.is_empty(), "release diagnostics: {rel_diags:#?}");
    assert_eq!(reports.len(), 1);

    let main_go = find_go(&rel_art, "m_App_Main.go");
    for required in [
        "flickrt.EqHashInt",
        "flickrt.HashMapFromListIntSlice",
        "flickrt.HashMapSetManyIntSlice",
        "flickrt.HashMapGetInt[int32]",
    ] {
        assert!(
            main_go.contains(required),
            "insert_many.fl missing `{required}`:\n{main_go}"
        );
    }
    for forbidden in [
        "ListFromGo",
        "Box_Tup_",
        "UnwrapSome",
        "F_HashMap__lookup",
        "F_HashMap__from_list",
        "F_HashMap__insert_many",
    ] {
        assert!(
            !main_go.contains(forbidden),
            "insert_many.fl unexpectedly contains `{forbidden}`:\n{main_go}"
        );
    }
    let app_convs: Vec<_> = reports[0]
        .list_conversions
        .iter()
        .filter(|c| c.module == "App.Main")
        .collect();
    assert!(
        app_convs.is_empty(),
        "insert_many.fl still recorded list conversions in App.Main: {app_convs:#?}"
    );

    let (dbg_art, dbg_diags) = build_go_program(src, false);
    assert!(dbg_diags.is_empty(), "debug diagnostics: {dbg_diags:#?}");
    let rel_out = run_emitted_go(&rel_art);
    let dbg_out = run_emitted_go(&dbg_art);
    assert_eq!(rel_out.trim(), dbg_out.trim());
    assert!(!rel_out.trim().is_empty());
}

#[test]
fn hashmap_bench_uses_typed_string_hamt_and_streaming_reduce() {
    let src = include_str!("../../../../tools/bench/hashmap.fl");
    let (rel_art, rel_diags) = build_go_program(src, true);
    assert!(rel_diags.is_empty(), "release diagnostics: {rel_diags:#?}");
    let main_go = find_go(&rel_art, "m_App_Main.go");

    for required in [
        "flickrt.HashMapEmptyString[int32]()",
        "flickrt.HashMapBeginString[int32]",
        ".Set(",
        ".Remove(",
        ".Finish()",
        "flickrt.HashMapGetString[int32]",
        ".Modify(",
        "flickrt.HashMapReduceString[int32, int32]",
    ] {
        assert!(
            main_go.contains(required),
            "hashmap.fl missing `{required}`:\n{main_go}"
        );
    }
    for forbidden in [
        "HashMapEmptyDirect",
        "UnwrapSome",
        "F_HashMap__lookup",
        "F_HashMap__modify",
        "F_HashMap__reduce",
    ] {
        assert!(
            !main_go.contains(forbidden),
            "hashmap.fl unexpectedly contains `{forbidden}`:\n{main_go}"
        );
    }

    let (dbg_art, dbg_diags) = build_go_program(src, false);
    assert!(dbg_diags.is_empty(), "debug diagnostics: {dbg_diags:#?}");
    let rel_out = run_emitted_go(&rel_art);
    let dbg_out = run_emitted_go(&dbg_art);
    assert_eq!(rel_out.trim(), dbg_out.trim());
    assert!(!rel_out.trim().is_empty());
}

#[test]
fn classes_bench_uses_comparable_tuple_hamt_without_key_boxing() {
    let src = include_str!("../../../../tools/bench/classes.fl");
    let (rel_art, rel_diags) = build_go_program(src, true);
    assert!(rel_diags.is_empty(), "release diagnostics: {rel_diags:#?}");
    let main_go = find_go(&rel_art, "m_App_Main.go");

    for required in [
        "flickrt.HashMapEmptyComparable[",
        "flickrt.HashMapBeginComparable[",
        ".Set(",
        ".Finish()",
        "Hash_Tup_",
    ] {
        assert!(
            main_go.contains(required),
            "classes.fl missing `{required}`:\n{main_go}"
        );
    }
    for forbidden in ["HashMapEmptyDirect", "F_HashMap__insert"] {
        assert!(
            !main_go.contains(forbidden),
            "classes.fl unexpectedly contains `{forbidden}`:\n{main_go}"
        );
    }

    let (dbg_art, dbg_diags) = build_go_program(src, false);
    assert!(dbg_diags.is_empty(), "debug diagnostics: {dbg_diags:#?}");
    assert_eq!(
        run_emitted_go(&rel_art).trim(),
        run_emitted_go(&dbg_art).trim()
    );
}

const TYPED_HASHMAP_HASHSET_SRC: &str = r#"module App.Main exposing (main)

import EqHash
import HashMap
import HashSet
import Host
import List
import Option
import Platform
import String

type alias Pair = { a : Int; b : String }

type Color = Red | Green | Blue
  deriving Eq, Hash, Show

// Custom Eq/Hash on a comparable ADT: compares mod 3, so typed comparable
// HAMT must NOT bypass this custom instance!
type ModKey = ModKey Int

instance Eq ModKey =
  let eq a b =
    match (a, b) with
    | (ModKey x, ModKey y) -> x % 3 == y % 3

instance Hash ModKey =
  let hash k =
    match k with
    | ModKey x -> hash (x % 3)

main : Unit ->{Host.Console; AppError} Unit
let main () =
  // 1. All OptRepr value families (Int, Bool, String, BigInt, Record, ADT, Tuple, List, Option, Ordering)
  let m_bool = HashMap.empty |> HashMap.insert 1 false |> HashMap.insert 2 true
  let r_bool =
    show (HashMap.lookup 1 m_bool) ++ "," ++ show (HashMap.lookup 2 m_bool) ++ "," ++ show (HashMap.lookup 3 m_bool)

  let m_rec = HashMap.empty |> HashMap.insert "p" { a = 7; b = "hi" }
  let r_rec =
    match HashMap.lookup "p" m_rec with
    | Some p -> show p.a ++ p.b
    | None -> "none"

  let m_adt = HashMap.empty |> HashMap.insert 1 Green
  let r_adt = show (HashMap.lookup 1 m_adt) ++ "," ++ show (HashMap.lookup 2 m_adt)

  let m_tup = HashMap.empty |> HashMap.insert "t" (10, "x")
  let r_tup = show (HashMap.lookup "t" m_tup)

  let m_list = HashMap.empty |> HashMap.insert 1 [1, 2, 3]
  let r_list = show (HashMap.lookup 1 m_list)

  let m_nested = HashMap.empty |> HashMap.insert 1 None |> HashMap.insert 2 (Some 9)
  let r_nested =
    show (HashMap.lookup 1 m_nested) ++ "," ++ show (HashMap.lookup 2 m_nested) ++ "," ++ show (HashMap.lookup 3 m_nested)

  let m_ord = HashMap.empty |> HashMap.insert 1 LT
  let r_ord = show (HashMap.lookup 1 m_ord)

  let m_big = HashMap.empty |> HashMap.insert 1 123456789012345678901234567890n
  let r_big = show (HashMap.lookup 1 m_big)

  // 2. remove_many, has, streaming some/every/find_first/flat_map/reduce
  let m_ops =
    HashMap.from_list EqHash.canonical [(1, 10), (2, 20), (3, 30), (4, 40)]
      |> HashMap.remove_many [2, 4]
  let r_ops =
    show (HashMap.has 1 m_ops)
      ++ ","
      ++ show (HashMap.has 2 m_ops)
      ++ ","
      ++ show (HashMap.some (fun v _ -> v == 30) m_ops)
      ++ ","
      ++ show (HashMap.every (fun v _ -> v > 0) m_ops)
      ++ ","
      ++ show (HashMap.reduce 0 (fun acc v k -> acc + v + k) m_ops)

  // 3. Custom EqHash.with must preserve custom semantics across typed call sites
  let r_custom_w =
    EqHash.with
      (fun a b -> String.to_lower a == String.to_lower b)
      (fun s -> hash (String.to_lower s))
      (fun w ->
        let m =
          HashMap.from_list w [("Abc", 1), ("ABC", 2)]
            |> HashMap.insert "aBc" 5
            |> HashMap.modify "abc" (+ 10)
        show (HashMap.size m) ++ ":" ++ show (Option.with_default 0 (HashMap.lookup "ABC" m))
      )

  // 4. Custom Eq/Hash instance on comparable ADT
  let m_mod =
    HashMap.empty
      |> HashMap.insert (ModKey 1) 10
      |> HashMap.insert (ModKey 4) 40
      |> HashMap.insert (ModKey 2) 20
  let r_mod =
    show (HashMap.size m_mod) ++ ":" ++ show (Option.with_default 0 (HashMap.lookup (ModKey 7) m_mod))

  // 5. Non-comparable keys: Float (-0.0 == 0.0), from_list/insert_many with Dynamic key + scalar val, List Int
  let m_flt =
    HashMap.from_list EqHash.canonical [(0.0, "a"), (0.0 - 0.0, "b")]
      |> HashMap.insert_many [(1.5, "c")]
  let m_listk = HashMap.empty |> HashMap.insert [1, 2] 99
  let r_noncomp =
    show (HashMap.size m_flt)
      ++ ":"
      ++ Option.with_default "" (HashMap.lookup 0.0 m_flt)
      ++ ":"
      ++ show (Option.with_default 0 (HashMap.lookup [1, 2] m_listk))

  // 6. Typed HashSet + streaming subset/some/every/map/reduce
  let s1 = HashSet.from_list EqHash.canonical [1, 2, 3, 2] |> HashSet.insert 4 |> HashSet.remove 1
  let s2 = HashSet.empty |> HashSet.insert 2 |> HashSet.insert 3
  let s_pair = HashSet.empty |> HashSet.insert (1, Green) |> HashSet.insert (2, Blue)
  let r_set =
    show (HashSet.size s1)
      ++ ","
      ++ show (HashSet.member 4 s1)
      ++ ","
      ++ show (HashSet.is_subset s1 s2)
      ++ ","
      ++ show (HashSet.some (== 3) s1)
      ++ ","
      ++ show (HashSet.every (> 1) s1)
      ++ ","
      ++ show (HashSet.member (1, Green) s_pair)

  Platform.stdout_line
    (String.join
      " | "
      [r_bool, r_rec, r_adt, r_tup, r_list, r_nested, r_ord, r_big, r_ops, r_custom_w, r_mod, r_noncomp, r_set])
"#;

#[test]
fn typed_hashmap_and_hashset_cover_opt_reprs_custom_witness_custom_instance_and_non_comparable_keys()
 {
    let (rel_art, rel_diags) = build_go_program(TYPED_HASHMAP_HASHSET_SRC, true);
    assert!(rel_diags.is_empty(), "release diagnostics: {rel_diags:#?}");
    let (dbg_art, dbg_diags) = build_go_program(TYPED_HASHMAP_HASHSET_SRC, false);
    assert!(dbg_diags.is_empty(), "debug diagnostics: {dbg_diags:#?}");

    let main_go = find_go(&rel_art, "m_App_Main.go");
    assert!(
        !main_go.contains("F_HashMap__lookup"),
        "expected all HashMap.lookup calls to use typed Opt helpers:\n{main_go}"
    );
    assert!(
        main_go.contains("flickrt.HashMapGetIntBool"),
        "expected OptBool lookup helper:\n{main_go}"
    );
    assert!(
        main_go.contains("flickrt.HashMapGetIntRef"),
        "expected OptRef lookup helper:\n{main_go}"
    );
    assert!(
        main_go.contains("flickrt.HashMapGetStringUnbox[R_a_b_"),
        "expected typed Opt[Record] lookup helper:\n{main_go}"
    );
    assert!(
        main_go.contains("flickrt.HashSetFromListIntSlice"),
        "expected HashSetFromListIntSlice:\n{main_go}"
    );

    let expected = "Some false,Some true,None | 7hi | Some Green,None | Some (10, \"x\") | Some [1, 2, 3] | Some None,Some (Some 9),None | Some LT | Some 123456789012345678901234567890n | true,false,true,true,44 | 1:15 | 2:40 | 2:b:99 | 3,true,true,true,true,true";
    assert_eq!(run_emitted_go(&rel_art).trim(), expected);
    assert_eq!(run_emitted_go(&dbg_art).trim(), expected);
}

#[test]
fn reachability_hygiene_isolates_hashmap_and_hashset_runtime_files() {
    let plain_src = r"module App.Main exposing (main)

import Host
import List
import Platform

main : Unit ->{Host.Console} Unit
let main () =
  let xs = List.map (+ 1) [1, 2, 3]
  Platform.stdout_line (show xs)
";
    let (plain_art, plain_diags) = build_go_program(plain_src, true);
    assert!(
        plain_diags.is_empty(),
        "plain diagnostics: {plain_diags:#?}"
    );
    let reached_plain = flickrt_names(&plain_art);
    for forbidden in [
        "hamt.go",
        "hamt_typed.go",
        "hamt_typed_transient.go",
        "hash.go",
        "hash_codec.go",
        "hashmap.go",
        "hashmap_typed.go",
        "hashmap_typed_get.go",
        "hashmap_typed_bulk.go",
        "hashset_typed.go",
        "tx_hash.go",
    ] {
        assert!(
            !reached_plain.contains(&forbidden),
            "plain program unexpectedly reached `{forbidden}`: {reached_plain:?}"
        );
    }

    let set_only_src = r"module App.Main exposing (main)

import HashSet
import Host
import Platform

main : Unit ->{Host.Console} Unit
let main () =
  let s = HashSet.empty |> HashSet.insert 1 |> HashSet.insert 2
  Platform.stdout_line (show (HashSet.member 2 s))
";
    let (set_art, set_diags) = build_go_program(set_only_src, true);
    assert!(set_diags.is_empty(), "set diagnostics: {set_diags:#?}");
    let reached_set = flickrt_names(&set_art);
    assert!(
        reached_set.contains(&"hashset_typed.go") && reached_set.contains(&"hamt_typed.go"),
        "HashSet-only program missing typed set files: {reached_set:?}"
    );
    for forbidden in [
        "hashmap.go",
        "hashmap_typed.go",
        "hashmap_typed_get.go",
        "hashmap_typed_bulk.go",
        "tx_hash.go",
    ] {
        assert!(
            !reached_set.contains(&forbidden),
            "HashSet-only program unexpectedly reached `{forbidden}`: {reached_set:?}"
        );
    }
    assert_eq!(run_emitted_go(&set_art).trim(), "true");
}
