//! Issue #1050 tests: unboxed `[]T` concrete lists on Go across `lists.fl`,
//! `List.map` 1-allocation `testing.AllocsPerRun` check, `List.map .a.b.c`
//! direct struct field reads without `flickrt.Field`, `#743` fallback round-trip
//! and conversion-site reporting, and `List.sort` / `List.sort_by` stability.

use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::{self, Command};
use std::sync::atomic::{AtomicUsize, Ordering};

use super::ListConvDirection;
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

fn fn_block<'a>(src: &'a str, header_prefix: &str) -> &'a str {
    let start = src
        .find(header_prefix)
        .unwrap_or_else(|| panic!("missing `{header_prefix}` in:\n{src}"));
    let rest = &src[start..];
    let end = rest
        .find("\n}\n")
        .map_or(rest.len(), |idx| idx + "\n}\n".len());
    &rest[..end]
}

struct TempDirGuard(PathBuf);

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run_go_test_in_emitted(artifacts: &[Artifact], test_go_name: &str, test_go_src: &str) -> String {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let id = NEXT.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!("flick-go-list1050-{}-{id}", process::id()));
    let _guard = TempDirGuard(dir.clone());
    for art in artifacts {
        let full = dir.join(&art.path);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).expect("mkdir");
        }
        fs::write(&full, &art.contents).expect("write artifact");
    }
    let mod_dir = dir.join("go/main");
    fs::write(mod_dir.join(test_go_name), test_go_src).expect("write _test.go");
    let out = Command::new("go")
        .args(["test", "-v", "."])
        .current_dir(&mod_dir)
        .env("GOTOOLCHAIN", "local")
        .env("CGO_ENABLED", "0")
        .output()
        .expect("spawn `go test`");
    assert!(
        out.status.success(),
        "`go test` failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    String::from_utf8(out.stdout).expect("utf-8 stdout")
}

#[test]
fn ac1_lists_bench_round_has_zero_value_slices_and_list_map_is_one_alloc() {
    let lists_src = include_str!("../../../../tools/bench/lists.fl");
    let (rel_art, rel_diags, reports) =
        build_go_with(lists_src, &[], true, &SpecializeConfig::default());
    assert!(rel_diags.is_empty(), "release diagnostics: {rel_diags:#?}");
    assert_eq!(reports.len(), 1);

    let main_go = find_go(&rel_art, "m_App_Main.go");
    for fn_hdr in ["func F_App_Main__round(", "func F_App_Main__rounds("] {
        let blk = fn_block(main_go, fn_hdr);
        assert!(
            !blk.contains("[]flickrt.Value") && !blk.contains("flickrt.Value"),
            "`{fn_hdr}` in lists.fl still mentions flickrt.Value:\n{blk}"
        );
    }
    if let Some(list_core) = rel_art.iter().find_map(|a| {
        a.path
            .ends_with("m_List_Core.go")
            .then_some(a.contents.as_str())
    }) {
        assert!(
            !list_core.contains("[]flickrt.Value"),
            "m_List_Core.go in lists.fl release build still contains []flickrt.Value:\n{list_core}"
        );
    }
    let own_convs: Vec<_> = reports[0]
        .list_conversions
        .iter()
        .filter(|c| c.module == "App.Main")
        .collect();
    assert!(
        own_convs.is_empty(),
        "expected 0 boundary conversions in lists.fl App.Main, got: {own_convs:?}"
    );

    // Verify 1-allocation `List.map` over 1,000 `Int`s and 0-allocation tail loop on emitted Go.
    let alloc_prog = r"module App.Main exposing (main, step, map_fn, map_lambda, sum_loop)

import List
import Host
import Platform

step : Int -> Int
let step x = x * 2 + 1

map_fn : Int -> List Int -> List Int
let map_fn n xs = if n <= 1 then List.map step xs else map_fn (n - 1) xs

map_lambda : Int -> List Int -> List Int
let map_lambda n xs = if n <= 1 then List.map (_ * 3 - 1) xs else map_lambda (n - 1) xs

sum_loop : Int -> List Int -> Int
let sum_loop acc xs =
  match xs with
  | [] -> acc
  | [h, ...t] -> sum_loop (acc + h) t

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let xs = List.range 0 1000
  Platform.stdout_line (show (sum_loop 0 (map_fn 1 xs) + sum_loop 0 (map_lambda 1 xs)))
";
    let (alloc_art, alloc_diags) = build_go_program(alloc_prog, true);
    assert!(alloc_diags.is_empty(), "{alloc_diags:#?}");
    let alloc_test_go = r#"package main

import (
	"testing"
	"flick.app/flickrt"
)

var sinkSlice []int32
var sinkInt int32

func TestEmittedListMapOneAllocAndTailLoopZeroAlloc(t *testing.T) {
	var fb flickrt.Fiber
	xs := make([]int32, 1000)
	for i := range xs {
		xs[i] = int32(i)
	}
	allocsFn := testing.AllocsPerRun(100, func() {
		sinkSlice = F_App_Main__map_fn(&fb, 1, xs)
	})
	if allocsFn != 1 {
		t.Fatalf("F_App_Main__map_fn over 1000 int32s: got %v allocs, want 1", allocsFn)
	}
	allocsLambda := testing.AllocsPerRun(100, func() {
		sinkSlice = F_App_Main__map_lambda(&fb, 1, xs)
	})
	if allocsLambda != 1 {
		t.Fatalf("F_App_Main__map_lambda over 1000 int32s: got %v allocs, want 1", allocsLambda)
	}
	allocsTail := testing.AllocsPerRun(100, func() {
		sinkInt = F_App_Main__sum_loop(&fb, 0, xs)
	})
	if allocsTail != 0 {
		t.Fatalf("F_App_Main__sum_loop over 1000 int32s: got %v allocs, want 0", allocsTail)
	}
}
"#;
    let out = run_go_test_in_emitted(&alloc_art, "alloc_check_test.go", alloc_test_go);
    assert!(out.contains("PASS"), "{out}");
}

#[test]
fn ac2_projection_map_over_closed_records_reads_fields_directly_without_flickrt_field() {
    let src = r#"module App.Main exposing (main, project_abc)

import List
import Host
import Platform

type alias Leaf = { c : Int }
type alias Mid = { b : Leaf; tag : String }
type alias Row = { a : Mid; id : Int }

project_abc : List Row -> List Int
let project_abc rows = List.map .a.b.c rows

main : Unit ->{Host.Arguments, Host.Console; AppError} Unit
let main () =
  let n = List.length (Platform.args ())
  let rows = [
    { id = 1; a = { tag = "x"; b = { c = n + 10 } } },
    { id = 2; a = { tag = "y"; b = { c = n + 32 } } },
  ]
  Platform.stdout_line (show (project_abc rows))
"#;
    // rows read at run time keep the release evaluator from computing the map
    let (rel_art, rel_diags) = build_go_program(src, true);
    assert!(rel_diags.is_empty(), "{rel_diags:#?}");
    let main_go = find_go(&rel_art, "m_App_Main.go");
    let proj_fn = fn_block(main_go, "func F_App_Main__project_abc(");
    assert!(
        !proj_fn.contains("flickrt.Field") && !proj_fn.contains("[]flickrt.Value"),
        "project_abc still uses flickrt.Field or []flickrt.Value:\n{proj_fn}"
    );
    assert!(
        proj_fn.contains(".F0.F0.F0"),
        "expected chained direct struct field access `.F0.F0.F0` in:\n{proj_fn}"
    );

    for (name, bench_src) in [
        (
            "projection_depth1",
            include_str!("../../../../tools/bench/projection_depth1.fl"),
        ),
        (
            "projection_depth3",
            include_str!("../../../../tools/bench/projection_depth3.fl"),
        ),
        (
            "projection_depth8",
            include_str!("../../../../tools/bench/projection_depth8.fl"),
        ),
        (
            "projection_sites",
            include_str!("../../../../tools/bench/projection_sites.fl"),
        ),
    ] {
        let (art, diags) = build_go_program(bench_src, true);
        assert!(diags.is_empty(), "{name}: {diags:#?}");
        let go = find_go(&art, "m_App_Main.go");
        assert!(
            !go.contains("flickrt.Field(") && !go.contains("[]flickrt.Value"),
            "{name} still emits flickrt.Field or []flickrt.Value:\n{go}"
        );
    }

    let (dbg_art, dbg_diags) = build_go_program(src, false);
    assert!(dbg_diags.is_empty(), "{dbg_diags:#?}");
    assert_eq!(run_emitted_go(&rel_art).trim(), "[10, 32]");
    assert_eq!(run_emitted_go(&dbg_art).trim(), "[10, 32]");
}

const POLY_LIST_FFI_GO: &str = r#"package main

import "flick.app/flickrt"

func PolyReverseErased(_ *flickrt.Fiber, v flickrt.Value) flickrt.Value {
	in := flickrt.List(v)
	out := make([]flickrt.Value, len(in))
	for i, elem := range in {
		out[len(in)-1-i] = elem
	}
	return out
}
"#;

#[test]
fn ac3_fallback_743_preserves_elements_order_show_json_and_records_conversions() {
    let src = r#"module App.Main exposing (main)

import List
import String
import Codec
import Schema
import Json
import Host
import Platform

type alias Item = { sku : String; qty : Int }
  deriving Schema

poly_rev : List a -> List a
foreign pure poly_rev from "./poly_list_ffi.mjs" "PolyReverseErased"

higher_rank : (forall a. List a -> List a) -> List Int -> List Item -> (List Int, List Item)
let higher_rank f nums items = (f nums, f items)

type AnyShown =
  | Show a => AnyShown a : AnyShown

render_any : AnyShown -> String
let render_any v =
  match v with
  | AnyShown x -> show x

encode_items : List Item -> String
let encode_items items =
  match Codec.encode_result (Codec.json (Schema.list Item.schema)) items with
  | Ok json -> Json.stringify json
  | Err _ -> "err"

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let items = [{ sku = "a"; qty = 1 }, { sku = "b"; qty = 2 }]
  let (r_nums, r_items) = higher_rank List.reverse [10, 20, 30] items
  let f_nums = poly_rev r_nums
  let gadt_s = render_any (AnyShown f_nums)
  let out =
    String.join "|" [
      show f_nums,
      show r_items,
      encode_items r_items,
      gadt_s,
    ]
  Platform.stdout_line out
"#;
    let extra = [("src/App/poly_list_ffi.go", POLY_LIST_FFI_GO)];
    let (rel_art, rel_diags, reports) =
        build_go_with(src, &extra, true, &SpecializeConfig::default());
    assert!(rel_diags.is_empty(), "{rel_diags:#?}");
    assert_eq!(reports.len(), 1);
    let convs = &reports[0].list_conversions;
    assert!(
        convs.iter().any(|c| {
            c.module == "App.Main"
                && c.direction == ListConvDirection::Box
                && c.slice_type == "[]int32"
                && c.span.is_some()
        }),
        "expected Box []int32 conversion site in App.Main, got: {convs:?}"
    );
    assert!(
        convs.iter().any(|c| {
            c.module == "App.Main"
                && c.direction == ListConvDirection::Unbox
                && c.slice_type == "[]int32"
                && c.span.is_some()
        }),
        "expected Unbox []int32 conversion site in App.Main, got: {convs:?}"
    );

    let (dbg_art, dbg_diags, _) = build_go_with(src, &extra, false, &SpecializeConfig::default());
    assert!(dbg_diags.is_empty(), "{dbg_diags:#?}");
    let expected = "[10, 20, 30]|[{ qty = 2, sku = \"b\" }, { qty = 1, sku = \"a\" }]|[{\"qty\":2,\"sku\":\"b\"},{\"qty\":1,\"sku\":\"a\"}]|[10, 20, 30]";
    assert_eq!(run_emitted_go(&rel_art).trim(), expected);
    assert_eq!(run_emitted_go(&dbg_art).trim(), expected);
}

#[test]
fn ac4_typed_list_sort_and_sort_by_are_stable_across_debug_and_release() {
    let src = r#"module App.Main exposing (main)

import List
import Host
import Platform

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let pairs = [(2, "a"), (1, "b"), (2, "c"), (1, "d"), (2, "e"), (1, "f")]
  let sorted = List.sort_by (fun (k1, _) (k2, _) -> compare k1 k2) pairs
  Platform.stdout_line (show sorted)
"#;
    let (rel_art, rel_diags) = build_go_program(src, true);
    let (dbg_art, dbg_diags) = build_go_program(src, false);
    assert!(rel_diags.is_empty() && dbg_diags.is_empty());
    let expected = "[(1, \"b\"), (1, \"d\"), (1, \"f\"), (2, \"a\"), (2, \"c\"), (2, \"e\")]";
    assert_eq!(run_emitted_go(&rel_art).trim(), expected);
    assert_eq!(run_emitted_go(&dbg_art).trim(), expected);
}

#[test]
fn ac5_debug_and_release_give_identical_stdout_across_list_and_projection_corpus() {
    let scaled_lists = include_str!("../../../../tools/bench/lists.fl")
        .replace("let size = 200000", "let size = 500");
    let scaled_proj3 = include_str!("../../../../tools/bench/projection_depth3.fl")
        .replace("let total = 4000000", "let total = 400")
        .replace("100000", "200");
    let scaled_classes = include_str!("../../../../tools/bench/classes.fl")
        .replace("let size = 200000", "let size = 200");
    let scaled_json = include_str!("../../../../tools/bench/json.fl")
        .replace("List.range 0 5000", "List.range 0 50");

    for (label, src) in [
        ("lists", scaled_lists.as_str()),
        ("projection_depth3", scaled_proj3.as_str()),
        ("classes", scaled_classes.as_str()),
        ("json", scaled_json.as_str()),
    ] {
        let (rel_art, rel_diags) = build_go_program(src, true);
        let (dbg_art, dbg_diags) = build_go_program(src, false);
        assert!(
            rel_diags.is_empty() && dbg_diags.is_empty(),
            "{label} diagnostics: rel={rel_diags:#?} dbg={dbg_diags:#?}"
        );
        let rel_out = run_emitted_go(&rel_art);
        let dbg_out = run_emitted_go(&dbg_art);
        assert_eq!(rel_out, dbg_out, "{label} debug vs release stdout mismatch");
    }
}

#[test]
fn a_fold_of_a_typed_list_through_its_foldable_instance_runs_the_slice_fold() {
    let src = "module App.Main exposing (main)\n\nimport List\nimport Std.Base exposing (fold)\nimport Host\n\
               import Platform\n\ntotal : List Int -> Int\n\
               let total xs = fold (fun acc x -> acc * 2 + x) 0 (List.reverse xs)\n\n\
               main : Unit ->{Host.Console; AppError} Unit\n\
               let main () = Platform.stdout_line (show (total [1, 2, 3]))\n";
    let (artifacts, diags) = build_go_program(src, true);
    assert!(diags.is_empty(), "{diags:?}");
    // the instance is `std`'s, in `Std.Base`, and the code of the method for
    // `Int` belongs to the module that calls it
    let main = find_go(&artifacts, "m_App_Main.go");
    assert!(main.contains("flickrt.ListFoldSlice("), "{main}");
}

/// Issue #1843: an `Option` of a fixed-width scalar carries a boxed payload
/// while the list stays a typed slice, so `filter_map`, `find`, `find_last`
/// and `get` convert between the two instead of emitting Go that does not compile.
#[test]
fn option_of_a_fixed_width_scalar_unwraps_into_and_out_of_a_typed_slice() {
    let src = r#"module App.Main exposing (main)

import Int64
import Int8
import List
import Option
import Host
import Platform

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let xs = List.filter_map Int64.parse ["1", "x", "20"]
  Platform.stdout_line (show (List.length (List.filter_map Int64.parse ["1", "2"])))
  Platform.stdout_line (show (List.filter_map (fun _ -> Some 5i8) ["a"]))
  Platform.stdout_line (show (List.find (> 1i64) xs, List.find_last (< 9i64) xs))
  Platform.stdout_line (show (List.at 1 xs, List.at 2 xs))
  Platform.stdout_line (show (Option.with_default 0i64 (List.at 1 (List.sort [3i64, 1i64, 2i64]))))
"#;
    let expected = "2\n[5]\n(Some 20, Some 1)\n(Some 20, None)\n2";
    for release in [false, true] {
        let (art, diags) = build_go_program(src, release);
        assert!(diags.is_empty(), "{diags:#?}");
        assert_eq!(run_emitted_go(&art).trim(), expected, "release={release}");
    }
}
