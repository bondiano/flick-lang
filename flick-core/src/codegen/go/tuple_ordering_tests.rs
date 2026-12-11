//! Codegen and runtime allocation tests for by-value concrete tuples and
//! `Ordering` (`int8`) on Go (`#1045`).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{self, Command};
use std::sync::atomic::{AtomicUsize, Ordering as AtomicOrdering};
use std::{env, fs, iter};

use flick_backend_support::opt::InlineCost;
use flick_backend_support::opt::eval::ReviewedPrimitives;
use flick_ir::Module;

use super::tests::{build, run_fixture};
use super::{GoInlineCost, Input, Output, RUNTIME, go, go_mod};
use crate::build::builtin_modules;
use crate::build::go::bindings;
use crate::codegen::Known;
use crate::ir::lang_items;
use crate::ir::tests::check_text;
use crate::opt;
use crate::types;

static NEXT_TMP_ID: AtomicUsize = AtomicUsize::new(0);

fn file<'a>(files: &'a [(String, String)], suffix: &str) -> &'a str {
    files
        .iter()
        .find_map(|(name, content)| name.ends_with(suffix).then_some(content.as_str()))
        .unwrap_or_else(|| panic!("missing `{suffix}`"))
}

fn fn_body<'a>(go_src: &'a str, full_name: &str) -> &'a str {
    let start = go_src
        .find(&format!("func {full_name}("))
        .unwrap_or_else(|| panic!("missing `{full_name}`:\n{go_src}"));
    let rest = &go_src[start..];
    let end = rest
        .find("\n}\n")
        .map_or(rest.len(), |idx| idx + "\n}\n".len());
    &rest[..end]
}

fn builtin_generic(owner: &str, name: &str) -> Option<opt::Generic> {
    let ir = builtin_modules().iter().find(|m| m.name == owner)?;
    let iface = types::builtins().iter().find(|i| i.module == owner)?;
    opt::names_only(ir, name, &|n| iface.exports_value(n))
}

fn builtin_arity(owner: &str, name: &str) -> Option<usize> {
    let ir = builtin_modules().iter().find(|m| m.name == owner)?;
    (ir.items.iter().filter_map(opt::arity)).find_map(|(n, a)| (n == name).then_some(a))
}

fn build_release(src: &str) -> Output {
    let (raw_ir, iface) = check_text("App", src).expect("typechecks and lowers");
    let mut ir = raw_ir.clone();
    let builtins: Vec<&Module> = builtin_modules().iter().collect();
    let table = lang_items();
    let lang = Known::of(&table);
    let go_bindings = bindings();
    let is_builtin = |owner: &str| owner != "App";
    let all_modules: Vec<Module> = iter::once(raw_ir.clone())
        .chain(builtins.iter().copied().cloned())
        .collect();
    let primitives = ReviewedPrimitives::build(
        &all_modules,
        &is_builtin,
        &lang,
        &|module, foreign, prim| go_bindings.allows_primitive(module, foreign, prim),
    );
    let go_cost = GoInlineCost::new(&lang, &[&raw_ir], &builtins, go_bindings);
    let cost_ref: &dyn InlineCost = &go_cost;
    let exported = |name: &str| iface.exports_value(name);
    opt::optimize_with_cost(
        &mut ir,
        &[],
        &exported,
        &builtin_generic,
        &builtin_generic,
        &builtin_arity,
        &primitives,
        cost_ref,
    );
    let out = go(&Input {
        own: &[&ir],
        builtins: &builtins,
        entry: &ir.name,
        suites: &[],
        test: false,
        paths: &BTreeMap::new(),
        lines: &[],
        sources: &[],
        foreign: &BTreeMap::new(),
        bindings: go_bindings,
        lang: &lang,
    });
    assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
    out
}

fn write_go_project(out: &Output, extra_files: &[(&str, &str)]) -> PathBuf {
    let id = NEXT_TMP_ID.fetch_add(1, AtomicOrdering::Relaxed);
    let dir = env::temp_dir().join(format!("flick-go-1045-{}-{id}", process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("flickrt")).expect("mkdir flickrt");
    fs::write(dir.join("go.mod"), go_mod(&[])).expect("write go.mod");
    for (rel, contents) in &out.files {
        let dest = dir.join(rel);
        if let Some(parent) = dest.parent() {
            fs::create_dir_all(parent).expect("mkdir parent");
        }
        fs::write(dest, contents).expect("write emitted go");
    }
    for (rel, contents) in RUNTIME {
        let dest = dir.join("flickrt").join(rel);
        if let Some(parent) = dest.parent() {
            fs::create_dir_all(parent).expect("mkdir runtime parent");
        }
        fs::write(dest, contents).expect("write runtime go");
    }
    for (rel, contents) in extra_files {
        fs::write(dir.join(rel), contents).expect("write extra go");
    }
    dir
}

fn run_go(dir: &Path) -> String {
    let out = run_fixture(dir, &[("CGO_ENABLED", "0")]);
    output_text(dir, &out)
}

fn output_text(dir: &Path, out: &process::Output) -> String {
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    let _ = fs::remove_dir_all(dir);
    assert!(
        out.status.success(),
        "Go fixture failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    stdout
}

#[test]
fn swap_compiles_to_value_struct_with_zero_allocs() {
    let src = r#"module App exposing (main, swap, cmp_int)

import Host
import Platform

swap : (Int, String) -> (String, Int)
let swap (a, b) = (b, a)

cmp_int : Int -> Int -> Ordering
let cmp_int a b = compare a b

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let (s, n) = swap (42, "ok")
  Platform.stdout_line (s ++ ":" ++ show n ++ ":" ++ show (cmp_int n 50))
"#;
    let out = build(src);
    assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
    let go_src = file(&out.files, "m_App.go");
    let tuples = file(&out.files, "tuple_types.go");

    let swap_fn = fn_body(go_src, "F_App__swap");
    assert!(
        swap_fn.contains("func F_App__swap(fb *flickrt.Fiber, t1 Tup_i32_str_")
            && swap_fn.contains(") Tup_str_i32_"),
        "expected value-struct signature on swap:\n{swap_fn}"
    );
    assert!(
        !swap_fn.contains("[]flickrt.Value")
            && !swap_fn.contains("flickrt.Get")
            && !swap_fn.contains("Box_Tup_")
            && !swap_fn.contains("As_Tup_"),
        "swap body unexpectedly touched erased slice representation:\n{swap_fn}"
    );
    assert!(
        tuples.contains("\tf1 string\n\tf0 int32\n"),
        "expected pointer-bearing string field packed first in (Int, String):\n{tuples}"
    );

    let in_ty = swap_fn
        .split("t1 ")
        .nth(1)
        .and_then(|s| s.split(')').next())
        .expect("input tuple type");
    let out_ty = swap_fn
        .split(") ")
        .nth(1)
        .and_then(|s| s.split(" {").next())
        .expect("output tuple type");
    let alloc_test = format!(
        r#"package main

import (
	"testing"
	"flick.app/flickrt"
)

var (
	sinkSwap {out_ty}
	sinkBox  flickrt.Value
	sinkOrd  int8
)

func TestSwapAndOrderingZeroAllocs(t *testing.T) {{
	pair := {in_ty}{{f0: 42, f1: "hello"}}
	swapAllocs := testing.AllocsPerRun(1000, func() {{
		sinkSwap = F_App__swap(nil, pair)
	}})
	if swapAllocs != 0 {{
		t.Fatalf("expected 0 allocs for swap, got %v", swapAllocs)
	}}
	if sinkSwap.f0 != "hello" || sinkSwap.f1 != 42 {{
		t.Fatalf("unexpected swap result: %+v", sinkSwap)
	}}
	ordAllocs := testing.AllocsPerRun(1000, func() {{
		o := F_App__cmp_int(nil, 10, 20)
		sinkBox = flickrt.BoxOrdering(o)
		sinkOrd = flickrt.AsOrdering(sinkBox)
	}})
	if ordAllocs != 0 {{
		t.Fatalf("expected 0 allocs for Ordering compare+box+unbox, got %v", ordAllocs)
	}}
	if sinkOrd != -1 {{
		t.Fatalf("unexpected Ordering roundtrip: %d", sinkOrd)
	}}
}}
"#
    );
    let dir = write_go_project(&out, &[("alloc_test.go", &alloc_test)]);
    let test = Command::new("go")
        .args(["test", "-v", "-run", "TestSwapAndOrderingZeroAllocs", "."])
        .current_dir(&dir)
        .env("CGO_ENABLED", "0")
        .output()
        .expect("run Go allocation test");
    let test_out = output_text(&dir, &test);
    assert!(test_out.contains("PASS"), "{test_out}");
}

#[test]
fn compare_int_eq_lt_compiles_to_integer_comparison_without_data() {
    let src = r"module App exposing (main, is_lt, is_not_gt, classify_ord, classify_expr)

import List
import Host
import Platform

is_lt : Int -> Int -> Bool
let is_lt a b = compare a b == LT

is_not_gt : Int -> Int -> Bool
let is_not_gt a b = compare a b != GT

classify_ord : Int -> Int -> Int
let classify_ord a b =
  match compare a b with
  | LT -> -10
  | EQ -> 0
  | GT -> 10

classify_expr : Int -> Int -> Int
let classify_expr a b =
  let d =
    match compare a b with
    | LT -> -10
    | EQ -> 0
    | GT -> 10
  d + 1

main : Unit ->{Host.Arguments, Host.Console; AppError} Unit
let main () =
  let n = List.length (Platform.args ())
  Platform.stdout_line (show (is_lt n 2, is_not_gt n 2, classify_ord n 3, classify_expr n 3))
";
    for (mode, out) in [("debug", build(src)), ("release", build_release(src))] {
        assert!(out.diagnostics.is_empty(), "{mode}: {:?}", out.diagnostics);
        let go_src = file(&out.files, "m_App.go");

        let is_lt = fn_body(go_src, "F_App__is_lt");
        assert!(
            is_lt.contains("return (l_a < l_b)"),
            "{mode}: expected direct integer `<` in is_lt:\n{is_lt}"
        );
        for forbidden in [
            "flickrt.Data",
            "flickrt.LT",
            "BoxOrdering",
            "AsOrdering",
            "TagField",
            "CompareInt",
        ] {
            assert!(
                !is_lt.contains(forbidden),
                "{mode}: forbidden `{forbidden}` in is_lt:\n{is_lt}"
            );
        }

        let is_not_gt = fn_body(go_src, "F_App__is_not_gt");
        assert!(
            is_not_gt.contains("return (l_a <= l_b)"),
            "{mode}: expected direct integer `<=` in is_not_gt:\n{is_not_gt}"
        );

        let classify = fn_body(go_src, "F_App__classify_ord");
        assert!(
            classify.contains("flickrt.OrdInt(l_a, l_b)")
                && !classify.contains("flickrt.Data")
                && !classify.contains("BoxOrdering"),
            "{mode}: expected int8 decision tree in classify_ord:\n{classify}"
        );

        let classify_expr = fn_body(go_src, "F_App__classify_expr");
        assert!(
            classify_expr.contains("flickrt.OrdInt(l_a, l_b)")
                && !classify_expr.contains("flickrt.Data")
                && !classify_expr.contains("BoxOrdering")
                && !classify_expr.contains("for {")
                && !classify_expr.contains("NoMatch"),
            "{mode}: expected exhaustive loop-free int8 if-tree in classify_expr:\n{classify_expr}"
        );
    }
}

#[test]
fn tuples_and_ordering_in_options_records_adts_loops_and_custom_instances() {
    let src = r#"module App exposing (main, step_loop, custom_check, opt_pair_roundtrip, poly_node)

import Host
import Platform

type Custom = Custom Int

instance Eq Custom =
  let eq (Custom a) (Custom b) = a % 2 == b % 2

instance Show Custom =
  let show (Custom a) = "C:" ++ show a

type Packet = Empty | Pair (Int, String) | Ranked Ordering (Int, Int)
  deriving Eq, Ord, Hash, Show

type alias State = {
  pair : (Int, String)
  ord : Ordering
  opt_pair : Option (Int, String)
  opt_nested : Option (Option (Int, String))
  opt_ord : Option Ordering
}

poly_node : { code : Int; entry : Option (String, v) } -> { code : Int; entry : Option (String, v) }
let poly_node n = { ...n; code = n.code + 1 }

step_loop : Int -> (Int, Int) -> (Int, Int)
let rec step_loop n (a, b) =
  if n <= 0 then (a, b) else step_loop (n - 1) (b, a + b)

opt_pair_roundtrip : Option (Option (Int, String)) -> Option (Int, String)
let opt_pair_roundtrip o =
  match o with
  | Some inner -> inner
  | None -> None

custom_check : (Custom, Int) -> (Custom, Int) -> (Bool, String)
let custom_check x y = (eq x y, show x)

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let st : State = {
    pair = (3, "hi")
    ord = LT
    opt_pair = Some (4, "yo")
    opt_nested = Some None
    opt_ord = Some GT
  }
  let p1 = Pair st.pair
  let p2 = Ranked st.ord (step_loop 5 (0, 1))
  let unwrapped = opt_pair_roundtrip st.opt_nested
  let bumped = poly_node { code = 1; entry = Some ("k", 9) }
  let c = custom_check (Custom 1, 9) (Custom 3, 9)
  Platform.stdout_line (show (p1 == p2, compare p1 p2, hash p1, unwrapped, st.opt_nested, st.opt_ord, bumped.code, c))
"#;
    let out = build(src);
    assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
    let go_src = file(&out.files, "m_App.go");
    let records = file(&out.files, "record_types.go");
    let adts = file(&out.files, "adt_types.go");
    let tuples = file(&out.files, "tuple_types.go");

    assert!(records.contains("Tup_i32_str_"), "{records}");
    assert!(records.contains("int8"), "{records}");
    assert!(tuples.contains("flickrt.Opt[Tup_i32_str_"), "{tuples}");
    assert!(
        tuples.contains("flickrt.Opt[flickrt.Opt[Tup_i32_str_"),
        "{tuples}"
    );
    assert!(tuples.contains("flickrt.Opt[int8]"), "{tuples}");
    assert!(adts.contains("Tup_i32_str_"), "{adts}");
    assert!(adts.contains("Tup_i32_i32_"), "{adts}");
    assert!(tuples.contains("func Cmp_Tup_"), "{tuples}");
    assert!(tuples.contains("func Hash_Tup_"), "{tuples}");

    let poly_fn = fn_body(go_src, "F_App__poly_node");
    assert!(
        !poly_fn.contains("RecordOverlay"),
        "polymorphic Option-field record must stay a closed Go struct:\n{poly_fn}"
    );

    let loop_fn = fn_body(go_src, "F_App__step_loop");
    assert!(
        loop_fn.contains("for {") && !loop_fn.contains("[]flickrt.Value"),
        "expected unboxed tail-rec loop over tuple:\n{loop_fn}"
    );

    // `(Custom, Int)` has custom `Eq`/`Show` on `Custom`, so `custom_check` MUST NOT
    // bypass `I_App__Eq_x20_Custom` / `I_App__Show_x20_Custom` via `Show_Tup_*` / `Eq_Tup_*`.
    let custom_fn = fn_body(go_src, "F_App__custom_check");
    assert!(
        go_src.contains("I_App__Eq_x20_Custom")
            && go_src.contains("I_App__Show_x20_Custom")
            && custom_fn.contains("flickrt.Method(fb, ")
            && !custom_fn.contains("Show_Tup_")
            && !custom_fn.contains("Eq_Tup_"),
        "custom Eq/Show inside tuple must not be bypassed:\n{custom_fn}"
    );
}

#[test]
fn inline_cost_eliminates_tuple_boundary_boxing_and_debug_matches_release_stdout() {
    let src = r#"module App exposing (main, use_helpers)

import Option
import List
import Host
import Platform

type Custom = Custom Int

instance Eq Custom =
  let eq (Custom a) (Custom b) = a % 2 == b % 2

instance Show Custom =
  let show (Custom a) = "C" ++ show a

poly_swap : Bool -> (a, b) -> (a, b) -> (b, a)
let poly_swap pick left right =
  let (la, lb) = left
  let (ra, rb) = right
  if pick then (lb, la) else (rb, ra)

poly_id : a -> a
let poly_id x = x

use_helpers : Int -> Option (Int, String) -> Option Ordering -> (String, Int, Ordering)
let rec use_helpers depth mp mo =
  if depth > 0 then use_helpers (depth - 1) mp mo
  else
    let p = Option.with_default (0, "none") mp
    let (s, n) = poly_swap (depth == 0) p (1, "fallback")
    let o = Option.with_default EQ mo
    (s, n, o)

main : Unit ->{Host.Arguments, Host.Console; AppError} Unit
let main () =
  let d = List.length (Platform.args ())
  let a = use_helpers (d + 1) (Some (7, "seven")) (Some LT)
  let b = use_helpers d None None
  let sorted = List.sort [(2, "b"), (1, "c"), (1, "a")]
  let ords = List.sort [GT, LT, EQ, LT]
  let poly_p : (Int, Ordering) = poly_id (9, GT)
  let poly_np : Option (Option (Int, String)) = poly_id (Some None)
  let cust = (eq (Custom 1, "x") (Custom 3, "x"), show (Custom 5, 2))
  Platform.stdout_line (show (a, b, sorted, ords, poly_p, poly_np, cust))
"#;
    let debug_out = build(src);
    assert!(
        debug_out.diagnostics.is_empty(),
        "{:?}",
        debug_out.diagnostics
    );
    let rel_out = build_release(src);

    let rel_go = file(&rel_out.files, "m_App.go");
    let helpers = fn_body(rel_go, "F_App__use_helpers");
    assert!(
        !helpers.contains("Box_Tup_")
            && !helpers.contains("As_Tup_")
            && !helpers.contains("BoxOpt")
            && !helpers.contains("BoxOrdering"),
        "expected GoInlineCost to eliminate boundary boxing in use_helpers:\n{helpers}"
    );

    let debug_stdout = run_go(&write_go_project(&debug_out, &[]));
    let rel_stdout = run_go(&write_go_project(&rel_out, &[]));
    let expected = "((\"seven\", 7, LT), (\"none\", 0, EQ), [(1, \"a\"), (1, \"c\"), (2, \"b\")], [LT, LT, EQ, GT], (9, GT), Some None, (true, \"(C5, 2)\"))\n";
    assert_eq!(debug_stdout, expected, "unexpected debug stdout");
    assert_eq!(rel_stdout, expected, "release stdout diverged from debug");
}

#[test]
fn bigint_tuples_and_sign_emit_math_big_import_and_typed_ordering() {
    let src = r"module App exposing (main, step_big)
import BigInt
import Host
import Platform

poly_id : a -> a
let poly_id x = x

step_big : (BigInt, Ordering) -> Option (BigInt, Ordering)
let step_big (n, _ord) =
  let next = n + 1n
  Some (next, BigInt.sign (-next))

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let p = poly_id (100000000000000000000n, BigInt.sign 5n)
  let r = step_big p
  Platform.stdout_line (show (p == (100000000000000000000n, GT), compare p (99n, LT), hash p, r))
";
    let out = build(src);
    assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
    let tuples = file(&out.files, "tuple_types.go");
    assert!(
        tuples.contains("import \"math/big\"") && tuples.contains("*big.Int"),
        "expected math/big import in tuple_types.go:\n{tuples}"
    );
    let stdout = run_go(&write_go_project(&out, &[]));
    assert!(
        stdout.starts_with("(true, GT, ")
            && stdout.ends_with(", Some (100000000000000000001n, LT))\n"),
        "unexpected stdout: {stdout}"
    );
}

#[test]
fn explicit_unit_calls_evaluate_arguments_and_preserve_higher_order_stages() {
    let source = r#"module App exposing (main)

import Host
import Platform

answer : Unit -> Int
let answer () = 42

apply : (Unit -> Int) -> Int
let apply f = f ()

main : Unit ->{Host.Console} Unit
let main () =
  let n = answer (Platform.stdout_line "argument")
  let m = apply (fun () -> n + 1)
  Platform.stdout_line (show (m + apply answer))
"#;
    for output in [build(source), build_release(source)] {
        assert_eq!(run_go(&write_go_project(&output, &[])), "argument\n85\n");
    }
}
