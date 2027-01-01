//! Codegen tests for closed record Go structs carried by value.

use std::collections::BTreeMap;

use super::tests::build;
use super::{Input, go};
use crate::build::builtin_modules;
use crate::build::go::bindings;
use crate::codegen::Known;
use crate::ir::tests::lower_text;
use crate::ir::{Module, lang_items};
use crate::opt;

fn file<'a>(files: &'a [(String, String)], suffix: &str) -> &'a str {
    files
        .iter()
        .find(|(name, _)| name.ends_with(suffix))
        .map(|(_, content)| content.as_str())
        .expect(suffix)
}

#[test]
fn closed_record_uses_by_value_go_struct_direct_field_reads_and_stack_updates() {
    let out = build(
        r"module App exposing (main)

import Host
import Platform

type alias Point = { x : Float; y : Float }

make_record : Float -> Float -> Point
let make_record x y = { x = x; y = y }

make_reversed : Float -> Float -> Point
let make_reversed y x = { y = y; x = x }

read_x : Point -> Float
let read_x p = p.x

bump : Point -> Point
let bump p = { ...p; x = p.x + 1.0 }

dot : Point -> Float
let dot { x; y } = x * x + y * y

same_point : Point -> Point -> Bool
let same_point a b = a == b

main : Unit ->{Host.Console} Unit
let main () =
  let p = make_record 1.25 2.25
  let q = make_reversed 2.25 1.25
  Platform.stdout_line (show (read_x (bump p), dot q, same_point p q))
",
    );
    assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
    let go = file(&out.files, "m_App.go");
    let records = file(&out.files, "record_types.go");

    // Single Go struct for `{ x : Float; y : Float }` with unboxed float64 fields.
    assert_eq!(records.matches("type R_x_y_").count(), 1, "{records}");
    assert!(
        records.contains("\tf0 float64\n\tf1 float64\n"),
        "{records}"
    );
    assert!(records.contains("func (r R_x_y_"), "{records}");
    assert!(
        records.contains("EqualRecord(other flickrt.Value, strictZero bool) (bool, bool)"),
        "{records}"
    );
    assert!(records.contains("func Eq_R_x_y_"), "{records}");
    assert!(records.contains("func As_R_x_y_"), "{records}");

    // Typed functions take and return the struct by value; `p.x` is direct `.f0`.
    assert!(
        go.contains("func F_App__make_record(fb *flickrt.Fiber, l_x float64, l_y float64) R_x_y_"),
        "{go}"
    );
    assert!(
        go.contains("func F_App__read_x(fb *flickrt.Fiber, l_p R_x_y_")
            && go.contains("return l_p.f0"),
        "{go}"
    );
    // Reversed literal preserves source order (`f1` before `f0`) on the same struct type.
    assert!(go.contains("{f1: l_y, f0: l_x}"), "{go}");
    // Spread evaluates the replacement once and constructs a by-value result.
    assert!(
        go.lines().any(|line| {
            line.starts_with("func F_App__bump(fb *flickrt.Fiber, l_p R_x_y_")
                && line.contains(") R_x_y_")
        }),
        "{go}"
    );
    assert_eq!(
        go.matches("flickrt.AddFloat(l_p.f0, float64(1e0))").count(),
        1,
        "{go}"
    );
    assert!(go.contains("{f0: t1.f0, f1: l_p.f1}"), "{go}");
    // Destructured record parameter stays typed by value.
    assert!(
        go.contains("func F_App__dot(fb *flickrt.Fiber, t") && go.contains("var l_x float64 = t"),
        "{go}"
    );
    // Float record equality uses typed `Eq_R_x_y_...` with no boxing.
    assert!(go.contains("return Eq_R_x_y_"), "{go}");
    assert!(!go.contains("flickrt.Field("), "{go}");
    assert!(
        !go.contains("ShapeOf(\"id\", \"title\")") && !go.contains("flickrt.Field("),
        "{go}"
    );
    assert!(!go.contains("flickrt.With("), "{go}");
    assert!(!go.contains("flickrt.RecordOverlay("), "{go}");
}

#[test]
fn closed_record_packs_pointers_first_and_keeps_canonical_indices_and_go_equality() {
    let out = build(
        r#"module App exposing (main)

import Host
import Platform

type alias Packed = { flag : Bool; id : Int; items : List Int; label : String }

make_packed : Bool -> Int -> List Int -> String -> Packed
let make_packed flag id items label = { flag = flag; id = id; items = items; label = label }

type alias Keys = { a : Int; b : String }

eq_keys : Keys -> Keys -> Bool
let eq_keys x y = x == y

main : Unit ->{Host.Console} Unit
let main () =
  let p = make_packed true 7 [1, 2] "hi"
  Platform.stdout_line (show (p.flag, p.id, p.label, eq_keys { a = 1; b = "x" } { b = "x"; a = 1 }))
"#,
    );
    assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
    let go = file(&out.files, "m_App.go");
    let records = file(&out.files, "record_types.go");

    // Canonical label order: f0=flag(bool), f1=id(int32), f2=items([]int32), f3=label(string).
    // Struct layout packs pointer-bearing fields first: f2 []int32, f3 string, f1 int32, f0 bool.
    assert!(
        records.contains("[]string{\"flag\", \"id\", \"items\", \"label\"}"),
        "{records}"
    );
    assert!(
        records.contains("\tf2 []int32\n\tf3 string\n\tf1 int32\n\tf0 bool\n"),
        "{records}"
    );
    // All non-float scalar shape (`Keys`) uses native Go `(l_x == l_y)` with no Eq helper.
    assert!(go.contains("return (l_x == l_y)"), "{go}");
    assert!(!records.contains("func Eq_R_a_b_"), "{records}");
}

#[test]
fn closed_record_loops_mut_open_row_and_opaque_alias_boundaries() {
    let out = build(
        r"module App exposing (main)

import Host
import Platform

opaque type alias UserId = Int

type alias Acc = { n : Int; total : Float }

sum_loop : Acc -> Float
let sum_loop acc =
  if acc.n <= 0 then acc.total
  else sum_loop { ...acc; n = acc.n - 1; total = acc.total + 1.5 }

open_n : { n : Int | r } -> Int
let open_n r = r.n

with_alias : { id : UserId } -> Int
let with_alias r = r.id

main : Unit ->{Host.Console} Unit
let main () =
  let mut cur = { n = 3; total = 0.0 }
  cur = { ...cur; total = 1.0 }
  let a : { id : UserId } = { id = 5 }
  Platform.stdout_line (show (sum_loop cur, open_n cur, with_alias a))
",
    );
    assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
    let go = file(&out.files, "m_App.go");

    // Self tail loop carries `Acc` by value in a typed loop variable.
    assert!(
        go.contains("func F_App__sum_loop(fb *flickrt.Fiber, t"),
        "{go}"
    );
    assert!(go.contains("var l_acc R_n_total_"), "{go}");
    // `let mut cur` keeps the closed struct Go type.
    assert!(go.contains("var l_cur R_n_total_"), "{go}");
    // Open-row function stays erased (`flickrt.Value`) and reads via `flickrt.Field`.
    assert!(
        go.contains("func F_App__open_n(fb *flickrt.Fiber, l_r flickrt.Value) int32")
            && go.contains("flickrt.Field(l_r, \"n\")"),
        "{go}"
    );
    // Record with concrete opaque-alias field shares `{ id : Int }`'s closed struct layout.
    assert!(
        go.contains("func F_App__with_alias(fb *flickrt.Fiber, l_r R_id_")
            && go.contains("return l_r.f0"),
        "{go}"
    );
}

#[test]
fn opaque_alias_fields_keep_typed_storage_across_type_changing_spreads() {
    let out = build(
        r#"module App exposing (main, change)

import Host
import Platform

opaque type alias UserId = Int
type alias User = { id : UserId; value : Int }

change : User -> { added : Bool; id : UserId; value : String }
let change user = { ...user; value = "right"; added = true }

main : Unit ->{Host.Console} Unit
let main () =
  let changed = change { id = 7; value = 1 }
  Platform.stdout_line "\{changed.id}:\{changed.value}:\{changed.added}"
"#,
    );
    assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
    let go = file(&out.files, "m_App.go");
    assert!(
        go.contains("func F_App__change(fb *flickrt.Fiber, l_user R_id_value_"),
        "{go}"
    );
    assert!(go.contains(") R_added_id_value_"), "{go}");
    assert!(!go.contains("flickrt.RecordOverlay("), "{go}");
    assert!(!go.contains("flickrt.Field("), "{go}");
    assert!(!go.contains("Display_x20_"), "{go}");
}

#[test]
fn opaque_alias_load_view_and_scalar_display_interpolation() {
    let out = build(
        r#"module App exposing (main, load_view, format_scalars)

import String
import Host
import Platform

opaque type alias UserId = String

type alias User = { id : UserId; name : String }

type alias UserView = { id : UserId; title : String }

to_view : User -> UserView
let to_view user = { id = user.id; title = String.trim user.name }

type error NotFound = NotFound UserId

service Users =
  get : UserId ->{; NotFound} User

service Log =
  info : String ->{} Unit

load_view : UserId ->{Users, Log; NotFound} UserView
let load_view id =
  let user = Users.get id
  let view = to_view user
  Log.info "Loaded \{view.title}"
  view

choose_view : Bool -> User -> UserView
let choose_view flag u =
  if flag then
    let v = to_view u
    v
  else
    let mut v = to_view u
    v = { ...v; title = "fallback" }
    v

format_scalars : String -> Int -> Int64 -> UInt8 -> Float32 -> Bool -> String
let format_scalars s i i64 u8 f32 b =
  "\{s}|\{i}|\{i64}|\{u8}|\{f32}|\{b}"

main : Unit ->{Host.Console; NotFound} Unit
let main () =
  provide (Layer.merge (Layer.succeed Users { get = fun id -> { id = id; name = " Alice " } }) (Layer.succeed Log { info = fun _ -> () })) {
    let loaded = load_view "u0"
    let v = choose_view (loaded.id == "u0") { id = "u1"; name = " Bob " }
    Platform.stdout_line (v.title ++ ":" ++ format_scalars "ok" 7 9i64 3u8 1.5f32 true)
  }
"#,
    );
    assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
    let go = file(&out.files, "m_App.go");

    // `to_view` and `load_view` take and return closed Go record structs (`R_id_*`) and `string`.
    assert!(
        go.contains("func F_App__to_view(fb *flickrt.Fiber, l_user R_id_name_")
            && go.contains(") R_id_title_"),
        "{go}"
    );
    assert!(
        go.contains("func F_App__load_view(fb *flickrt.Fiber, l_id string) R_id_title_"),
        "{go}"
    );
    // `l_view` gets its exact closed record struct type, while `l_user` stays `flickrt.Value` until `to_view`.
    assert!(
        go.contains("var l_user flickrt.Value = flickrt.Perform1("),
        "{go}"
    );
    assert!(
        go.contains("var l_view R_id_title_") && go.contains("= F_App__to_view("),
        "{go}"
    );
    assert!(
        !go.contains("_ = l_user") && !go.contains("_ = l_view"),
        "{go}"
    );
    assert!(
        !go.contains("ShapeOf(\"id\", \"title\")") && !go.contains("flickrt.Field("),
        "{go}"
    );
    // String interpolation uses `l_view.f1` and `flickrt.Show*` directly with zero `Display` calls.
    assert!(
        go.contains("flickrt.ConcatString(\"Loaded \", l_view.f1)"),
        "{go}"
    );
    assert!(!go.contains("Display_x20_"), "{go}");
    assert!(
        go.contains("flickrt.ShowInt(l_i)")
            && go.contains("flickrt.ShowInt64(l_i64)")
            && go.contains("flickrt.ShowUInt8(l_u8)")
            && go.contains("flickrt.ShowFloat32(l_f32)")
            && go.contains("flickrt.ShowBool(l_b)"),
        "{go}"
    );
}

#[test]
fn predict_block_propagates_typed_locals_across_let_and_var() {
    let non_tail = build(
        r#"module App exposing (main)

import Host
import Platform

opaque type alias UserId = String
type alias UserView = { id : UserId; title : String }

pick : Bool -> UserView -> String
let pick flag base =
  let chosen =
    if flag then
      let v = base
      v
    else
      let mut v = base
      v = { ...v; title = "alt" }
      v
  chosen.title

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line (pick true { id = "1"; title = "hi" })
"#,
    );
    let non_tail_go = file(&non_tail.files, "m_App.go");
    assert!(
        non_tail_go.contains("var t1 R_id_title_")
            && non_tail_go.contains("var l_chosen R_id_title_")
            && non_tail_go.contains("return l_chosen.f1")
            && !non_tail_go.contains("flickrt.Field("),
        "{non_tail_go}"
    );
}

#[test]
fn release_optimized_ir_preserves_closed_record_structs() {
    let source = r"module App exposing (main, make_record, step)

import List
import Host
import Platform

type alias Point = { x : Float; y : Float }

make_record : Float -> Float -> Point
let make_record x y = { x = x; y = y }

step : Int -> Point -> Point
let step n p =
  if n <= 0 then p else step (n - 1) { ...p; x = p.x + 1.0 }

main : Unit ->{Host.Arguments, Host.Console} Unit
let main () =
  let n = List.length (Platform.args ())
  let p = step n (make_record 1.25 2.25)
  Platform.stdout_line (show (p.x, p.y))
";
    let mut app = lower_text("App", source).expect("lowers");
    let exported = |name: &str| matches!(name, "main" | "make_record" | "step");
    opt::optimize(&mut app, &exported, &|_: &str, _: &str| None, &|_, _| None);
    let builtins: Vec<&Module> = builtin_modules().iter().collect();
    let items = lang_items();
    let lang = Known::of(&items);
    let foreign = BTreeMap::new();
    let out = go(&Input {
        own: &[&app],
        builtins: &builtins,
        entry: "App",
        test: false,
        suites: &[],
        lang: &lang,
        bindings: bindings(),
        foreign: &foreign,
        paths: &BTreeMap::new(),
        lines: &[],
        sources: &[],
    });
    assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
    let code = file(&out.files, "m_App.go");
    let records = file(&out.files, "record_types.go");
    assert!(records.contains("type R_x_y_"), "{records}");
    assert!(code.contains("R_x_y_"), "{code}");
    assert!(!code.contains("flickrt.Shaped("), "{code}");
    assert!(!code.contains("flickrt.Field("), "{code}");
}

#[test]
fn block_yielding_record_literal_in_condition_is_parenthesized() {
    let source = r"module App exposing (main)

import Host
import Platform

make_box : Bool -> { x : Bool }
let make_box a =
  let b = a
  { x = b }

cond_do : Bool -> Int
let cond_do flag =
  if (do { let a = flag; { x = a } }).x then 1 else 2

neg_do : Bool -> Int
let neg_do flag =
  if not (do { let a = flag; { x = a } }).x then 3 else 4

cond_inlined : Bool -> Int
let cond_inlined flag =
  if (make_box flag).x then 5 else 6

guard_do : Int -> Int
let guard_do n =
  match n with
  | k when (do { let a = k > 0; { x = a } }).x -> k
  | _ -> 0

main : Unit ->{Host.Console} Unit
let main () =
  Platform.stdout_line (show (cond_do true, neg_do false, cond_inlined true, guard_do 5))
";
    // Check debug output (`do` blocks lower directly to `ExprKind::Block(..., Record)`).
    let debug = build(source);
    assert!(debug.diagnostics.is_empty(), "{:?}", debug.diagnostics);
    let debug_go = file(&debug.files, "m_App.go");
    assert!(
        debug_go.contains("if (R_x_"),
        "expected parenthesized composite literal in `if` condition:\n{debug_go}"
    );
    assert!(
        debug_go.contains("if !(R_x_"),
        "expected parenthesized composite literal in negated `if` condition:\n{debug_go}"
    );
    assert!(
        !debug_go.contains("if R_x_") && !debug_go.contains("if !R_x_"),
        "bare composite literal in Go `if` header is a parse error:\n{debug_go}"
    );

    // Check release-optimized IR (where `make_box` inlines into `Block(..., Record)`).
    let mut app = lower_text("App", source).expect("lowers");
    let exported = |name: &str| name == "main";
    opt::optimize(&mut app, &exported, &|_: &str, _: &str| None, &|_, _| None);
    let builtins: Vec<&Module> = builtin_modules().iter().collect();
    let items = lang_items();
    let lang = Known::of(&items);
    let foreign = BTreeMap::new();
    let release = go(&Input {
        own: &[&app],
        builtins: &builtins,
        entry: "App",
        test: false,
        suites: &[],
        lang: &lang,
        bindings: bindings(),
        foreign: &foreign,
        paths: &BTreeMap::new(),
        lines: &[],
        sources: &[],
    });
    assert!(release.diagnostics.is_empty(), "{:?}", release.diagnostics);
    let release_go = file(&release.files, "m_App.go");
    assert!(
        !release_go.contains("if R_x_") && !release_go.contains("if !R_x_"),
        "bare composite literal in release Go `if` header is a parse error:\n{release_go}"
    );
}
