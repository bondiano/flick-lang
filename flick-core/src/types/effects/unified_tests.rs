//! Tests for unified empty-row/pure arrows (`a ->{} b == a -> b`),
//! sealed built-in impurity hierarchy (`Alloc ⊆ State ⊆ IO`), pure local
//! handlers, `Layer.succeed` ambient isolation, `T3` value restriction,
//! FFI non-empty effect rows, and `flick fmt` canonicalization (`#2279`).

use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::fmt;
use crate::ir::{self, tests as ir_tests};
use crate::opt;
use crate::source::{FileId, SourceMap};
use crate::types;

fn check_errors(src: &str) -> Vec<Diagnostic> {
    let mut sources = SourceMap::default();
    let file = sources.add("Probe.fl", src.to_owned());
    crate::check(&sources, file)
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .collect()
}

#[test]
fn empty_row_arrow_and_pure_arrow_are_identical_types() {
    let src = "\
module Probe exposing (..)

import Ref

pure_inc : Int -> Int
let pure_inc x = x + 1

empty_inc : Int ->{} Int
let empty_inc = pure_inc

back_to_pure : Int -> Int
let back_to_pure = empty_inc

same_ref : Ref (Unit ->{} Unit) -> Ref (Unit -> Unit)
let same_ref r = r

apply : (a ->{r; e} b) -> a ->{r; e} b
let apply f x = f x

use_pure : ((Int -> Int) -> Int -> Int) -> Int
let use_pure h = h pure_inc 41

answer : Int
let answer = use_pure apply
";
    let errs = check_errors(src);
    assert!(errs.is_empty(), "{errs:#?}");
}

#[test]
fn sealed_impurity_hierarchy_is_strict_normalized_and_unprovideable() {
    let ok = "\
module Probe exposing (..)

import Ref

alloc_only : Unit ->{Alloc} Ref Int
let alloc_only () = Ref.make 0

state_uses_alloc : Unit ->{State} Int
let state_uses_alloc () =
  let r = alloc_only ()
  Ref.set r 42
  Ref.get r

io_uses_state : Unit ->{IO} Int
let io_uses_state () = state_uses_alloc ()

norm_alloc_state : (Unit ->{Alloc, State} Int) -> (Unit ->{State} Int)
let norm_alloc_state f = f

norm_state_io : (Unit ->{State, IO} Int) -> (Unit ->{IO} Int)
let norm_state_io f = f
";
    let errs = check_errors(ok);
    assert!(errs.is_empty(), "{errs:#?}");

    // Strictness: reverse directions fail.
    for (label, body) in [
        (
            "State in Alloc",
            "bad : Unit ->{Alloc} Int\nlet bad () =\n  let r = Ref.make 0\n  Ref.get r\n",
        ),
        (
            "IO in State",
            "ext : Unit ->{IO} Int\nforeign ext from \"./ext.mjs\" \"ext\"\n\
             bad : Unit ->{State} Int\nlet bad () = ext ()\n",
        ),
        (
            "Alloc in pure",
            "bad : Unit -> Ref Int\nlet bad () = Ref.make 0\n",
        ),
    ] {
        let src = format!("module Probe exposing (..)\nimport Ref\n{body}");
        let errs = check_errors(&src);
        assert!(
            errs.iter()
                .any(|d| matches!(d.code, codes::E001 | codes::E002)),
            "{label}: expected E001/E002, got {errs:#?}"
        );
    }

    // Sealed services cannot be user-provided via Layer.succeed.
    for svc in ["Alloc", "State", "IO"] {
        let src = format!(
            "module Probe exposing (..)\n\
             bad : Unit -> Unit\n\
             let bad () =\n  let _l = Layer.succeed {svc} {{}}\n  ()\n"
        );
        let errs = check_errors(&src);
        assert!(
            !errs.is_empty(),
            "Layer.succeed {svc} must be rejected, got clean check"
        );
    }

    // Sealed services cannot be masked away via `{-IO | r}`: the mask is ignored,
    // so an IO call inside `drop_io` is rejected by a pure caller.
    let mask_src = "\
module Probe exposing (..)

ext : Unit ->{IO} Int
foreign ext from \"./ext.mjs\" \"ext\"

run : (Unit ->{r} Int) ->{-IO | r} Int
let run f = f ()

bad : Unit -> Int
let bad () = run ext
";
    let errs = check_errors(mask_src);
    assert!(
        errs.iter()
            .any(|d| matches!(d.code, codes::E001 | codes::E002)),
        "masking -IO must not allow IO in pure caller: {errs:#?}"
    );
}

#[test]
fn pure_local_handlers_and_layer_succeed_ambient_isolation() {
    let ok = "\
module Probe exposing (..)

import Ref

type error Boom = Boom Int

service Log =
  emit : String ->{} Int

fail_zero : Int ->{; Boom} Int
let fail_zero n = if n == 0 then Fail.fail (Boom 1) else n

pure_try : Int -> Int
let pure_try n =
  try fail_zero n with
  | Boom k -> k

pure_catch : Int -> Int
let pure_catch n =
  fail_zero n catch
  | Boom k -> k

pure_result : Int -> Result (Errors {Boom}) Int
let pure_result n = result { fail_zero n }

pure_provide : Int -> Int
let pure_provide n =
  provide (Layer.succeed Log { emit = fun _ -> n }) {
    Log.emit \"ok\"
  }

pure_await : Int -> Int
let pure_await n = await (task { n + 1 })

stateful_layer_in_state : Unit ->{State} Int
let stateful_layer_in_state () =
  let r = Ref.make 0
  let step _ =
    Ref.set r (Ref.get r + 1)
    Ref.get r
  provide (Layer.succeed Log { emit = step }) {
    Log.emit \"step\"
  }
";
    let errs = check_errors(ok);
    assert!(errs.is_empty(), "{errs:#?}");

    // Layer.succeed rejects ambient user services (`T2a` preserved).
    let bad_layer = "\
module Probe exposing (..)

service A =
  a : Unit ->{} Int

service B =
  b : Unit ->{} Int

bad : Unit ->{A} Int
let bad () =
  provide (Layer.succeed B { b = fun () -> A.a () }) {
    B.b ()
  }
";
    let errs = check_errors(bad_layer);
    assert!(
        errs.iter()
            .any(|d| matches!(d.code, codes::E001 | codes::E002 | codes::T003)),
        "Layer.succeed must reject ambient user service A: {errs:#?}"
    );

    // Stateful Layer.succeed cannot discharge into a pure function.
    let bad_state_in_pure = "\
module Probe exposing (..)

import Ref

service Log =
  emit : String ->{} Int

bad : Ref Int -> Int
let bad r =
  provide (Layer.succeed Log { emit = fun _ -> Ref.get r }) {
    Log.emit \"step\"
  }
";
    let errs = check_errors(bad_state_in_pure);
    assert!(
        errs.iter()
            .any(|d| matches!(d.code, codes::E001 | codes::E002)),
        "stateful Layer.succeed must require State in caller: {errs:#?}"
    );
}

#[test]
fn value_restriction_distinguishes_alloc_from_pure_polymorphic_calls() {
    let ok = "\
module Probe exposing (..)

apply : (a ->{r; e} b) -> a ->{r; e} b
let apply f x = f x

id : a -> a
let id x = x

empty_poly : forall a. List a
let empty_poly = apply id []

use_both : (List Int, List String)
let use_both = (empty_poly, empty_poly)
";
    let errs = check_errors(ok);
    assert!(errs.is_empty(), "{errs:#?}");

    let bad_ref = "\
module Probe exposing (..)

import Ref

bad : Unit ->{Alloc} (Ref (List Int), Ref (List String))
let bad () =
  let cell = Ref.make []
  (cell, cell)
";
    let errs = check_errors(bad_ref);
    assert!(
        errs.iter().any(|d| d.code == codes::T003),
        "Ref.make [] must stay monomorphic (T3): {errs:#?}"
    );

    let bad_lazy = "\
module Probe exposing (..)

bad : Unit ->{Alloc} (Lazy {} none (List Int), Lazy {} none (List String))
let bad () =
  let cell = lazy { [] }
  (cell, cell)
";
    let errs = check_errors(bad_lazy);
    assert!(
        errs.iter().any(|d| d.code == codes::T003),
        "lazy {{ [] }} must stay monomorphic (T3): {errs:#?}"
    );
}

#[test]
fn foreign_without_pure_requires_non_empty_effect_row() {
    for decl in [
        "f : Unit ->{} Unit\nforeign f from \"./m.js\" \"f\"\n",
        "f : Unit -> Unit\nforeign f from \"./m.js\" \"f\"\n",
        "f : Unit ->{} Unit\nforeign effect f from \"./m.js\" \"f\"\n",
    ] {
        let src = format!("module Probe exposing (f)\n{decl}");
        let errs = check_errors(&src);
        assert!(
            errs.iter().any(|d| d.code == codes::F001),
            "expected FLICK-F001 for `{decl}`, got {errs:#?}"
        );
    }
}

#[test]
fn fmt_canonicalizes_empty_effect_annotations_to_pure_arrow() {
    let src = "\
module Probe exposing (f, g)

f : Int ->{} Int
let f x = x

g : Int ->{none; none} Int
let g x = x
";
    let formatted = fmt::format(src, FileId::default()).expect("formats");
    assert!(formatted.contains("f : Int -> Int\n"), "{formatted}");
    assert!(formatted.contains("g : Int -> Int\n"), "{formatted}");
    assert!(!formatted.contains("->{}"), "{formatted}");
    assert!(!formatted.contains("->{none; none}"), "{formatted}");
}

fn lower_and_validate(src: &str) -> flick_ir::Module {
    use std::collections::BTreeSet;
    let mut module =
        ir_tests::lower_text("Probe", src).expect("module should check and lower cleanly");
    let builtin = |m: &str| types::builtins().iter().any(|b| b.module == m);
    let check_ir = |m: &flick_ir::Module, label: &str| {
        let mut files = BTreeSet::new();
        m.clone().each_span_mut(&mut |s| {
            files.insert(s.file);
        });
        let program = flick_ir::Program {
            ir_version: flick_ir::VERSION.into(),
            compiler: String::new(),
            files: Vec::new(),
            modules: vec![m.clone()],
            lang: ir::lang_items(),
        };
        let problems = flick_ir::validate(&program, &builtin, &files);
        assert!(
            problems.is_empty(),
            "{label} IR validation failed: {problems:#?}"
        );
    };
    check_ir(&module, "pre-opt");
    opt::optimize(&mut module, &|_| true, &|_: &str, _: &str| None, &|_, _| {
        None
    });
    check_ir(&module, "post-opt");
    module
}

#[test]
fn pure_scope_and_owned_confined_alloc_state_rules() {
    let ok = "\
module Probe exposing (..)

import Arena

type alias Counter = { mut count : Int }

pure_scope : Int -> Int
let pure_scope x = scope { x + 1 }

alloc_owned : Unit ->{Alloc} Owned Counter
let alloc_owned () = { count = 0 }

mutate_owned : Owned Counter ->{State} Int
let mutate_owned c =
  c.count = c.count + 1
  c.count

alloc_arena : Unit ->{Alloc} Unit
let alloc_arena () = scope {
  let a = Arena.make ()
  ignore (Arena.alloc a 7)
}

read_arena : Unit ->{State} Int
let read_arena () = scope {
  let a = Arena.make ()
  Arena.get (Arena.alloc a 7)
}
";
    let errs = check_errors(ok);
    assert!(errs.is_empty(), "{errs:#?}");

    // Allocating Owned requires Alloc; mutating Owned and Arena.get require State.
    for (label, body) in [
        (
            "Owned alloc in pure",
            "bad : Unit -> Owned Counter\nlet bad () = { count = 0 }\n",
        ),
        (
            "Owned mutate in Alloc",
            "bad : Owned Counter ->{Alloc} Int\nlet bad c =\n  c.count = c.count + 1\n  c.count\n",
        ),
        (
            "Arena.alloc in pure scope",
            "bad : Unit -> Unit\nlet bad () = scope {\n  let a = Arena.make ()\n  ignore (Arena.alloc a 7)\n}\n",
        ),
        (
            "Arena.get in Alloc scope",
            "bad : Unit ->{Alloc} Int\nlet bad () = scope {\n  let a = Arena.make ()\n  Arena.get (Arena.alloc a 7)\n}\n",
        ),
    ] {
        let src = format!(
            "module Probe exposing (..)\nimport Arena\ntype alias Counter = {{ mut count : Int }}\n{body}"
        );
        let errs = check_errors(&src);
        assert!(
            errs.iter()
                .any(|d| matches!(d.code, codes::E001 | codes::E002)),
            "{label}: expected E001/E002, got {errs:#?}"
        );
    }
}

#[test]
fn nested_let_t3_value_restriction_and_data_lift_lowering() {
    let ok = "\
module Probe exposing (..)

import Ref

service Log =
  emit : String ->{} Unit

type Box a = Box a

type Sink a = Sink (a -> Int)

apply : (a ->{r; e} b) -> a ->{r; e} b
let apply f x = f x

id : a -> a
let id x = x

nested_pure_poly : Unit -> (List Int, List String)
let nested_pure_poly () =
  let empty = apply id []
  (empty, empty)

quiet : Int -> Int
let quiet x = x + 1

loud : Int ->{Log} Int
let loud x =
  Log.emit \"loud\"
  x + 1

lifted_record : Bool -> { run : Int ->{Log} Int }
let lifted_record b =
  if b then { run = quiet } else { run = loud }

lifted_tuple : Bool -> (Int ->{Log} Int, Int)
let lifted_tuple b =
  if b then (quiet, 1) else (loud, 2)

lifted_list : List (Int ->{Log} Int)
let lifted_list = [quiet, loud]

lifted_option : Option (Int -> Int) -> Option (Int ->{Log} Int)
let lifted_option opt = opt

lifted_box : Box (Int -> Int) -> Box (Int ->{Log} Int)
let lifted_box b = b

narrowed_sink : Sink (Int ->{Log} Int) -> Sink (Int -> Int)
let narrowed_sink s = s
";
    let _module = lower_and_validate(ok);

    let bad_nested = "\
module Probe exposing (..)

import Ref

bad : Unit ->{Alloc} (Ref (List Int), Ref (List String))
let bad () =
  let cell = Ref.make []
  (cell, cell)
";
    let errs = check_errors(bad_nested);
    assert!(
        errs.iter().any(|d| d.code == codes::T003),
        "nested Ref.make [] must stay monomorphic: {errs:#?}"
    );
}

#[test]
fn widened_pure_higher_order_collapses_back_to_pure_stage_without_lifts() {
    let src = "\
module Probe exposing (..)

import List

add : Int -> Int -> Int
let add a b = a + b

apply_all : List Int -> List Int
let apply_all xs = List.map add xs |> List.map (_ 1)
";
    let module = lower_and_validate(src);
    let body = module
        .items
        .iter()
        .find_map(|item| match &item.kind {
            flick_ir::ItemKind::Value { name, body, .. } if name == "apply_all" => Some(body),
            _ => None,
        })
        .expect("apply_all value");
    assert_no_runtime_stage(body);
}

fn assert_no_runtime_stage(expr: &flick_ir::Expr) {
    use flick_ir::{ExprKind, Stage};
    match &expr.kind {
        ExprKind::App { stage, .. } => {
            assert_eq!(
                *stage,
                Stage::Pure,
                "pure higher-order call must stay Stage::Pure: {expr:?}"
            );
        }
        ExprKind::Lambda { params, .. } => {
            for p in params {
                assert_eq!(
                    p.stage,
                    Stage::Pure,
                    "pure lambda param must stay Stage::Pure: {expr:?}"
                );
            }
        }
        ExprKind::Lift(..) => {
            panic!("pure higher-order pipeline must not introduce Lift: {expr:?}");
        }
        _ => {}
    }
    expr.each_child(&mut |child| assert_no_runtime_stage(child));
}

#[test]
fn shadowed_state_fix_qualifies_prelude_state() {
    let src = "\
module Probe exposing (read)

import Ref

type alias State = Int

read : Ref State -> State
let read cell = Ref.get cell
";
    let errs = check_errors(src);
    let e001 = errs
        .iter()
        .find(|d| d.code == codes::E001)
        .expect("expected E001");
    let fix = e001.fixes.first().expect("expected safe fix");
    assert!(
        fix.edits
            .iter()
            .any(|e| e.replacement.contains("Prelude.State")),
        "expected fix to qualify Prelude.State when local State shadows it: {fix:#?}"
    );
}

#[test]
fn service_row_union_unification_grows_deferred_callback_meta() {
    let ok = "\
module Probe exposing (run)

import Ref

type Box (r : ServiceRow) a = Box a

combine : (a ->{r2} Unit) -> Box r a -> Box (r + r2) a
let combine _ (Box x) = Box x

run : Ref Int -> Box {State} Int -> Box {State} Int
let run cell b =
  let same : Box {State} Int = combine (fun _ -> Ref.set cell 1) b
  let lower : Box {State} Int =
    combine (fun _ ->
      let _ = Ref.make 0
      ()
    ) same
  lower
";
    let errs = check_errors(ok);
    assert!(errs.is_empty(), "{errs:#?}");

    let bad = "\
module Probe exposing (run)

type Box (r : ServiceRow) a = Box a

service Log =
  emit : String -> Unit

combine : (a ->{r2} Unit) -> Box r a -> Box (r + r2) a
let combine _ (Box x) = Box x

run : Box {State} Int -> Box {State} Int
let run b =
  let wrong : Box {State} Int = combine (fun _ -> Log.emit \"hi\") b
  wrong
";
    let errs = check_errors(bad);
    assert!(
        errs.iter().any(|d| d.code == codes::T003),
        "expected T003 when callback adds disallowed service Log: {errs:#?}"
    );
}
