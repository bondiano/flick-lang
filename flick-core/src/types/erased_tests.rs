//! Tests for user-defined erased witnesses (`#1665`): typing, `.iface`
//! round-trip, cross-module forwarding, rejection of invalid witnesses and
//! runtime escapes, formatter idempotence, and pre-optimization IR erasure.

use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::fmt;
use crate::iface;
use crate::ir::tests::{check_text, check_text_with};
use crate::ir::{Expr, ExprKind, ItemKind, print};
use crate::source::{FileId, SourceMap};
use crate::types::{builtins, show_signature};

const LIB_SOURCE: &str = r"module Lib exposing (BatchShape(..), Batch(..), NonEmptyEvidence(..), smaller, minimum, forward)

kind BatchShape = Empty | Present

type Batch (s : BatchShape) a =
  | EmptyBatch : Batch Empty a
  | FilledBatch a (List a) : Batch Present a

type NonEmptyEvidence (s : BatchShape) =
  | PresentEvidence : NonEmptyEvidence Present

smaller : Ord a => a -> a -> a
let smaller best value = if compare value best == LT then value else best

minimum : Ord a => erased (NonEmptyEvidence s) -> Batch s a -> a
let minimum evidence batch =
  match evidence with
  | PresentEvidence ->
    match batch with
    | FilledBatch first rest ->
      List.fold_left smaller first rest

forward : Ord a => erased (NonEmptyEvidence s) -> Batch s a -> a
let forward ev batch = minimum ev batch
";

const APP_SOURCE: &str = r"module App exposing (app_forward, minimum_checked, minimum_forwarded)

import Lib exposing (BatchShape(..), Batch(..), NonEmptyEvidence(..), minimum, forward)

app_forward : Ord a => erased (NonEmptyEvidence s) -> Batch s a -> a
let app_forward ev batch = forward ev batch

minimum_checked : Ord a => List a -> Option a
let minimum_checked prices =
  match prices with
  | [] -> None
  | [first, ...rest] -> Some (minimum PresentEvidence (FilledBatch first rest))

minimum_forwarded : Ord a => List a -> Option a
let minimum_forwarded prices =
  match prices with
  | [] -> None
  | [first, ...rest] -> Some (app_forward PresentEvidence (FilledBatch first rest))
";

fn check_single(source: &str) -> Vec<Diagnostic> {
    let mut sources = SourceMap::default();
    let file = sources.add("Test.fl", source);
    crate::check(&sources, file)
}

fn errors_of(diags: &[Diagnostic]) -> Vec<&Diagnostic> {
    diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect()
}

fn contains_match(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Match(..) => true,
        ExprKind::Lambda { body, .. }
        | ExprKind::Dicts(body, _)
        | ExprKind::Lift(body, _)
        | ExprKind::Block(_, body) => contains_match(body),
        ExprKind::App { func, arg, .. } => contains_match(func) || contains_match(arg),
        _ => false,
    }
}

#[test]
fn cross_module_iface_and_pre_opt_ir_erase_witness_completely() {
    // 1. Check and lower Lib BEFORE any optimizer passes run.
    let (lib_ir, lib_iface) = check_text("Lib", LIB_SOURCE).expect("Lib checks and lowers");

    // Round-trip Lib's `.iface` through wire serialization and fingerprint.
    let wire = iface::write(&lib_iface).expect("Lib interface must be closed and serializable");
    let _fp = iface::fingerprint(&lib_iface).expect("Lib fingerprint must succeed");
    let lib_iface_roundtrip =
        iface::read(wire.as_bytes(), "Lib").expect("Lib interface must deserialize cleanly");
    let min_export = lib_iface_roundtrip
        .exports
        .iter()
        .find(|e| e.entity.name == "minimum")
        .expect("minimum exported");
    let shown = show_signature(min_export.scheme.as_ref().expect("scheme"));
    assert!(
        shown.contains("erased (NonEmptyEvidence s)"),
        "expected erased witness in public signature, got: {shown}"
    );

    // Inspect pre-optimization IR of Lib values (`minimum` and `forward`).
    let lib_printed = print(&lib_ir);
    for name in ["minimum", "forward"] {
        let item = lib_ir
            .items
            .iter()
            .find_map(|item| match &item.kind {
                ItemKind::Value { name: n, body, .. } if n == name => Some(body),
                _ => None,
            })
            .unwrap_or_else(|| panic!("missing IR item {name}"));
        let ExprKind::Lambda { params, body } = &item.kind else {
            panic!("{name} should lower to a single-parameter lambda, got {item:?}");
        };
        assert_eq!(
            params.len(),
            1,
            "{name} must take only `batch` (erased witness omitted), got {params:?}"
        );
        if name == "minimum" {
            assert!(
                matches!(body.kind, ExprKind::Match(..)),
                "minimum body should be the `match batch` directly (match evidence erased), got {body:?}"
            );
        }
    }
    let lib_values_ir: String = lib_printed
        .lines()
        .filter(|l| l.trim_start().starts_with("let "))
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        !lib_values_ir.contains("NonEmptyEvidence")
            && !lib_values_ir.contains("PresentEvidence")
            && !lib_values_ir.contains("evidence"),
        "pre-opt IR of Lib value items must not mention erased witness:\n{lib_values_ir}"
    );

    // 2. Check and lower App importing Lib strictly through its deserialized `.iface`.
    let mut deps = builtins().to_vec();
    deps.push(lib_iface_roundtrip);
    let (app_ir, _) = check_text_with("App", APP_SOURCE, &deps).expect("App checks and lowers");

    let app_printed = print(&app_ir);
    assert!(
        !app_printed.contains("NonEmptyEvidence") && !app_printed.contains("PresentEvidence"),
        "pre-opt IR of App must not mention erased witness:\n{app_printed}"
    );
    for name in ["app_forward", "minimum_checked", "minimum_forwarded"] {
        let body = app_ir
            .items
            .iter()
            .find_map(|item| match &item.kind {
                ItemKind::Value { name: n, body, .. } if n == name => Some(body),
                _ => None,
            })
            .unwrap_or_else(|| panic!("missing IR item {name}"));
        if name == "app_forward" {
            let ExprKind::Lambda { params, .. } = &body.kind else {
                panic!("app_forward should lower to a 1-arg lambda: {body:?}");
            };
            assert_eq!(params.len(), 1, "app_forward must erase witness param");
        } else {
            assert!(
                contains_match(body),
                "{name} must keep the branch testing the incoming list"
            );
        }
    }
}

#[test]
fn rejects_empty_batch_with_present_evidence() {
    let source = format!("{LIB_SOURCE}\nbad : Int\nlet bad = minimum PresentEvidence EmptyBatch\n");
    let diags = check_single(&source);
    let errs = errors_of(&diags);
    assert!(
        errs.iter().any(|d| d.code == codes::T003),
        "expected FLICK-T003 for EmptyBatch mismatch, got: {errs:?}"
    );
}

#[test]
fn rejects_runtime_escapes_and_non_witness_arguments() {
    let cases = [
        (
            "return erased parameter",
            "bad : erased (NonEmptyEvidence s) -> NonEmptyEvidence s\nlet bad ev = ev\n",
        ),
        (
            "place erased parameter in record",
            "bad : erased (NonEmptyEvidence s) -> { w : NonEmptyEvidence s }\nlet bad ev = { w = ev }\n",
        ),
        (
            "place erased parameter in tuple",
            "bad : erased (NonEmptyEvidence s) -> (NonEmptyEvidence s, Int)\nlet bad ev = (ev, 1)\n",
        ),
        (
            "pass erased parameter to ordinary function",
            "take : NonEmptyEvidence Present -> Int\nlet take _ = 1\nbad : erased (NonEmptyEvidence Present) -> Int\nlet bad ev = take ev\n",
        ),
        (
            "pass function call to erased parameter",
            "make_ev : Unit -> NonEmptyEvidence Present\nlet make_ev () = PresentEvidence\nbad : Batch Present Int -> Int\nlet bad b = minimum (make_ev ()) b\n",
        ),
        (
            "pass ordinary local to erased parameter",
            "bad : Batch Present Int -> Int\nlet bad b =\n  let x = PresentEvidence\n  minimum x b\n",
        ),
        (
            "guarded match on erased witness",
            "bad : erased (NonEmptyEvidence s) -> Batch s Int -> Int\nlet bad ev batch =\n  match ev with\n  | PresentEvidence when true -> 1\n",
        ),
        (
            "multi-arm match on erased witness",
            "bad : erased (NonEmptyEvidence s) -> Batch s Int -> Int\nlet bad ev batch =\n  match ev with\n  | PresentEvidence -> 1\n  | _ -> 2\n",
        ),
        (
            "multi-constructor witness type",
            "type ShapeTag (s : BatchShape) =\n  | EmptyTag : ShapeTag Empty\n  | PresentTag : ShapeTag Present\nbad : erased (ShapeTag s) -> Int\nlet bad _ = 0\n",
        ),
        (
            "payload-carrying witness type",
            "type PayloadWit (s : BatchShape) =\n  | PayloadWit Int : PayloadWit Present\nbad : erased (PayloadWit s) -> Int\nlet bad _ = 0\n",
        ),
        (
            "primitive as erased witness",
            "bad : erased Int -> Int\nlet bad _ = 0\n",
        ),
        (
            "effectful erased arrow",
            "bad : erased (NonEmptyEvidence s) ->{Host.Console} Int\nlet bad _ = 0\n",
        ),
    ];

    for (label, extra) in cases {
        let source = format!("{LIB_SOURCE}\n{extra}");
        let diags = check_single(&source);
        let errs = errors_of(&diags);
        assert!(
            errs.iter().any(|d| d.code == codes::T111),
            "case `{label}` should report FLICK-T111, got: {errs:?}"
        );
    }
}

#[test]
fn rejects_coercing_erased_function_to_ordinary_function_type() {
    let source = format!(
        "{LIB_SOURCE}\nbad : NonEmptyEvidence Present -> Batch Present Int -> Int\nlet bad = minimum\n"
    );
    let diags = check_single(&source);
    let errs = errors_of(&diags);
    assert!(
        errs.iter().any(|d| d.code == codes::T003),
        "expected FLICK-T003 when coercing erased param to ordinary arrow, got: {errs:?}"
    );
}

#[test]
fn contextual_erased_identifier_and_formatter_roundtrip() {
    let source = format!(
        "{LIB_SOURCE}\nkeep_var : erased -> Int\nlet keep_var _ = 1\nlet erased = keep_var 42\n"
    );
    let diags = check_single(&source);
    assert!(
        errors_of(&diags).is_empty(),
        "contextual `erased` identifier must still type-check: {diags:?}"
    );
    let formatted = fmt::format(&source, FileId::new(0)).expect("formats");
    assert!(
        formatted.contains("erased (NonEmptyEvidence s) -> Batch s a -> a"),
        "formatter must preserve erased witness syntax: {formatted}"
    );
    assert_eq!(
        fmt::format(&formatted, FileId::new(0)).expect("reformats"),
        formatted,
        "formatting erased witness syntax must be idempotent"
    );

    let hkt = format!(
        r"{LIB_SOURCE}
type alias Wrap (erased : Type -> Type) = erased Int

f : forall (erased : Type -> Type). Int -> erased Int
let f _ = todo

g : forall (erased : Type -> Type). erased Int -> Int
let g _ = 0

class FunctorLike (erased : Type -> Type) =
  fmap : (a -> b) -> erased a -> erased b

implicit_ret : Int -> erased Int
let implicit_ret _ = todo

implicit_opt : Option (erased (NonEmptyEvidence Present))
let implicit_opt = None

implicit_tuple : (erased Int, Bool) -> Int
let implicit_tuple _ = 0
"
    );
    let hkt_diags = check_single(&hkt);
    assert!(
        errors_of(&hkt_diags).is_empty(),
        "higher-kinded type variable `erased` (bound or without `->`) must type-check: {hkt_diags:?}"
    );
}
