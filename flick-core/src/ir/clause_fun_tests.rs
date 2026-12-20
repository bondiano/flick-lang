//! IR lowering regression tests for flattening trailing multi-clause `fun | ...`
//! functions into direct multi-argument lambdas.

use std::collections::BTreeSet;

use flick_ir::{Expr, ExprKind, ItemKind, Program, Stage};

use super::lower_text;
use crate::ir::lang_items;
use crate::types;

fn validate_module(module: &flick_ir::Module) -> Vec<String> {
    let builtin = |m: &str| types::builtins().iter().any(|b| b.module == m);
    let mut files = BTreeSet::new();
    module.clone().each_span_mut(&mut |s| {
        files.insert(s.file);
    });
    let program = Program {
        ir_version: flick_ir::VERSION.into(),
        compiler: String::new(),
        files: Vec::new(),
        modules: vec![module.clone()],
        lang: lang_items(),
    };
    flick_ir::validate(&program, &builtin, &files)
}

fn find_body<'a>(module: &'a flick_ir::Module, wanted: &str) -> &'a Expr {
    module
        .items
        .iter()
        .find_map(|item| match &item.kind {
            ItemKind::Value { name, body, .. } if name == wanted => Some(body),
            _ => None,
        })
        .unwrap_or_else(|| panic!("missing value `{wanted}`"))
}

#[test]
fn trailing_clause_fun_flattens_ir_and_preserves_staging_and_quantifiers() {
    let source = "\
module App exposing (..)

import Host
import Platform

type Frm =
  | F0
  | F1 Int
  | F2 Int Int

local_slot : Int -> Frm -> Int
let local_slot idx = fun
  | F0 -> 0
  | F1 v0 -> v0
  | F2 v0 v1 -> if idx == 0 then v0 else v1

combine : Int -> Int -> Int -> Int
let combine base = fun
  | 0, y -> base + y
  | x, y -> base + x * y

log_slot : String -> Frm ->{Host.Console} Int
let log_slot prefix = fun
  | F0 ->
      Platform.stdout_line prefix
      0
  | F1 v0 ->
      Platform.stdout_line (prefix ++ show v0)
      v0
  | F2 v0 v1 ->
      Platform.stdout_line (prefix ++ show (v0 + v1))
      v0 + v1

eff_outer : String ->{Host.Console} (Frm -> Int)
let eff_outer tag = fun
  | F0 -> 0
  | F1 v0 -> v0
  | F2 v0 v1 -> v0 + v1

choose_poly : Bool -> (forall a. a -> a)
let choose_poly _ = fun | x -> x

choose_show : Bool -> (forall a. Show a => a -> String)
let choose_show _ = fun | x -> show x
";
    let module = lower_text("App", source).expect("lowers");
    let problems = validate_module(&module);
    assert!(problems.is_empty(), "validation failed: {problems:?}");

    let ExprKind::Lambda { params, body } = &find_body(&module, "local_slot").kind else {
        panic!("expected flattened lambda for local_slot");
    };
    assert_eq!(params.len(), 2);
    assert!(matches!(body.kind, ExprKind::Match(..)));

    let ExprKind::Lambda { params, body } = &find_body(&module, "combine").kind else {
        panic!("expected flattened lambda for combine");
    };
    assert_eq!(params.len(), 3);
    assert!(matches!(body.kind, ExprKind::Match(..)));

    let ExprKind::Lambda { params, body } = &find_body(&module, "log_slot").kind else {
        panic!("expected flattened lambda for log_slot");
    };
    assert_eq!(params.len(), 2);
    assert_eq!(params[0].stage, Stage::Pure);
    assert_ne!(params[1].stage, Stage::Pure);
    assert!(matches!(body.kind, ExprKind::Match(..)));

    // Effectful outer stage must not merge with trailing pure clause_fun.
    let ExprKind::Lambda { params, body } = &find_body(&module, "eff_outer").kind else {
        panic!("expected outer lambda for eff_outer");
    };
    assert_eq!(params.len(), 1);
    assert_ne!(params[0].stage, Stage::Pure);
    assert!(matches!(body.kind, ExprKind::Lambda { .. }));

    // Higher-rank dictionary-free result matches `let choose = fun | _, x -> x`
    // and validates cleanly against `Bool -> (forall a. a -> a)`.
    let ExprKind::Lambda { params, body } = &find_body(&module, "choose_poly").kind else {
        panic!("expected flattened lambda for choose_poly");
    };
    assert_eq!(params.len(), 2);
    assert!(matches!(body.kind, ExprKind::Match(..)));

    // Higher-rank constrained result introduces `ExprKind::Abstract` and stays nested.
    let ExprKind::Lambda { params, body } = &find_body(&module, "choose_show").kind else {
        panic!("expected outer lambda for choose_show");
    };
    assert_eq!(params.len(), 1);
    assert!(matches!(body.kind, ExprKind::Abstract(..)));
}
