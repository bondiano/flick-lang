//! A local helper without a signature in a `mut` block supplies a region of
//! its own, a variable of its scheme that each call fills with the caller's
//! region: lowering names it by that variable, never by an unsolved one, and
//! helpers that nest bind distinct regions.

use std::slice;

use flick_ir::{Expr, ExprKind, Stmt, StorageOp, StorageOwner};

use super::lower_text;
use super::typed_ir_more_tests::{find_body, validate_module};
use crate::opt::optimize;

const PRELUDE: &str = r"module App exposing (..)

type alias Counter = { mut value : Int }

counter : Int ->{mut s} Local s Counter
let counter value = { value = value }

increment : Local s Counter ->{mut s} Unit
let increment c = c.value = c.value + 1
";

/// Each local function in `expr`: its name, type parameters and the region
/// its body binds, if any.
fn helpers(expr: &Expr, out: &mut Vec<(String, Vec<String>, Option<String>)>) {
    if let ExprKind::Block(stmts, _) = &expr.kind {
        for stmt in stmts {
            if let Stmt::Fun {
                name,
                type_params,
                value,
                ..
            } = stmt
            {
                let mut body = value;
                while let ExprKind::Lambda { body: inner, .. } = &body.kind {
                    body = inner;
                }
                let region = match &body.kind {
                    ExprKind::Storage(storage) => match &storage.op {
                        StorageOp::RegionParam { region } => Some(region.clone()),
                        _ => None,
                    },
                    _ => None,
                };
                out.push((name.clone(), type_params.clone(), region));
            }
        }
    }
    expr.each_child(&mut |child| helpers(child, out));
}

/// The regions that blocks bind and the owners of the loads, in `expr`.
fn regions_and_loads(expr: &Expr, blocks: &mut Vec<String>, loads: &mut Vec<String>) {
    if let ExprKind::Storage(storage) = &expr.kind {
        match &storage.op {
            StorageOp::Region { region } => blocks.push(region.clone()),
            StorageOp::Load {
                owner: StorageOwner::Local(region),
                ..
            } => loads.push(region.clone()),
            _ => {}
        }
    }
    expr.each_child(&mut |child| regions_and_loads(child, blocks, loads));
}

fn lowered(body: &str) -> flick_ir::Module {
    let module = lower_text("App", &format!("{PRELUDE}\n{body}")).expect("lowers");
    let problems = validate_module(&module);
    assert!(problems.is_empty(), "pre-opt: {problems:?}");
    let mut optimized = module.clone();
    optimize(
        &mut optimized,
        &|_| true,
        &|_: &str, _: &str| None,
        &|_, _| None,
    );
    let problems = validate_module(&optimized);
    assert!(problems.is_empty(), "post-opt: {problems:?}");
    module
}

#[test]
fn an_unsigned_helper_binds_the_region_of_its_scheme() {
    let module = lowered(
        r"total : Int -> Int
let total n = mut {
  let fresh () =
    let c = counter n
    increment c
    c.value
  fresh () + fresh ()
}
",
    );
    let body = find_body(&module, "total");
    let mut found = Vec::new();
    helpers(body, &mut found);
    let [(name, params, Some(region))] = found.as_slice() else {
        panic!("one helper that binds a region: {found:?}");
    };
    assert!(name.starts_with("fresh"), "{name}");
    assert_eq!(
        params,
        slice::from_ref(region),
        "the region is its scheme's variable"
    );
    let (mut blocks, mut loads) = (Vec::new(), Vec::new());
    regions_and_loads(body, &mut blocks, &mut loads);
    assert!(
        matches!(blocks.as_slice(), [block] if block.starts_with("mut@")),
        "{blocks:?}"
    );
    assert_eq!(
        loads,
        slice::from_ref(region),
        "the helper loads from its own region"
    );
}

#[test]
fn a_callback_names_the_region_of_its_parameter() {
    let module = lowered(
        r"with_counter : Int -> (forall s. Local s Counter ->{mut s} Int) -> Int
let with_counter n body = mut { body (counter n) }

read : Int -> Int
let read n = with_counter n (fun c -> c.value)
",
    );
    let mut loads = Vec::new();
    regions_and_loads(find_body(&module, "read"), &mut Vec::new(), &mut loads);
    assert_eq!(
        loads,
        ["s"],
        "a backend reads it in the type of the callback"
    );
}

#[test]
fn nested_helpers_bind_distinct_regions_unless_they_share_one() {
    let module = lowered(
        r"apart : Int -> Int
let apart n = mut {
  let outer () =
    let inner () =
      let c = counter n
      increment c
      c.value
    inner () + inner ()
  outer ()
}

shared : Int -> Int
let shared n = mut {
  let outer () =
    let c = counter n
    let bump () =
      increment c
      c.value
    bump () + bump ()
  outer ()
}
",
    );
    let mut found = Vec::new();
    helpers(find_body(&module, "apart"), &mut found);
    let [(_, _, Some(outer)), (_, _, Some(inner))] = found.as_slice() else {
        panic!("two helpers that bind a region each: {found:?}");
    };
    assert_ne!(
        outer, inner,
        "a helper inside another binds a region of its own"
    );

    let mut found = Vec::new();
    helpers(find_body(&module, "shared"), &mut found);
    let [(_, _, Some(outer)), (_, _, None)] = found.as_slice() else {
        panic!("the inner helper uses the outer one's region: {found:?}");
    };
    let (mut blocks, mut loads) = (Vec::new(), Vec::new());
    regions_and_loads(find_body(&module, "shared"), &mut blocks, &mut loads);
    assert_eq!(loads, slice::from_ref(outer));
}

/// The IR has the type of every loan, also when nothing in the program
/// determines what the loan returns.
#[test]
fn a_loan_whose_result_type_nothing_determines_is_valid_ir() {
    lowered(
        r#"
hold : (forall (u : Region). Local u Counter ->{mut u} b) -> Option b
let hold body = Some (mut { body (counter 1) })

helper : Unit -> Unit
let helper () =
  ignore (hold (fun c ->
    increment c
    []
  ))

never : Unit -> Unit
let never () =
  ignore (hold (fun c ->
    increment c
    Flick.Defect.defect "stop"
  ))

owned : Owned Counter ->{State} Unit
let owned c = ignore (borrow_owned c (fun view -> if view.value > 0 then [] else []))
"#,
    );
}
