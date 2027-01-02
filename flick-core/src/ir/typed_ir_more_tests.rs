//! Additional typed IR regression tests: polymorphic `do`/`applicative_do`/`for`
//! prelude methods, higher-rank `Forall` / existential `Exists` / open `Record`
//! types, generalized local functions (#862), and bounded `opt/eval` folding (#859).

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

use flick_ir::{Expr, ExprKind, IrType, ItemKind, Program, Stmt};
use flick_test_support::files as fixture_files;

use super::lower_text;
use crate::diagnostics::codes;
use crate::ir::lang_items;
use crate::opt::optimize;
use crate::{test_ui, types};

pub(super) fn validate_module(module: &flick_ir::Module) -> Vec<String> {
    let builtin = |m: &str| {
        types::builtins().iter().any(|b| b.module == m)
            || test_ui::interfaces().iter().any(|i| i.module == m)
    };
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

fn collect_exprs<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    out.push(expr);
    expr.each_child(&mut |child| collect_exprs(child, out));
}

pub(super) fn find_body<'a>(module: &'a flick_ir::Module, wanted: &str) -> &'a Expr {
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
fn clause_functions_keep_higher_rank_argument_types_after_partial_application() {
    let src = "module App exposing (choose)\n\
               choose : Bool -> (forall a. a -> a)\n\
               let choose = fun | _, value -> value\n";
    let module = lower_text("App", src).expect("a clause function with a polymorphic result");
    let ExprKind::Lambda { params, body } = &find_body(&module, "choose").kind else {
        panic!("expected a curried function")
    };
    let ExprKind::Match(subject, _) = &body.kind else {
        panic!("expected an ordered match")
    };
    let ExprKind::Tuple(items) = &subject.kind else {
        panic!("expected both arguments")
    };
    assert!(params[1].ty.is_some());
    assert_eq!(params[1].ty, items[1].ty);
    assert_eq!(params[1].ty, body.ty);
    assert_eq!(validate_module(&module), Vec::<String>::new());
}

#[test]
fn clause_functions_match_the_supplied_locals_in_argument_order() {
    let src = "module App exposing (choose)\n\
               choose : Bool -> Int -> Int\n\
               let choose = fun\n  | true, x -> x\n  | false, _ -> 0\n";
    let module = lower_text("App", src).expect("a two-argument clause function");
    assert_eq!(validate_module(&module), Vec::<String>::new());
    let ExprKind::Lambda { params, body } = &find_body(&module, "choose").kind else {
        panic!("expected a curried function")
    };
    let ExprKind::Match(subject, arms) = &body.kind else {
        panic!("expected an ordered match")
    };
    let ExprKind::Tuple(items) = &subject.kind else {
        panic!("expected both arguments")
    };
    assert_eq!((params.len(), items.len(), arms.len()), (2, 2, 2));
    for (param, item) in params.iter().zip(items) {
        let (flick_ir::Pat::Bind(name), ExprKind::Local(read)) = (&param.pat, &item.kind) else {
            panic!("expected a hygienic local for each supplied argument")
        };
        assert_eq!(name, read);
        assert!(param.ty.is_some() && param.ty == item.ty);
    }
}

#[test]
fn do_applicative_do_and_for_methods_carry_type_args() {
    let src = "\
module App exposing (..)

monadic : Option Int -> Option String
let monadic mx =
  do {
    x <- mx
    if x > 0
    Some (show x)
  }

applicative : Option Int -> Option Int -> Option Int
let applicative ma mb =
  do {
    a <- ma and b <- mb
    pure (a + b)
  }
";
    let module = lower_text("App", src).expect("lowers");
    let problems = validate_module(&module);
    assert!(problems.is_empty(), "validation failed: {problems:?}");

    let method_args = |fn_name: &str, method_name: &str| -> Vec<Vec<String>> {
        let mut exprs = Vec::new();
        collect_exprs(find_body(&module, fn_name), &mut exprs);
        exprs
            .into_iter()
            .filter_map(|e| match &e.kind {
                ExprKind::Method {
                    name, type_args, ..
                } if name == method_name => Some(
                    type_args
                        .iter()
                        .map(ToString::to_string)
                        .collect::<Vec<_>>(),
                ),
                _ => None,
            })
            .collect()
    };

    let flat_maps = method_args("monadic", "flat_map");
    assert!(
        !flat_maps.is_empty() && flat_maps.iter().all(|args| !args.is_empty()),
        "do-notation flat_map must carry type_args, got: {flat_maps:?}"
    );
    let nothings = method_args("monadic", "nothing");
    assert!(
        !nothings.is_empty() && nothings.iter().all(|args| !args.is_empty()),
        "do-notation guard nothing must carry type_args, got: {nothings:?}"
    );
    let map2s = method_args("applicative", "map2");
    assert!(
        !map2s.is_empty() && map2s.iter().all(|args| !args.is_empty()),
        "applicative do map2 must carry type_args, got: {map2s:?}"
    );
}

#[test]
fn lowered_ir_preserves_forall_exists_and_open_record_types() {
    let src = "\
module App exposing (..)

type module Counter =
  zero : Int

type alias Packed = exists K : Counter. Unit

apply_poly : (forall a. a -> a) -> (Int, String)
let apply_poly f = (f 1, f \"ok\")

keep_packed : Packed -> Packed
let keep_packed p = p

get_x : { x : Int | r } -> Int
let get_x row = row.x
";
    let module = lower_text("App", src).expect("lowers");
    let problems = validate_module(&module);
    assert!(problems.is_empty(), "validation failed: {problems:?}");

    let item_ty = |wanted: &str| {
        module
            .items
            .iter()
            .find_map(|item| match &item.kind {
                ItemKind::Value { name, ty, .. } if name == wanted => ty.clone(),
                _ => None,
            })
            .unwrap_or_else(|| panic!("missing typed value `{wanted}`"))
    };

    let apply_ty = item_ty("apply_poly");
    assert!(
        matches!(
            &*apply_ty,
            IrType::Fun { param, .. } if matches!(&**param, IrType::Forall { vars, .. } if vars == &["a"])
        ),
        "expected IrType::Forall parameter in apply_poly, got: {apply_ty}"
    );

    let packed_ty = item_ty("keep_packed");
    assert!(
        matches!(
            &*packed_ty,
            IrType::Fun { param, result, .. }
                if matches!(&**param, IrType::Exists { .. })
                    && matches!(&**result, IrType::Exists { .. })
        ),
        "expected IrType::Exists in keep_packed, got: {packed_ty}"
    );

    let get_x_ty = item_ty("get_x");
    assert!(
        matches!(
            &*get_x_ty,
            IrType::Fun { param, .. }
                if matches!(&**param, IrType::Record { fields, tail: Some(_) } if fields.len() == 1 && fields[0].0 == "x")
        ),
        "expected open IrType::Record with tail in get_x, got: {get_x_ty}"
    );
}

#[test]
fn nested_accessor_receivers_keep_their_checked_record_types() {
    let source = "module App exposing (..)

read : { nested : { a : Int; x : Int }; z : Int } -> Int
let read = .nested.x
";
    let module = lower_text("App", source).expect("lowers");
    let body = find_body(&module, "read");
    let mut exprs = vec![];
    collect_exprs(body, &mut exprs);
    let reads: Vec<_> = exprs
        .into_iter()
        .filter_map(|expr| {
            let ExprKind::Field(record, field) = &expr.kind else {
                return None;
            };
            Some((
                field.label.as_str(),
                record
                    .ty
                    .as_ref()
                    .and_then(|ty| ty.record_field_slot(field)),
            ))
        })
        .collect();
    assert_eq!(reads, [("x", Some(1)), ("nested", Some(0))]);
}

#[test]
fn constrained_record_field_uses_the_checked_dictionary_instance_type() {
    let source = r#"module App exposing (..)

import Test exposing (expect, to)

type error NotFound = NotFound String
  deriving Eq, Show

find : String ->{; NotFound} Int
let find name = if name == "ada" then 1 else Fail.fail (NotFound name)

check : Unit ->{; Test.AssertionFailed} Unit
let check () = expect (task { find "grace" }) |> to.fail_with (NotFound "grace")
"#;
    let module = lower_text("App", source).expect("lowers");
    let body = find_body(&module, "check");
    let mut exprs = vec![];
    collect_exprs(body, &mut exprs);
    assert!(exprs.iter().any(|expr| matches!(
        &expr.kind,
        ExprKind::Dicts(inner, _) if matches!(&inner.kind, ExprKind::Field(_, field) if field.label == "fail_with")
    )));
    let problems = validate_module(&module);
    assert!(problems.is_empty(), "{problems:?}");
}

#[test]
fn local_generalization_and_eval_folding_preserve_valid_types() {
    let src = "\
module App exposing (..)

local_poly : Unit -> (Int, String, Int, String)
let local_poly () =
  let id x = x
  let f = (fun x -> x)
  (id 1, id \"a\", f 2, f \"b\")

wrap : a -> Option a
let wrap x = Some x

fact : Int -> Int
let fact n =
  if n <= 1 then 1 else n * fact (n - 1)

folded : Unit -> (Option Int, Int)
let folded () = (wrap 42, fact 5)
";
    let mut module = lower_text("App", src).expect("lowers");
    assert!(validate_module(&module).is_empty());

    // Verify local `id` got generalized with a type parameter.
    let mut exprs = Vec::new();
    collect_exprs(find_body(&module, "local_poly"), &mut exprs);
    let has_poly_id = exprs.iter().any(|e| match &e.kind {
        ExprKind::Block(stmts, _) => stmts.iter().any(|s| {
            matches!(s, Stmt::Fun { name, type_params, .. } if name == "id" && !type_params.is_empty())
        }),
        _ => false,
    });
    assert!(
        has_poly_id,
        "local `id` should carry generalized type_params"
    );

    optimize(
        &mut module,
        &|n| n == "local_poly" || n == "folded",
        &|_: &str, _: &str| None,
        &|_, _| None,
    );
    let problems = validate_module(&module);
    assert!(
        problems.is_empty(),
        "post-opt validation failed: {problems:?}"
    );
}

#[test]
fn every_passing_fixture_optimizes_preserving_valid_types() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/check/pass");
    let paths = fixture_files(&root, "fl");
    let mut failures = Vec::new();
    for path in paths {
        let text = fs::read_to_string(&path).expect("utf-8");
        match lower_text("Fixture", &text) {
            Ok(mut module) => {
                optimize(&mut module, &|_| true, &|_: &str, _: &str| None, &|_, _| {
                    None
                });
                let problems = validate_module(&module);
                if !problems.is_empty() {
                    failures.push(format!("{}: {problems:?}", path.display()));
                }
            }
            Err(d) => assert!(
                d.iter().all(|d| d.code == codes::P012),
                "{}: {d:?}",
                path.display()
            ),
        }
    }
    assert!(
        failures.is_empty(),
        "{} fixture(s) failed post-optimization IR validation:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

#[test]
fn spread_overwrites_uninstantiated_polymorphic_record_fields() {
    let source = r"module App exposing (result)
result : Unit -> (Int, Int)
let result () =
  let base = { value = None; kept = 7 }
  let updated = { ...base; value = Some 9 }
  (updated.kept, updated.value orelse 0)
";
    let mut module = lower_text("App", source).expect("lowers");
    let problems = validate_module(&module);
    assert!(problems.is_empty(), "pre-opt: {problems:?}");
    optimize(&mut module, &|_| true, &|_: &str, _: &str| None, &|_, _| {
        None
    });
    let problems = validate_module(&module);
    assert!(problems.is_empty(), "post-opt: {problems:?}");
}

#[test]
fn mutable_record_spread_lowers_to_per_slot_loads_atomic_seqcst_and_alloc() {
    let source = r"module App exposing (update)
type alias Mixed = { name : String; mut count : Int; atomic ticks : Int }
update : Owned Mixed ->{State} Owned Mixed
let update orig = { ...orig; count = 2 }
";
    let mut module = lower_text("App", source).expect("lowers");
    let problems = validate_module(&module);
    assert!(problems.is_empty(), "pre-opt: {problems:?}");

    let mut exprs = Vec::new();
    collect_exprs(find_body(&module, "update"), &mut exprs);
    assert!(exprs.iter().any(|e| matches!(
        &e.kind,
        ExprKind::Storage(s) if matches!(
            &s.op,
            flick_ir::StorageOp::Load {
                owner: flick_ir::StorageOwner::Exclusive,
                field,
            } if field == "name"
        )
    )));
    assert!(exprs.iter().any(|e| matches!(
        &e.kind,
        ExprKind::Storage(s) if matches!(
            &s.op,
            flick_ir::StorageOp::Atomic {
                owner: flick_ir::StorageOwner::Exclusive,
                field,
                access: flick_ir::AtomicAccess::Load(flick_ir::StorageOrder::SeqCst),
            } if field == "ticks"
        )
    )));
    assert!(exprs.iter().any(|e| matches!(
        &e.kind,
        ExprKind::Storage(s) if matches!(
            &s.op,
            flick_ir::StorageOp::Alloc {
                owner: flick_ir::StorageOwner::Exclusive,
                labels,
            } if labels.len() == 3
        )
    )));

    optimize(&mut module, &|_| true, &|_: &str, _: &str| None, &|_, _| {
        None
    });
    let problems = validate_module(&module);
    assert!(problems.is_empty(), "post-opt: {problems:?}");
}

/// A generic local-state helper calls itself with the region of its own
/// signature: that region is one of its type arguments, in binder order.
#[test]
fn recursive_local_helpers_pass_their_own_region() {
    let src = "module App exposing (count)\n\
               type alias Slot a = { mut value : a }\n\
               type Cells (s : Region) a = Done | More (Local s (Slot a)) (Cells s a)\n\
               slot : a ->{mut s} Local s (Slot a)\n\
               let slot x = { value = x }\n\
               fill : Int -> (Int -> a)^c -> Cells s a ->{mut s} Cells s a\n\
               let fill i f acc = if i < 0 then acc else fill (i - 1) f (More (slot (f i)) acc)\n\
               count : Unit -> Int\n\
               let count () = mut {\n  match fill 1 (fun i -> i) Done with\n  | Done -> 0\n  | More _ _ -> 1\n}\n";
    let module = lower_text("App", src).expect("a recursive generic local helper");
    assert_eq!(validate_module(&module), Vec::<String>::new());
    let mut exprs = Vec::new();
    collect_exprs(find_body(&module, "fill"), &mut exprs);
    let recursive: Vec<Vec<String>> = exprs
        .iter()
        .filter_map(|e| match &e.kind {
            ExprKind::Global {
                name, type_args, ..
            } if name == "fill" => Some(type_args.iter().map(ToString::to_string).collect()),
            _ => None,
        })
        .collect();
    let own = module
        .items
        .iter()
        .find_map(|item| match &item.kind {
            ItemKind::Value {
                name, type_params, ..
            } if name == "fill" => Some(type_params.clone()),
            _ => None,
        })
        .expect("`fill` is lowered");
    assert!(
        own.contains(&"s".to_owned()),
        "the region is a parameter: {own:?}"
    );
    assert_eq!(recursive, [own]);
}

fn assert_open_local_spread(
    module: &flick_ir::Module,
    fn_name: &str,
    local_name: &str,
    param_required: &[&str],
    result_required: &[&str],
) {
    let mut exprs = Vec::new();
    collect_exprs(find_body(module, fn_name), &mut exprs);
    let (type_params, ty, body) = exprs
        .into_iter()
        .find_map(|e| match &e.kind {
            ExprKind::Block(stmts, _) => stmts.iter().find_map(|s| match s {
                Stmt::Fun {
                    name,
                    type_params,
                    ty,
                    value,
                    ..
                } if name == local_name => Some((type_params.clone(), ty.clone(), value)),
                _ => None,
            }),
            _ => None,
        })
        .unwrap_or_else(|| panic!("missing local function `{local_name}` in `{fn_name}`"));
    let ty = ty.unwrap_or_else(|| panic!("`{local_name}` has no lowered scheme"));
    let IrType::Fun { param, result, .. } = &*ty else {
        panic!("expected function scheme for `{local_name}`, got: {ty}");
    };
    let IrType::Record {
        fields: param_fields,
        tail: Some(tail),
    } = &**param
    else {
        panic!("expected open record param in `{local_name}`, got: {param}");
    };
    assert!(
        type_params.contains(tail),
        "tail `{tail}` must be quantified in {type_params:?}"
    );
    for label in param_required {
        assert!(
            param_fields.iter().any(|(l, _)| l == label),
            "expected `{label}` in `{local_name}` param: {param}"
        );
    }
    let IrType::Record {
        fields: result_fields,
        tail: Some(result_tail),
    } = &**result
    else {
        panic!("expected open record result in `{local_name}`, got: {result}");
    };
    assert_eq!(result_tail, tail);
    for label in result_required {
        assert!(
            result_fields.iter().any(|(l, _)| l == label),
            "expected `{label}` in `{local_name}` result: {result}"
        );
    }
    let mut body_exprs = Vec::new();
    collect_exprs(body, &mut body_exprs);
    let overlay = body_exprs
        .iter()
        .find(|e| matches!(e.kind, ExprKind::RecordOverlay(..)))
        .unwrap_or_else(|| panic!("`{local_name}` body contains no RecordOverlay"));
    assert!(
        matches!(overlay.ty.as_deref(), Some(IrType::Record { tail: Some(t), .. }) if t == tail),
        "expected `{local_name}` RecordOverlay to keep open tail `{tail}`, got: {:?}",
        overlay.ty
    );
}

#[test]
fn local_row_polymorphic_spread_keeps_record_tail_and_validates() {
    let source = "\
module App exposing (step_down, spread_poly)

type alias Node = { id : Int; lead : Bool; commit : Int }

step_down : Int -> List Node -> List Node
let step_down id nodes =
  let clear node = if node.id == id then ({ ...node; lead = false }) else node
  List.map clear nodes

spread_poly : Unit -> (Bool, Bool, Int, String, Bool)
let spread_poly () =
  let mark r = if r.id >= 0 then ({ ...r; tagged = true }) else ({ ...r; tagged = false })
  let a = mark { id = 1; tagged = 0 }
  let b = mark { id = -1; name = \"ok\" }
  let tag r = { ...r; tagged = true }
  let c = tag { extra = 7 }
  (a.tagged, b.tagged, a.id, b.name, c.tagged)
";
    let mut module = lower_text("App", source).expect("lowers");
    let problems = validate_module(&module);
    assert!(
        problems.is_empty(),
        "pre-opt validation failed: {problems:?}"
    );

    assert_open_local_spread(
        &module,
        "step_down",
        "clear",
        &["id", "lead"],
        &["id", "lead"],
    );
    assert_open_local_spread(&module, "spread_poly", "mark", &["id"], &["id", "tagged"]);

    optimize(
        &mut module,
        &|n| n == "step_down" || n == "spread_poly",
        &|_: &str, _: &str| None,
        &|_, _| None,
    );
    let problems = validate_module(&module);
    assert!(
        problems.is_empty(),
        "post-opt validation failed: {problems:?}"
    );
}
