//! The evaluator runs the code of other modules that names what its module
//! keeps, which `generics` withholds from inlining and specialization.

use flick_ir::{Arith, BinOp, ExprKind, ItemKind, Lit, Module, Num};

use super::super::{EvalConfig, NoPrimitives};
use super::{app, bin, empty_module, global, int, lam, local, val_item};
use crate::Known;
use crate::dict_norm::NoInstanceLookup;
use crate::opt::{Generic, Generics, NoInlineCost, OptimizeContext, optimize_with_cost};

/// `Ext.shown n = Ext.helper n` and `Ext.helper n = n + 1` of a module that
/// exports neither, as a build gives them to the evaluator.
fn kept(owner: &str, name: &str) -> Option<Generic> {
    let body = match (owner, name) {
        ("Ext", "shown") => lam(&["n"], app(global("Ext", "helper"), local("n"))),
        ("Ext", "helper") => lam(
            &["n"],
            bin(BinOp::Arith(Arith::Add, Num::Int), local("n"), int(1)),
        ),
        _ => return None,
    };
    Some(Generic {
        type_params: Vec::new(),
        dicts: Vec::new(),
        dict_constraints: Vec::new(),
        body,
        projection: None,
        inline: None,
    })
}

/// `x = Ext.shown 36`, optimized with no `generics` and these `definitions`.
fn optimized(definitions: Generics) -> Module {
    let call = app(global("Ext", "shown"), int(36));
    let mut module = empty_module("App", vec![val_item("x", call)]);
    let known = Known::of(&[]);
    let config = EvalConfig::default();
    let ctx = OptimizeContext {
        exported: &|name| name == "x",
        generics: &|_, _| None,
        definitions,
        arity: &|_, _| None,
        lang: &known,
        builtin: &|_| false,
        eval_config: &config,
        primitives: &NoPrimitives,
        inline_cost: &NoInlineCost,
        instances: &NoInstanceLookup,
    };
    let _ = optimize_with_cost(&mut module, &ctx);
    module
}

fn x(module: &Module) -> &ExprKind {
    let ItemKind::Value { body, .. } = &module.items[0].kind else {
        panic!("x is a value");
    };
    &body.kind
}

#[test]
fn the_evaluator_runs_definitions_that_name_what_their_module_keeps() {
    let module = optimized(&kept);
    assert_eq!(x(&module), &ExprKind::Lit(Lit::Int(37)));
}

#[test]
fn a_call_of_code_the_evaluator_is_not_given_stays() {
    let module = optimized(&|_, _| None);
    assert!(
        matches!(x(&module), ExprKind::App { .. }),
        "{:?}",
        x(&module)
    );
}
