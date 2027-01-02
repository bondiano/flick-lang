//! The evaluator runs the code of other modules that names what its module
//! keeps, which `generics` withholds from inlining and specialization.

use flick_ir::{Arith, BinOp, ExprKind, InlineHint, ItemKind, Lit, Module, Num, OptimizeMode};

use super::super::{EvalConfig, EvalCounters, NoPrimitives, RetryTracker, run_module_pass};
use super::{app, bin, empty_module, ex, global, int, lam, local, sp, val_item};
use crate::Known;
use crate::dict_norm::NoInstanceLookup;
use crate::opt::{Generic, Generics, NoInlineCost, OptimizeContext, devirt, optimize_with_cost};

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
        cases: Vec::new(),
        inline: None,
        optimize: None,
        no_alloc: None,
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
        generics: &|_: &str, _: &str| None,
        definitions,
        arity: &|_, _| None,
        lang: &known,
        builtin: &|_| false,
        eval_config: &config,
        primitives: &NoPrimitives,
        inline_cost: &NoInlineCost,
        instances: &NoInstanceLookup,
        spans: &|_| {},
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
    let module = optimized(&|_: &str, _: &str| None);
    assert!(
        matches!(x(&module), ExprKind::App { .. }),
        "{:?}",
        x(&module)
    );
}

#[test]
fn optimize_none_hides_imported_and_transitive_callees_from_evaluation() {
    for opaque in ["shown", "helper"] {
        let module = optimized(&|owner: &str, name: &str| {
            let mut def = kept(owner, name)?;
            if name == opaque {
                def.optimize = Some(OptimizeMode::None);
            }
            Some(def)
        });
        assert!(matches!(x(&module), ExprKind::App { .. }), "{opaque}");
    }
}

/// `Ext.shown n = { run = Ext.helper }`: the record can be written where it is
/// made only with the code of `helper` in it.
#[test]
fn a_function_never_to_inline_is_not_copied_out_of_a_record() {
    let with_hint = |inline| {
        optimized(&move |owner: &str, name: &str| {
            let mut def = kept(owner, name)?;
            if name == "shown" {
                let run = ("run".into(), global("Ext", "helper"));
                def.body = lam(&["n"], ex(ExprKind::Record(vec![run])));
            } else {
                def.inline = inline;
            }
            Some(def)
        })
    };
    let copied = with_hint(None);
    assert!(
        matches!(x(&copied), ExprKind::Record(_)),
        "{:?}",
        x(&copied)
    );
    let kept = with_hint(Some(InlineHint::Never));
    assert!(matches!(x(&kept), ExprKind::App { .. }), "{:?}", x(&kept));
}

#[test]
fn compact_residuals_must_fit_the_original_call_even_for_captured_functions() {
    let make = lam(
        &["n"],
        ex(ExprKind::Record(vec![
            ("tag".into(), local("n")),
            (
                "get".into(),
                lam(
                    &["x"],
                    bin(BinOp::Arith(Arith::Add, Num::Int), local("x"), local("n")),
                ),
            ),
        ])),
    );
    let call = app(global("App", "make"), int(36));
    let caller = |name, mode, start| {
        let mut call = call.clone();
        call.span = sp(start, start + 1);
        let mut item = val_item(name, lam(&["_"], call));
        let ItemKind::Value { optimize, .. } = &mut item.kind else {
            unreachable!()
        };
        *optimize = mode;
        item
    };
    let mut m = empty_module(
        "App",
        vec![
            val_item("make", make),
            caller("compact", Some(OptimizeMode::Size), 10),
            caller("normal", None, 20),
        ],
    );
    let lang = Known::of(&[]);
    let generics = |_: &str, _: &str| None;
    let lookup = devirt::Lookup::new(&m, &generics, &lang);
    let config = EvalConfig::default();
    let mut steps = config.max_module_steps;
    assert!(run_module_pass(
        &mut m,
        &|_| true,
        &lookup,
        &generics,
        &lang,
        &NoPrimitives,
        &config,
        &mut steps,
        &mut RetryTracker::default(),
        &mut EvalCounters::default(),
    ));
    let result = |i: usize| {
        let ItemKind::Value { body, .. } = &m.items[i].kind else {
            unreachable!()
        };
        let ExprKind::Lambda { body, .. } = &body.kind else {
            unreachable!()
        };
        &body.kind
    };
    assert!(matches!(result(1), ExprKind::App { .. }));
    assert!(matches!(result(2), ExprKind::Record(_)));
}
