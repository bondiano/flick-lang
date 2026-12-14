//! Unit tests for `FunRepr` and `GoType::of_specialized`.

use flick_backend_support::Known;
use flick_ir::{IrType, Lang, LangItem, Namespace, Stage, TypeRef};
use flick_pretty::DocumentArena;

use super::arith::Native;
use super::fun_repr::{FunRepr, has_unspecialized_type_vars};
use super::go_type::{GoType, TypeDecls};

fn lang_type(role: Lang, name: &str) -> LangItem {
    LangItem {
        lang: role.name().into(),
        module: "Prelude".into(),
        namespace: Namespace::Type,
        name: name.into(),
        package: None,
    }
}

fn test_lang_items() -> Vec<LangItem> {
    vec![
        lang_type(Lang::Int, "Int"),
        lang_type(Lang::Bool, "Bool"),
        lang_type(Lang::String, "String"),
        lang_type(Lang::Unit, "Unit"),
        lang_type(Lang::Option, "Option"),
        lang_type(Lang::List, "List"),
        lang_type(Lang::Errors, "Errors"),
        lang_type(Lang::ServiceImpl, "ServiceImpl"),
        lang_type(Lang::Field, "Field"),
    ]
}

fn named(name: &str) -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Prelude".to_owned(),
        name: name.to_owned(),
        args: Vec::new(),
    })
}

fn fun(param: TypeRef, stage: Stage, result: TypeRef) -> TypeRef {
    TypeRef::new(IrType::Fun {
        param,
        stage,
        result,
    })
}

#[test]
fn concrete_curried_function_produces_nested_single_param_fun_repr() {
    let items = test_lang_items();
    let known = Known::of(&items);
    let decls = TypeDecls::new();
    let ty = fun(
        named("Int"),
        Stage::Pure,
        fun(named("Unit"), Stage::Sync, named("String")),
    );
    let Some(GoType::Fun(outer)) = GoType::of_specialized(&known, &decls, Some(&ty)) else {
        panic!("expected GoType::Fun");
    };
    assert_eq!(outer.params, vec![Some(GoType::Scalar(Native::Int))]);
    assert!(!outer.effectful);
    assert_eq!(
        outer.go_type(),
        "func(*flickrt.Fiber, int32) func(*flickrt.Fiber, flickrt.Value) string"
    );
    assert_eq!(outer.param_at(0), Some(&GoType::Scalar(Native::Int)));
    assert_eq!(outer.param_at(1), None);
    assert_eq!(outer.result_after(2), Some(&GoType::Scalar(Native::String)));
    let chain = outer.peel_chain(2).expect("two stages");
    assert!(!chain[0].effectful);
    assert!(chain[1].effectful);
    // Container mode `GoType::of` keeps functions erased.
    assert!(GoType::of(&known, &decls, Some(&ty)).is_none());
}

#[test]
fn polymorphic_forall_and_special_ir_types_stay_erased() {
    let items = test_lang_items();
    let known = Known::of(&items);
    let decls = TypeDecls::new();
    let var_fn = fun(
        TypeRef::new(IrType::Var("a".to_owned())),
        Stage::Pure,
        named("Int"),
    );
    assert!(has_unspecialized_type_vars(&known, &decls, &var_fn, 0));
    assert!(GoType::of_specialized(&known, &decls, Some(&var_fn)).is_none());

    let forall_fn = TypeRef::new(IrType::Forall {
        vars: vec!["a".to_owned()],
        constraints: Vec::new(),
        body: fun(named("Int"), Stage::Pure, named("Int")),
    });
    assert!(GoType::of_specialized(&known, &decls, Some(&forall_fn)).is_none());

    let errors_fn = fun(named("Errors"), Stage::Pure, named("Int"));
    assert!(GoType::of_specialized(&known, &decls, Some(&errors_fn)).is_none());

    let service_fn = fun(named("ServiceImpl"), Stage::Pure, named("Int"));
    assert!(GoType::of_specialized(&known, &decls, Some(&service_fn)).is_none());
}

#[test]
fn boxing_and_unboxing_higher_order_functions_do_not_shadow_params() {
    let inner = FunRepr {
        params: vec![Some(GoType::Scalar(Native::Int))],
        effectful: false,
        result: Some(Box::new(GoType::Scalar(Native::Int))),
    };
    let outer = FunRepr {
        params: vec![Some(GoType::Fun(inner))],
        effectful: false,
        result: Some(Box::new(GoType::Scalar(Native::Int))),
    };
    let a = DocumentArena::new();
    let boxed = outer
        .box_doc(&a, a.text("myFn"))
        .to_pretty_string(usize::MAX / 2);
    assert!(boxed.contains("b0_0"), "outer box param: {boxed}");
    assert!(boxed.contains("u1_0"), "nested unbox param: {boxed}");
    assert!(boxed.contains("flickrt.Fn("), "pure Fn wrapper: {boxed}");

    let unboxed = outer
        .unbox_doc(&a, a.text("rawFn"))
        .to_pretty_string(usize::MAX / 2);
    assert!(unboxed.contains("u0_0"), "outer unbox param: {unboxed}");
    assert!(unboxed.contains("b1_0"), "nested box param: {unboxed}");

    let eff = FunRepr {
        params: vec![Some(GoType::Scalar(Native::Int))],
        effectful: true,
        result: Some(Box::new(GoType::Scalar(Native::Bool))),
    };
    let eff_boxed = eff
        .box_doc(&a, a.text("effFn"))
        .to_pretty_string(usize::MAX / 2);
    assert!(
        eff_boxed.contains("flickrt.DirectOp1("),
        "1-arg effectful boxes via DirectOp1: {eff_boxed}"
    );
    let eff_unboxed = eff
        .unbox_doc(&a, a.text("rawEff"))
        .to_pretty_string(usize::MAX / 2);
    assert!(
        eff_unboxed.contains("flickrt.Run(fb,"),
        "effectful unbox runs task: {eff_unboxed}"
    );
}

#[test]
fn adapt_doc_converts_between_typed_and_erased_slots() {
    let from = FunRepr {
        params: vec![None],
        effectful: false,
        result: Some(Box::new(GoType::Scalar(Native::Int))),
    };
    let to = FunRepr {
        params: vec![Some(GoType::Scalar(Native::Int))],
        effectful: false,
        result: None,
    };
    let a = DocumentArena::new();
    let adapted = to
        .adapt_doc(&a, a.text("f"), &from)
        .to_pretty_string(usize::MAX / 2);
    assert!(
        adapted.contains("a0_0 int32"),
        "adapted signature: {adapted}"
    );
    assert!(
        adapted.contains(
            "func(fn func(*flickrt.Fiber, flickrt.Value) int32) func(*flickrt.Fiber, int32) flickrt.Value"
        ),
        "wrapper signature: {adapted}"
    );
}
