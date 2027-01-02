//! `@no_alloc` against the emitted code, from hand-written IR.

use flick_ir::{ExprKind, IrType, NoAlloc, Program, Stage, TypeRef};

use super::super::check;
use super::{add, call, expr, instance_of, int, lambda, local, parameter, program, span};

fn arrow(param: &TypeRef, result: &TypeRef) -> TypeRef {
    TypeRef::new(IrType::Fun {
        param: param.clone(),
        result: result.clone(),
        stage: Stage::Pure,
    })
}

fn global(name: &str, ty: TypeRef) -> flick_ir::Expr {
    expr(
        ExprKind::Global {
            module: "Example".into(),
            name: name.into(),
            type_args: vec![],
        },
        ty,
    )
}

/// `program`, with `@no_alloc` on `item`.
fn demanding(mut program: Program, item: &str) -> Program {
    program.modules[0].exports.no_alloc = vec![NoAlloc {
        item: item.into(),
        span: span(),
    }];
    program
}

fn roots(names: &[&str]) -> Vec<(String, String)> {
    (names.iter())
        .map(|name| ("Example".to_owned(), (*name).to_owned()))
        .collect()
}

/// `fun x -> fun y -> x + y`: applied to one argument it makes a closure.
fn adder() -> flick_ir::Expr {
    lambda(
        vec![parameter("x", int())],
        lambda(vec![parameter("y", int())], add(local("x"), local("y"))),
    )
}

fn double() -> flick_ir::Expr {
    lambda(vec![parameter("x", int())], add(local("x"), local("x")))
}

#[test]
fn optimize_none_keeps_the_allocation_free_saturated_abi() {
    use flick_ir::{InlineHint, ItemKind, OptimizeMode};

    let mut ir = demanding(program(vec![("adder", adder())]), "adder");
    let ItemKind::Value {
        inline, optimize, ..
    } = &mut ir.modules[0].items[0].kind
    else {
        unreachable!();
    };
    *inline = Some(InlineHint::Never);
    *optimize = Some(OptimizeMode::None);
    check(&ir, &roots(&["adder"])).expect("a full call needs no intermediate closure");
}

#[test]
fn arithmetic_is_confirmed_and_the_heap_counter_agrees() {
    let program = demanding(program(vec![("double", double())]), "double");
    check(&program, &roots(&["double"])).expect("double allocates nothing");
    let (mut store, instance) = instance_of(&program, &roots(&["double"]));
    let run =
        (instance.get_typed_func::<i32, i32>(&mut store, "Example.double")).expect("wasm call");
    let count = (instance.get_typed_func::<(), i32>(&mut store, "flick_heap_allocations"))
        .expect("wasm call");
    let before = count.call(&mut store, ()).expect("wasm call");
    for i in 0..1000 {
        assert_eq!(run.call(&mut store, i).expect("wasm call"), i * 2);
    }
    assert_eq!(count.call(&mut store, ()).expect("wasm call"), before);
}

#[test]
fn a_helper_that_allocates_is_refused_with_the_call_chain() {
    let both = TypeRef::new(IrType::Tuple(vec![int(), int()]));
    let pair = lambda(
        vec![parameter("x", int())],
        expr(ExprKind::Tuple(vec![local("x"), local("x")]), both.clone()),
    );
    let caller = lambda(
        vec![parameter("x", int())],
        call(global("pair", arrow(&int(), &both)), local("x"), both),
    );
    let program = demanding(program(vec![("pair", pair), ("caller", caller)]), "caller");
    let error = check(&program, &roots(&["caller"])).expect_err("the pair is allocated");
    assert_eq!((error.code, error.span), ("T145", Some(span())));
    assert_eq!(
        error.message,
        "`caller` is marked `@no_alloc`, but `caller` calls `pair`, which allocates memory"
    );
}

#[test]
fn a_callback_known_only_at_run_time_is_refused() {
    let callback = arrow(&int(), &int());
    let apply = lambda(
        vec![parameter("f", callback.clone())],
        call(
            expr(ExprKind::Local("f".into()), callback),
            expr(ExprKind::Lit(flick_ir::Lit::Int(1)), int()),
            int(),
        ),
    );
    let program = demanding(program(vec![("apply", apply)]), "apply");
    let error = check(&program, &roots(&["apply"])).expect_err("the callback is unknown");
    assert_eq!(error.code, "T145");
    assert!(
        error.message.contains("applies a function value"),
        "{error}"
    );
}

#[test]
fn a_function_the_build_does_not_reach_demands_nothing() {
    let program = demanding(
        program(vec![("double", double()), ("adder", adder())]),
        "adder",
    );
    check(&program, &roots(&["double"])).expect("`adder` is not in the module");
}
