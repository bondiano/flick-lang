use flick_ir::{Arm, Constructor, ConstructorDecl, Rep, TypeDecl};

use super::*;

fn cell() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Example".into(),
        name: "Cell".into(),
        args: vec![],
    })
}

fn ctor() -> Constructor {
    Constructor {
        module: "Example".into(),
        ty: "Cell".into(),
        name: "Cell".into(),
        arity: 1,
        rep: Rep::Tagged,
        dicts: 0,
        fields: vec![int()],
        type_args: vec![],
    }
}

fn construct(arg: Expr) -> Expr {
    let ty = TypeRef::new(IrType::Fun {
        param: int(),
        result: cell(),
        stage: Stage::Pure,
    });
    call(expr(ExprKind::Con(ctor()), ty), arg, cell())
}

fn matched(source: Expr, body: Expr) -> Expr {
    let ty = body.ty.clone().expect("typed arm");
    expr(
        ExprKind::Match(
            Box::new(source),
            vec![Arm {
                pat: Pat::Con(ctor(), vec![Pat::Bind("n".into())]),
                binder_types: vec![("n".into(), int())],
                guard: None,
                body,
            }],
        ),
        ty,
    )
}

fn incremented() -> Expr {
    construct(expr(
        ExprKind::Binary(
            BinOp::Arith(Arith::Add, Num::Int),
            Box::new(local("n")),
            Box::new(expr(ExprKind::Lit(Lit::Int(1)), int())),
        ),
        int(),
    ))
}

#[test]
fn unique_tagged_reconstruction_reuses_the_cell_and_a_shared_input_is_preserved() {
    let unique = lambda(
        vec![parameter("x", int())],
        matched(construct(local("x")), incremented()),
    );
    let input = || expr(ExprKind::Local("p".into()), cell());
    let shared = lambda(
        vec![parameter("p", cell())],
        matched(input(), incremented()),
    );
    let payload = lambda(vec![parameter("p", cell())], matched(input(), local("n")));
    let mut ir = program(vec![
        ("unique", unique),
        ("shared", shared),
        ("payload", payload),
    ]);
    ir.modules[0].types.push(TypeDecl {
        name: "Cell".into(),
        params: vec![],
        error: false,
        constructors: vec![ConstructorDecl {
            name: "Cell".into(),
            rep: Rep::Tagged,
            type_params: vec![],
            existentials: vec![],
            constraints: vec![],
            fields: vec![int()],
            record: None,
            record_written_order: None,
            result_args: None,
        }],
        alias: None,
        foreign_forms: vec![],
    });
    let roots = ["unique", "shared", "payload"].map(|name| ("Example".into(), name.into()));
    let bytes = emit(&ir, &roots).expect("emit tagged reconstruction");
    let engine = Engine::default();
    let module = wasmtime::Module::new(&engine, bytes).expect("validate");
    let mut store = Store::new(&engine, ());
    let instance = Instance::new(&mut store, &module, &[]).expect("instance");
    let unique = instance
        .get_typed_func::<i32, u32>(&mut store, "Example.unique")
        .expect("unique");
    let shared = instance
        .get_typed_func::<u32, u32>(&mut store, "Example.shared")
        .expect("shared");
    let payload = instance
        .get_typed_func::<u32, i32>(&mut store, "Example.payload")
        .expect("payload");
    let hits = instance
        .get_typed_func::<(), u32>(&mut store, "flick_heap_in_place_reuses")
        .expect("counter");
    let release = instance
        .get_typed_func::<u32, ()>(&mut store, "flick_release")
        .expect("release");
    let live = instance
        .get_typed_func::<(), u32>(&mut store, "flick_heap_live_objects")
        .expect("live");
    let original = unique.call(&mut store, 40).expect("owned reconstruction");
    assert_eq!(hits.call(&mut store, ()).expect("counter"), 1);
    let next = shared
        .call(&mut store, original)
        .expect("shared reconstruction");
    assert_ne!(original, next);
    assert_eq!(
        payload
            .call(&mut store, original)
            .expect("original payload"),
        41
    );
    assert_eq!(payload.call(&mut store, next).expect("updated payload"), 42);
    assert_eq!(hits.call(&mut store, ()).expect("counter"), 1);
    for value in [original, next] {
        release.call(&mut store, value).expect("release");
    }
    assert_eq!(live.call(&mut store, ()).expect("live"), 0);
}
