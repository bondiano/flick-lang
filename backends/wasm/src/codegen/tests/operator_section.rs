use super::*;

#[test]
fn operator_section_body_without_a_result_annotation_compiles() {
    // Section lowering supplies the parameter and operand types, but may
    // leave the synthesized comparison without its redundant Bool annotation.
    let boolean = TypeRef::new(IrType::Named {
        module: "Prelude".into(),
        name: "Bool".into(),
        args: vec![],
    });
    let comparison = Expr::with_ty(
        ExprKind::Binary(
            BinOp::NotSame,
            Box::new(local("x")),
            Box::new(expr(ExprKind::Lit(Lit::Int(7)), int())),
        ),
        span(),
        None,
    );
    let section = expr(
        ExprKind::Lambda {
            params: vec![parameter("x", int())],
            body: Box::new(comparison),
        },
        TypeRef::new(IrType::Fun {
            param: int(),
            result: boolean.clone(),
            stage: Stage::Pure,
        }),
    );
    let body = expr(
        ExprKind::If(
            Box::new(call(section, local("value"), boolean)),
            Box::new(expr(ExprKind::Lit(Lit::Int(42)), int())),
            Box::new(expr(ExprKind::Lit(Lit::Int(0)), int())),
        ),
        int(),
    );
    let (mut store, module) = instance("section", lambda(vec![parameter("value", int())], body));
    let f = module
        .get_typed_func::<i32, i32>(&mut store, "Example.section")
        .expect("exported test function");
    assert_eq!(f.call(&mut store, 7).expect("equal operand"), 0);
    assert_eq!(f.call(&mut store, 8).expect("different operand"), 42);
}

#[test]
fn an_unannotated_integer_callback_parameter_does_not_release_a_heap_address() {
    // The signature and binder describe the argument even when the optional
    // parameter annotation is absent from portable IR.
    let mut param = parameter("ignored", int());
    param.ty = None;
    let callback = expr(
        ExprKind::Lambda {
            params: vec![param],
            body: Box::new(expr(ExprKind::Lit(Lit::Int(7)), int())),
        },
        TypeRef::new(IrType::Fun {
            param: int(),
            result: int(),
            stage: Stage::Pure,
        }),
    );
    let (mut store, module) = instance(
        "callback",
        lambda(
            vec![parameter("x", int())],
            call(callback, local("x"), int()),
        ),
    );
    let alloc = module
        .get_typed_func::<(i32, i32), i32>(&mut store, "flick_rc_alloc")
        .expect("exported test function");
    let live = module
        .get_typed_func::<(), i32>(&mut store, "flick_heap_live_objects")
        .expect("exported test function");
    let f = module
        .get_typed_func::<i32, i32>(&mut store, "Example.callback")
        .expect("exported test function");
    let address = alloc
        .call(&mut store, (8, 8))
        .expect("allocate host-owned object");
    assert_eq!(
        f.call(&mut store, address)
            .expect("call closure with an integer"),
        7
    );
    assert_eq!(live.call(&mut store, ()).expect("live count"), 1);
}
