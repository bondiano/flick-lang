//! `@no_alloc` verification tests for `flick/native`.

use std::slice;

use flick_ir::{Arith, BinOp, ExprKind, IrType, NoAlloc, Num, TypeRef};

use super::emit;
use super::ir_writer::SourceIndex;
use super::target::TargetProfile;
use super::tests_fixtures::{
    bin, expr, fun_ty, int_lit, int_ty, local, make_module, make_program, param, s, value_item,
};

#[test]
fn no_alloc_accepts_scalar_leaf_and_rejects_allocating_function() {
    let i = int_ty();
    let li = TypeRef::new(IrType::Named {
        module: "List".into(),
        name: "List".into(),
        args: vec![i.clone()],
    });
    let fn_int_to_int = fun_ty(slice::from_ref(&i), i.clone());
    let fn_int_to_list = fun_ty(slice::from_ref(&i), li.clone());

    let mut ok_mod = make_module(
        "NoAllocOk",
        vec![value_item(
            "pure_add",
            fn_int_to_int.clone(),
            expr(
                ExprKind::Lambda {
                    params: vec![param("x", i.clone())],
                    body: Box::new(bin(
                        BinOp::Arith(Arith::Add, Num::Int),
                        local("x", i.clone()),
                        int_lit(1),
                        i.clone(),
                    )),
                },
                fn_int_to_int,
            ),
        )],
        Vec::new(),
        Vec::new(),
    );
    ok_mod.exports.no_alloc.push(NoAlloc {
        item: "pure_add".into(),
        span: s(),
    });
    let ok_prog = make_program(vec![ok_mod]);
    emit(
        &ok_prog,
        &[("NoAllocOk".into(), "pure_add".into())],
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        false,
    )
    .expect("@no_alloc pure scalar leaf must pass");

    let mut bad_mod = make_module(
        "NoAllocBad",
        vec![value_item(
            "alloc_list",
            fn_int_to_list.clone(),
            expr(
                ExprKind::Lambda {
                    params: vec![param("x", i.clone())],
                    body: Box::new(expr(ExprKind::List(vec![local("x", i)]), li)),
                },
                fn_int_to_list,
            ),
        )],
        Vec::new(),
        Vec::new(),
    );
    bad_mod.exports.no_alloc.push(NoAlloc {
        item: "alloc_list".into(),
        span: s(),
    });
    let bad_prog = make_program(vec![bad_mod]);
    let err = emit(
        &bad_prog,
        &[("NoAllocBad".into(), "alloc_list".into())],
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        false,
    )
    .expect_err("@no_alloc allocating function must fail");
    assert_eq!(err.code, "T145");
    assert!(
        err.message.contains("@no_alloc") && err.message.contains("allocates memory"),
        "unexpected message: {}",
        err.message
    );
}
