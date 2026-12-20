use super::{at, program};
use crate::{
    Expr, ExprKind, FileId, Lang, LangItem, Lit, Namespace, Param, Pat, Stage, StorageExpr,
    StorageOp, TypeInterner, TypeRef, validate,
};
use std::collections::BTreeSet;

fn lang(role: Lang, name: &str) -> LangItem {
    LangItem {
        lang: role.name().into(),
        module: "BufferPool".into(),
        namespace: Namespace::Type,
        name: name.into(),
        package: Some("std".into()),
    }
}

fn local(name: &str, ty: &TypeRef) -> Expr {
    let mut expr = at(ExprKind::Local(name.into()));
    expr.ty = Some(ty.clone());
    expr
}

fn lambda(name: &str, param: &TypeRef, stage: Stage, body: Expr, types: &mut TypeInterner) -> Expr {
    let out = body.ty.clone().expect("typed body");
    let mut lam = at(ExprKind::Lambda {
        params: vec![Param {
            pat: Pat::Bind(name.into()),
            stage,
            ty: Some(param.clone()),
            binder_types: vec![(name.into(), param.clone())],
        }],
        body: Box::new(body),
    });
    lam.ty = Some(types.fun(param.clone(), stage, out));
    lam
}

/// The errors of `fun lease -> borrow lease (fun slot -> body)`, where the
/// lease holds bytes and the callback takes a slot of `element`.
fn lend(element: &str, body: impl FnOnce(&TypeRef, &mut TypeInterner) -> Expr) -> Vec<String> {
    let mut types = TypeInterner::new();
    let managed = types.named("Buffer", "Managed", vec![]);
    let byte = types.named("Prelude", "UInt8", vec![]);
    let lease = types.named("BufferPool", "Lease", vec![managed, byte]);
    let held = types.named("Prelude", element, vec![]);
    let slot = types.named("BufferPool", "Slot", vec![held]);
    let callback_body = body(&slot, &mut types);
    let out = callback_body.ty.clone();
    let callback = lambda("slot", &slot, Stage::Sync, callback_body, &mut types);
    let mut borrow = at(ExprKind::Storage(Box::new(StorageExpr {
        evidence: None,
        op: StorageOp::Borrow { region: "u".into() },
        operands: vec![local("lease", &lease), callback],
    })));
    borrow.ty = out;
    let whole = lambda("lease", &lease, Stage::Runtime, borrow, &mut types);
    let mut p = program(whole);
    p.lang = vec![
        lang(Lang::BufferLease, "Lease"),
        lang(Lang::BufferSlot, "Slot"),
    ];
    validate(&p, &|_| false, &BTreeSet::from([FileId::new(0)]))
}

fn unit(types: &mut TypeInterner) -> Expr {
    let mut expr = at(ExprKind::Lit(Lit::Unit));
    expr.ty = Some(types.named("Prelude", "Unit", vec![]));
    expr
}

#[test]
fn a_lease_lends_a_slot_of_its_elements_that_stays_in_the_callback() {
    assert_eq!(lend("UInt8", |_, types| unit(types)), Vec::<String>::new());
    let foreign = lend("Int", |_, types| unit(types));
    assert!(
        foreign
            .iter()
            .any(|e| e.contains("loan of the lease's slot")),
        "{foreign:?}"
    );
    let escape = lend("UInt8", |slot, _| local("slot", slot));
    assert!(
        escape
            .iter()
            .any(|e| e.contains("loan of the lease's slot")),
        "{escape:?}"
    );
}
