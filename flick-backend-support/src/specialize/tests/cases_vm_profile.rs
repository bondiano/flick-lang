//! Tests for VM-profile-guided specialization priority queues and graceful
//! budget fallback (`#2565`).

use flick_ir::vm_profile::{
    FunctionProfile, FunctionProfileEntry, ProfileIdentity, TargetAssumptions, VmProfile,
    VmProfileHeader, compute_program_body_hashes,
};
use flick_ir::{Expr, ExprKind, Item, ItemKind, Lit, Program, Stmt, TypeRef};

use crate::layout::PrimitiveTable;
use crate::specialize::{
    BudgetKind, DefMode, FallbackReason, SpecializeConfig, SpecializeError, specialize,
    specialize_with_profile,
};

use super::{app, bare, base_program, empty_mod, fun, lam, span, var};

fn val_item(name: &str, type_params: Vec<String>, ty: TypeRef, body: Expr) -> Item {
    Item {
        kind: ItemKind::Value {
            name: name.to_owned(),
            type_params,
            dicts: Vec::new(),
            dict_constraints: Vec::new(),
            ty: Some(ty),
            inline: None,
            optimize: None,
            body,
        },
        span: span(),
    }
}

fn global_ty(module: &str, name: &str, type_args: Vec<TypeRef>, ty: TypeRef) -> Expr {
    Expr::with_ty(
        ExprKind::Global {
            module: module.to_owned(),
            name: name.to_owned(),
            type_args,
        },
        span(),
        Some(ty),
    )
}

fn build_multi_poly_program(hot_const: i32) -> Program {
    let a = var("a");
    let poly_ty = fun(a.clone(), a.clone());
    let int = bare("Prelude", "Int");
    let str_t = bare("Prelude", "String");

    let cold_a = val_item(
        "cold_a",
        vec!["a".into()],
        poly_ty.clone(),
        lam(
            "x",
            a.clone(),
            Expr::with_ty(ExprKind::Local("x".into()), span(), Some(a.clone())),
        ),
    );
    let cold_b = val_item(
        "cold_b",
        vec!["a".into()],
        poly_ty.clone(),
        lam(
            "x",
            a.clone(),
            Expr::with_ty(ExprKind::Local("x".into()), span(), Some(a.clone())),
        ),
    );
    let hot_c = val_item(
        "hot_c",
        vec!["a".into()],
        poly_ty,
        lam(
            "x",
            a.clone(),
            Expr::with_ty(
                ExprKind::Block(
                    vec![Stmt::Expr(Expr::with_ty(
                        ExprKind::Lit(Lit::Int(hot_const)),
                        span(),
                        Some(int.clone()),
                    ))],
                    Box::new(Expr::with_ty(
                        ExprKind::Local("x".into()),
                        span(),
                        Some(a.clone()),
                    )),
                ),
                span(),
                Some(a),
            ),
        ),
    );

    let call_a = app(
        global_ty(
            "Main",
            "cold_a",
            vec![int.clone()],
            fun(int.clone(), int.clone()),
        ),
        Expr::with_ty(ExprKind::Lit(Lit::Int(1)), span(), Some(int.clone())),
        Some(int.clone()),
    );
    let call_b = app(
        global_ty(
            "Main",
            "cold_b",
            vec![str_t.clone()],
            fun(str_t.clone(), str_t.clone()),
        ),
        Expr::with_ty(
            ExprKind::Lit(Lit::String("s".into())),
            span(),
            Some(str_t.clone()),
        ),
        Some(str_t),
    );
    let call_c = app(
        global_ty(
            "Main",
            "hot_c",
            vec![int.clone()],
            fun(int.clone(), int.clone()),
        ),
        Expr::with_ty(ExprKind::Lit(Lit::Int(7)), span(), Some(int.clone())),
        Some(int.clone()),
    );
    let main_body = Expr::with_ty(
        ExprKind::Block(
            vec![Stmt::Expr(call_a), Stmt::Expr(call_b)],
            Box::new(call_c),
        ),
        span(),
        Some(int.clone()),
    );
    let main_item = val_item("main", Vec::new(), int, main_body);

    let m = empty_mod("Main", vec![cold_a, cold_b, hot_c, main_item], Vec::new());
    base_program(vec![m])
}

fn profile_hot_c(target: &Program) -> VmProfile {
    let hashes = compute_program_body_hashes(target);
    let mut profile = VmProfile::new(VmProfileHeader::new(
        "0.5.0",
        TargetAssumptions::default(),
        "spec-priority",
        "Main",
        "main",
    ));
    for (name, calls) in [
        ("main", 1u64),
        ("cold_a", 1u64),
        ("cold_b", 2u64),
        ("hot_c", 50_000u64),
    ] {
        profile.entries.push(FunctionProfileEntry {
            identity: ProfileIdentity {
                module: "Main".into(),
                name: name.into(),
                ordinal: 0,
                body_hash: hashes[&("Main".into(), name.into())].clone(),
            },
            counts: FunctionProfile {
                call_count: calls,
                ..FunctionProfile::default()
            },
        });
    }
    profile
}

#[test]
fn matching_profile_admits_hot_def_first_and_falls_back_cold_under_fixed_budget() {
    let prog = build_multi_poly_program(10);
    let roots = vec![("Main".into(), "main".into())];
    let prims = PrimitiveTable::target_64();
    // Budget for exactly 2 specialized instances: `main` + 1 polymorphic callee.
    let tight = SpecializeConfig {
        max_instances: 2,
        ..SpecializeConfig::default()
    };

    // Baseline without profile: hard budget error on the second polymorphic call.
    let err = specialize(&prog, &roots, &prims, &tight).expect_err("tight budget fails baseline");
    assert!(matches!(
        err,
        SpecializeError::BudgetExceeded {
            kind: BudgetKind::MaxInstances,
            limit: 2,
            ..
        }
    ));

    // With validated profile: `hot_c` claims the single polymorphic slot while
    // `cold_a` and `cold_b` gracefully fall back to uniform boxed cells.
    let validated = profile_hot_c(&prog).validate_against_program(&prog);
    assert_eq!(validated.matched_count(), 4);
    let out = specialize_with_profile(&prog, &roots, &prims, &tight, &validated)
        .expect("profile-guided specialization falls back cold calls cleanly");

    assert_eq!(out.stats.specialized_instances, 2);
    assert_eq!(out.stats.fallback_definitions, 2);
    let hot_spec = out
        .definitions
        .values()
        .find(|d| d.source == ("Main".into(), "hot_c".into()))
        .expect("hot_c definition");
    assert_eq!(hot_spec.mode, DefMode::Specialized);

    for cold_name in ["cold_a", "cold_b"] {
        let cold_def = out
            .definitions
            .values()
            .find(|d| d.source == ("Main".into(), cold_name.into()))
            .expect("cold definition");
        assert_eq!(
            cold_def.mode,
            DefMode::Fallback(FallbackReason::ProfileBudgetFallback)
        );
    }

    // Identical inputs must produce identical specialized output.
    let out_repeat = specialize_with_profile(&prog, &roots, &prims, &tight, &validated)
        .expect("reproducible run");
    assert_eq!(out, out_repeat);
}

#[test]
fn stale_profile_rejects_edited_hot_def_and_falls_back_to_heuristic() {
    let original = build_multi_poly_program(10);
    let edited = build_multi_poly_program(99);
    let validated = profile_hot_c(&original).validate_against_program(&edited);
    assert_eq!(validated.stale_count(), 1);
    assert!(validated.function("Main", "hot_c").is_none());

    let roots = vec![("Main".into(), "main".into())];
    let prims = PrimitiveTable::target_64();
    let generous = SpecializeConfig::default();
    let baseline = specialize(&edited, &roots, &prims, &generous).expect("baseline");
    let with_stale =
        specialize_with_profile(&edited, &roots, &prims, &generous, &validated).expect("stale");
    assert_eq!(with_stale.definitions.len(), baseline.definitions.len());
    assert_eq!(
        with_stale.stats.specialized_instances,
        baseline.stats.specialized_instances
    );
}
