//! Unit tests for quantified dictionary normalization and specialization in `opt`.

use std::collections::BTreeMap;

use flick_ir::{
    Dict, Expr, ExprKind, FileId, InlineHint, Item, ItemKind, Lit, Module, Param, Pat, Span, Stage,
};

use crate::Known;

#[test]
#[allow(clippy::too_many_lines)]
fn quantified_specialization_shares_static_copy_and_preserves_dynamic_and_partial() {
    use flick_ir::InstanceInfo;

    use crate::dict_norm::NoInstanceLookup;
    use crate::opt::specialize::normalize::{
        CombinedInstanceLookup, count_expr_quant_nodes, normalize_module_dicts,
    };

    let at = Span::new(FileId::new(0), 0, 0);
    let known = Known::of(&[]);

    let inst_quant_r = Item {
        span: at,
        kind: ItemKind::Instance {
            info: Box::new(InstanceInfo {
                module: "App".into(),
                name: "QuantTrans ReaderT".into(),
                class: ("App".into(), "QuantTrans".into()),
                span: (0, 0),
                context: Vec::new(),
                supers: vec![(
                    "Monad".into(),
                    Dict::Lambda {
                        params: vec!["$q0".into()],
                        body: Box::new(Dict::Instance {
                            module: "App".into(),
                            name: "Monad ReaderT".into(),
                            args: vec![Dict::Given("$q0".into())],
                        }),
                    },
                )],
                derived: None,
                defaults: Vec::new(),
                generic: None,
                enumerates: None,
            }),
            methods: Vec::new(),
        },
    };
    let inst_quant_e = Item {
        span: at,
        kind: ItemKind::Instance {
            info: Box::new(InstanceInfo {
                module: "App".into(),
                name: "QuantTrans ExceptT".into(),
                class: ("App".into(), "QuantTrans".into()),
                span: (0, 0),
                context: Vec::new(),
                supers: vec![(
                    "Monad".into(),
                    Dict::Lambda {
                        params: vec!["$q0".into()],
                        body: Box::new(Dict::Instance {
                            module: "App".into(),
                            name: "Monad ExceptT".into(),
                            args: vec![Dict::Given("$q0".into())],
                        }),
                    },
                )],
                derived: None,
                defaults: Vec::new(),
                generic: None,
                enumerates: None,
            }),
            methods: Vec::new(),
        },
    };
    let inst_monad_r = Item {
        span: at,
        kind: ItemKind::Instance {
            info: Box::new(InstanceInfo {
                module: "App".into(),
                name: "Monad ReaderT".into(),
                class: ("App".into(), "Monad".into()),
                span: (0, 0),
                context: vec!["Monad m".into()],
                supers: Vec::new(),
                derived: None,
                defaults: Vec::new(),
                generic: None,
                enumerates: None,
            }),
            methods: Vec::new(),
        },
    };
    let inst_monad_e = Item {
        span: at,
        kind: ItemKind::Instance {
            info: Box::new(InstanceInfo {
                module: "App".into(),
                name: "Monad ExceptT".into(),
                class: ("App".into(), "Monad".into()),
                span: (0, 0),
                context: vec!["Monad m".into()],
                supers: Vec::new(),
                derived: None,
                defaults: Vec::new(),
                generic: None,
                enumerates: None,
            }),
            methods: Vec::new(),
        },
    };
    let inst_monad_id = Item {
        span: at,
        kind: ItemKind::Instance {
            info: Box::new(InstanceInfo {
                module: "App".into(),
                name: "Monad Identity".into(),
                class: ("App".into(), "Monad".into()),
                span: (0, 0),
                context: Vec::new(),
                supers: Vec::new(),
                derived: None,
                defaults: Vec::new(),
                generic: None,
                enumerates: None,
            }),
            methods: Vec::new(),
        },
    };

    // consumer [t0, t1, m] x = (t0.Monad(t1.Monad(m))).pure x
    let consumer = Item {
        span: at,
        kind: ItemKind::Value {
            name: "consumer".into(),
            type_params: Vec::new(),
            dicts: vec!["t0".into(), "t1".into(), "m".into()],
            dict_constraints: Vec::new(),
            ty: None,
            inline: Some(InlineHint::Never),
            optimize: None,
            body: Expr::new(
                ExprKind::Lambda {
                    params: vec![Param {
                        pat: Pat::Bind("x".into()),
                        stage: Stage::Pure,
                        ty: None,
                        binder_types: Vec::new(),
                    }],
                    body: Box::new(Expr::new(
                        ExprKind::App {
                            func: Box::new(Expr::new(
                                ExprKind::Method {
                                    dict: Dict::Apply {
                                        func: Box::new(Dict::Super {
                                            dict: Box::new(Dict::Given("t0".into())),
                                            class: "Monad".into(),
                                        }),
                                        args: vec![Dict::Apply {
                                            func: Box::new(Dict::Super {
                                                dict: Box::new(Dict::Given("t1".into())),
                                                class: "Monad".into(),
                                            }),
                                            args: vec![Dict::Given("m".into())],
                                        }],
                                    },
                                    name: "pure".into(),
                                    type_args: Vec::new(),
                                },
                                at,
                            )),
                            arg: Box::new(Expr::new(ExprKind::Local("x".into()), at)),
                            stage: Stage::Pure,
                            arg_first: false,
                        },
                        at,
                    )),
                },
                at,
            ),
        },
    };

    let call_consumer = |dicts: Vec<Dict>| {
        Expr::new(
            ExprKind::App {
                func: Box::new(Expr::new(
                    ExprKind::Dicts(
                        Box::new(Expr::new(
                            ExprKind::Global {
                                module: "App".into(),
                                name: "consumer".into(),
                                type_args: Vec::new(),
                            },
                            at,
                        )),
                        dicts,
                    ),
                    at,
                )),
                arg: Box::new(Expr::new(ExprKind::Lit(Lit::Int(42)), at)),
                stage: Stage::Pure,
                arg_first: false,
            },
            at,
        )
    };

    let qr = Dict::Instance {
        module: "App".into(),
        name: "QuantTrans ReaderT".into(),
        args: Vec::new(),
    };
    let qe = Dict::Instance {
        module: "App".into(),
        name: "QuantTrans ExceptT".into(),
        args: Vec::new(),
    };
    let mid = Dict::Instance {
        module: "App".into(),
        name: "Monad Identity".into(),
        args: Vec::new(),
    };

    // Two static calls (must share ONE $q_ copy), one all-dynamic-transformers call (Variant D:
    // ZERO benefit -> no copy), and one mixed partial call (static t0, dynamic Field t1 ->
    // partial copy keeping t1 runtime and eliminating outer Apply).
    let caller_static_1 = Item {
        span: at,
        kind: ItemKind::Value {
            name: "caller_static_1".into(),
            type_params: Vec::new(),
            dicts: Vec::new(),
            dict_constraints: Vec::new(),
            ty: None,
            inline: None,
            optimize: None,
            body: call_consumer(vec![qr.clone(), qe.clone(), mid.clone()]),
        },
    };
    let caller_static_2 = Item {
        span: at,
        kind: ItemKind::Value {
            name: "caller_static_2".into(),
            type_params: Vec::new(),
            dicts: Vec::new(),
            dict_constraints: Vec::new(),
            ty: None,
            inline: None,
            optimize: None,
            body: call_consumer(vec![qr.clone(), qe, mid.clone()]),
        },
    };
    let caller_dyn_no_benefit = Item {
        span: at,
        kind: ItemKind::Value {
            name: "caller_dyn_no_benefit".into(),
            type_params: Vec::new(),
            dicts: Vec::new(),
            dict_constraints: Vec::new(),
            ty: None,
            inline: None,
            optimize: None,
            body: call_consumer(vec![
                Dict::Field("f0".into()),
                Dict::Field("f1".into()),
                mid.clone(),
            ]),
        },
    };
    let caller_partial = Item {
        span: at,
        kind: ItemKind::Value {
            name: "caller_partial".into(),
            type_params: Vec::new(),
            dicts: Vec::new(),
            dict_constraints: Vec::new(),
            ty: None,
            inline: None,
            optimize: None,
            body: call_consumer(vec![qr, Dict::Field("f1".into()), mid]),
        },
    };

    let mut module = Module {
        builtin: false,
        name: "App".into(),
        types: Vec::new(),
        preambles: Vec::new(),
        labels: BTreeMap::new(),
        records: BTreeMap::new(),
        package: None,
        items: vec![
            inst_quant_r,
            inst_quant_e,
            inst_monad_r,
            inst_monad_e,
            inst_monad_id,
            consumer,
            caller_static_1,
            caller_static_2,
            caller_dyn_no_benefit,
            caller_partial,
        ],
        exports: flick_ir::Exports::default(),
        initialization: flick_ir::Initialization::default(),
    };

    module.exports.no_alloc.push(flick_ir::NoAlloc {
        item: "consumer".into(),
        span: at,
    });
    let lookup = CombinedInstanceLookup::new(&module, &NoInstanceLookup);
    normalize_module_dicts(&mut module, &lookup);
    super::specialize::specialize_with_types(
        &mut module,
        &|_: &str, _: &str| None,
        &known,
        &lookup,
        true,
        true,
    );

    let q_copies: Vec<(&str, &[String], &Expr)> = module
        .items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::Value {
                name,
                dicts,
                inline,
                body,
                ..
            } if name.starts_with("consumer$q_") => {
                // a copy is the function itself, and keeps its hint
                assert_eq!(*inline, Some(InlineHint::Never), "{name}");
                Some((name.as_str(), dicts.as_slice(), body))
            }
            _ => None,
        })
        .collect();
    assert_eq!(
        q_copies.len(),
        2,
        "expected exactly 1 fully-static copy (shared by 2 callers) + 1 partial copy: {q_copies:?}"
    );

    let marked =
        (module.exports.no_alloc.iter()).filter(|mark| mark.item.starts_with("consumer$q_"));
    assert_eq!(marked.count(), q_copies.len());

    let full_copy = q_copies
        .iter()
        .find(|(_, dicts, _)| dicts.is_empty())
        .expect("fully static copy");
    assert_eq!(count_expr_quant_nodes(full_copy.2), 0);

    let partial_copy = q_copies
        .iter()
        .find(|(_, dicts, _)| *dicts == ["t1"])
        .expect("partial copy keeping dynamic t1");
    assert_eq!(
        count_expr_quant_nodes(partial_copy.2),
        1,
        "partial copy reduces outer ReaderT Apply (2 -> 1) while keeping inner t1 Apply"
    );

    // Both static callers target the exact same shared copy.
    let target_of = |caller: &str| {
        let body = module
            .items
            .iter()
            .find_map(|item| match &item.kind {
                ItemKind::Value { name, body, .. } if name == caller => Some(body),
                _ => None,
            })
            .expect("caller");
        let (head, _) = body.spine();
        match &head.kind {
            ExprKind::Global { name, .. } => name.clone(),
            ExprKind::Dicts(inner, _) => match &inner.kind {
                ExprKind::Global { name, .. } => name.clone(),
                other => panic!("expected Global inside Dicts, got {other:?}"),
            },
            other => panic!("unexpected call head for {caller}: {other:?}"),
        }
    };
    assert_eq!(target_of("caller_static_1"), full_copy.0);
    assert_eq!(target_of("caller_static_2"), full_copy.0);
    assert_eq!(target_of("caller_dyn_no_benefit"), "consumer");
    assert_eq!(target_of("caller_partial"), partial_copy.0);
}

#[test]
fn instantiate_respects_abstract_dictionary_shadowing() {
    use crate::dict_norm::NoInstanceLookup;
    use crate::opt::specialize::instantiate_with_instances;

    let at = Span::new(FileId::new(0), 0, 0);
    let known = Known::of(&[]);
    let mut expr = Expr::new(
        ExprKind::Abstract(
            vec!["Monad m".into()],
            Box::new(Expr::new(
                ExprKind::Method {
                    dict: Dict::Given("Monad m".into()),
                    name: "pure".into(),
                    type_args: Vec::new(),
                },
                at,
            )),
        ),
        at,
    );
    let replacement = Dict::Instance {
        module: "App".into(),
        name: "Monad Identity".into(),
        args: Vec::new(),
    };
    instantiate_with_instances(
        &mut expr,
        &[("Monad m", &replacement)],
        &known,
        &NoInstanceLookup,
        true,
    );
    let ExprKind::Abstract(_, inner) = &expr.kind else {
        panic!("expected Abstract");
    };
    let ExprKind::Method { dict, .. } = &inner.kind else {
        panic!("expected Method");
    };
    assert_eq!(
        *dict,
        Dict::Given("Monad m".into()),
        "inner Abstract must shadow outer given"
    );
}
