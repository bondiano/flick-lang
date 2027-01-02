use std::collections::BTreeMap;

use flick_ir::{
    Expr, ExprKind, FileId, Item, ItemKind, Lit, Module, Param, ParamRetention, Pat, RecordField,
    ResultOwnership, Span, Stage, Stmt, SubobjectPath,
};

use super::{ModuleOwnershipPlan, scalarize_private_scratch_slots};

fn at(kind: ExprKind) -> Expr {
    Expr::new(kind, Span::new(FileId::new(0), 0, 1))
}

fn val(name: &str, params: &[&str], body: Expr) -> Item {
    let body = if params.is_empty() {
        body
    } else {
        at(ExprKind::Lambda {
            params: params
                .iter()
                .map(|p| Param {
                    pat: Pat::Bind((*p).into()),
                    stage: Stage::Pure,
                    ty: None,
                    binder_types: Vec::new(),
                })
                .collect(),
            body: Box::new(body),
        })
    };
    Item {
        kind: ItemKind::Value {
            name: name.into(),
            type_params: Vec::new(),
            dicts: Vec::new(),
            dict_constraints: Vec::new(),
            ty: None,
            inline: None,
            optimize: None,
            body,
        },
        span: Span::new(FileId::new(0), 0, 1),
    }
}

fn empty_module(name: &str, items: Vec<Item>) -> Module {
    Module {
        name: name.into(),
        items,
        types: Vec::new(),
        preambles: Vec::new(),
        labels: BTreeMap::new(),
        initialization: flick_ir::Initialization::default(),
        records: BTreeMap::new(),
        package: None,
        exports: flick_ir::Exports::default(),
        builtin: false,
    }
}

#[test]
fn exclusive_update_and_shared_twin_split_cleanly() {
    let exclusive = at(ExprKind::Block(
        vec![Stmt::let_bind(
            Pat::Bind("r".into()),
            at(ExprKind::Record(vec![
                ("x".into(), at(ExprKind::Lit(Lit::Int(1)))),
                ("y".into(), at(ExprKind::Lit(Lit::Int(2)))),
            ])),
        )],
        Box::new(at(ExprKind::Update(
            Box::new(at(ExprKind::Local("r".into()))),
            vec![("x".into(), at(ExprKind::Lit(Lit::Int(9))))],
        ))),
    ));
    let shared_twin = at(ExprKind::Block(
        vec![
            Stmt::let_bind(
                Pat::Bind("r".into()),
                at(ExprKind::Record(vec![(
                    "x".into(),
                    at(ExprKind::Lit(Lit::Int(1))),
                )])),
            ),
            Stmt::let_bind(
                Pat::Bind("r2".into()),
                at(ExprKind::Update(
                    Box::new(at(ExprKind::Local("r".into()))),
                    vec![("x".into(), at(ExprKind::Lit(Lit::Int(9))))],
                )),
            ),
        ],
        Box::new(at(ExprKind::Tuple(vec![
            at(ExprKind::Local("r".into())),
            at(ExprKind::Local("r2".into())),
        ]))),
    ));
    let module = empty_module(
        "App.Main",
        vec![val("excl", &[], exclusive), val("twin", &[], shared_twin)],
    );
    let plan = ModuleOwnershipPlan::for_module(&module, &|_, _| None);
    assert_eq!(plan.stats.exclusive_updates, 1);
    assert_eq!(plan.stats.declined_live_after_update, 1);
    assert_eq!(plan.evidence.len(), 1);
    assert_eq!(plan.evidence[0].item, "excl");
}

#[test]
fn read_only_loan_remains_valid_when_parent_is_shared() {
    let reader = at(ExprKind::Field(
        Box::new(at(ExprKind::Local("r".into()))),
        RecordField::from("x"),
    ));
    let module = empty_module("App.Reader", vec![val("get_x", &["r"], reader)]);
    let plan = ModuleOwnershipPlan::for_module(&module, &|_, _| None);
    let summary = plan.summaries.get("get_x").expect("summary");
    assert_eq!(summary.params[0].retention, ParamRetention::ReadLoanOnly);
    assert_eq!(summary.params[0].read_loan_fields, vec!["x".to_owned()]);
    assert_eq!(plan.stats.read_loans, 1);
    let loan = plan.read_loans.values().next().expect("read loan");
    assert!(loan.parent_may_be_shared);
    assert_eq!(loan.path, SubobjectPath::field("x"));
}

#[test]
fn cross_module_helper_summary_propagates_passthrough_and_invalidation() {
    let helper_mod = empty_module(
        "App.Helper",
        vec![
            val("id", &["x"], at(ExprKind::Local("x".into()))),
            val(
                "retain",
                &["x"],
                at(ExprKind::Tuple(vec![
                    at(ExprKind::Local("x".into())),
                    at(ExprKind::Lit(Lit::Int(1))),
                ])),
            ),
        ],
    );
    let helper_plan = ModuleOwnershipPlan::for_module(&helper_mod, &|_, _| None);
    let id_sum = helper_plan.summaries.get("id").expect("id summary");
    assert_eq!(id_sum.params[0].retention, ParamRetention::ConsumedNoRetain);
    assert_eq!(id_sum.result, ResultOwnership::PassthroughParam(0));
    let ret_sum = helper_plan.summaries.get("retain").expect("retain summary");
    assert_eq!(
        ret_sum.params[0].retention,
        ParamRetention::RetainedOrShared
    );

    // Caller passing fresh record through `App.Helper.id` preserves exclusivity;
    // passing through `App.Helper.retain` marks it shared.
    let caller_ok = at(ExprKind::Block(
        vec![Stmt::let_bind(
            Pat::Bind("r".into()),
            at(ExprKind::App {
                func: Box::new(at(ExprKind::Global {
                    module: "App.Helper".into(),
                    name: "id".into(),
                    type_args: Vec::new(),
                })),
                arg: Box::new(at(ExprKind::Record(vec![(
                    "x".into(),
                    at(ExprKind::Lit(Lit::Int(1))),
                )]))),
                stage: Stage::Pure,
                arg_first: false,
            }),
        )],
        Box::new(at(ExprKind::Update(
            Box::new(at(ExprKind::Local("r".into()))),
            vec![("x".into(), at(ExprKind::Lit(Lit::Int(2))))],
        ))),
    ));
    let caller_mod = empty_module("App.Caller", vec![val("use_id", &[], caller_ok)]);
    let caller_plan = ModuleOwnershipPlan::for_module(&caller_mod, &|m, n| {
        (m == "App.Helper")
            .then(|| helper_plan.summaries.get(n).cloned())
            .flatten()
    });
    assert_eq!(caller_plan.stats.exclusive_updates, 1);
}

#[test]
fn private_scratch_slot_scalarizes_and_closure_capture_declines() {
    let loop_body = at(ExprKind::Block(
        vec![
            Stmt::Var {
                name: "acc".into(),
                ty: None,
                value: at(ExprKind::Record(vec![
                    ("total".into(), at(ExprKind::Lit(Lit::Int(0)))),
                    ("count".into(), at(ExprKind::Lit(Lit::Int(0)))),
                ])),
            },
            Stmt::Expr(at(ExprKind::Loop {
                condition: Box::new(at(ExprKind::Lit(Lit::Bool(false)))),
                body: Box::new(at(ExprKind::Block(
                    vec![Stmt::Assign(
                        "acc".into(),
                        at(ExprKind::Update(
                            Box::new(at(ExprKind::Var("acc".into()))),
                            vec![(
                                "total".into(),
                                at(ExprKind::Field(
                                    Box::new(at(ExprKind::Var("acc".into()))),
                                    RecordField::from("total"),
                                )),
                            )],
                        )),
                    )],
                    Box::new(at(ExprKind::Lit(Lit::Unit))),
                ))),
            })),
        ],
        Box::new(at(ExprKind::Var("acc".into()))),
    ));
    let captured = at(ExprKind::Block(
        vec![
            Stmt::Var {
                name: "acc".into(),
                ty: None,
                value: at(ExprKind::Record(vec![(
                    "total".into(),
                    at(ExprKind::Lit(Lit::Int(0))),
                )])),
            },
            Stmt::let_bind(
                Pat::Bind("f".into()),
                at(ExprKind::Lambda {
                    params: vec![Param {
                        pat: Pat::Wild,
                        stage: Stage::Pure,
                        ty: None,
                        binder_types: Vec::new(),
                    }],
                    body: Box::new(at(ExprKind::Var("acc".into()))),
                }),
            ),
            Stmt::Assign(
                "acc".into(),
                at(ExprKind::Update(
                    Box::new(at(ExprKind::Var("acc".into()))),
                    vec![("total".into(), at(ExprKind::Lit(Lit::Int(1))))],
                )),
            ),
        ],
        Box::new(at(ExprKind::Local("f".into()))),
    ));

    let mut module = empty_module(
        "App.Scratch",
        vec![val("sum", &[], loop_body), val("escaped", &[], captured)],
    );
    let plan = ModuleOwnershipPlan::for_module(&module, &|_, _| None);
    assert_eq!(plan.stats.scratch_slots, 1);
    assert_eq!(plan.stats.dest_aggregates, 1);
    assert_eq!(plan.stats.declined_captured, 1);
    assert_eq!(plan.stats.declined_scratch_slots, 1);
    let scalarized = scalarize_private_scratch_slots(&mut module);
    assert_eq!(scalarized, 1);
}

/// Each round learns one call more, so in a chain longer than the rounds the
/// first functions would still look as if nothing kept their argument.
#[test]
fn a_chain_longer_than_the_rounds_counts_as_kept() {
    let mut items: Vec<Item> = (0..12)
        .map(|i| {
            let next = at(ExprKind::Global {
                module: "App.Chain".into(),
                name: format!("f{}", i + 1),
                type_args: Vec::new(),
            });
            let call = at(ExprKind::App {
                func: Box::new(next),
                arg: Box::new(at(ExprKind::Local("x".into()))),
                stage: Stage::Pure,
                arg_first: false,
            });
            val(&format!("f{i}"), &["x"], call)
        })
        .collect();
    let kept = at(ExprKind::Tuple(vec![at(ExprKind::Local("x".into()))]));
    items.push(val("f12", &["x"], kept));
    let plan = ModuleOwnershipPlan::for_module(&empty_module("App.Chain", items), &|_, _| None);
    let first = plan.summaries.get("f0").map(|s| s.params[0].retention);
    assert!(
        matches!(first, None | Some(ParamRetention::RetainedOrShared)),
        "{first:?}"
    );
}
