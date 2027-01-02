//! End-to-end whole-program specialization tests for quantified `Dict::Lambda`/`Dict::Apply`.

use flick_ir::{Dict, Expr, ExprKind, InstanceInfo, Item, ItemKind, Lit};

use super::eval::{FixtureEval, Val};
use super::{bare, base_program, empty_mod, span};
use crate::layout::PrimitiveTable;
use crate::specialize::{SpecializeConfig, specialize};

#[test]
#[allow(clippy::too_many_lines)]
fn quantified_super_apply_devirtualizes_and_preserves_dynamic_identities() {
    use flick_ir::{BinOp, Param, Pat, Stage, TypeInterner};

    use crate::specialize::{SpecDict, SpecExpr, SpecExprKind};

    fn has_spec_quant(d: &SpecDict) -> bool {
        match d {
            SpecDict::Lambda { .. } | SpecDict::Apply { .. } => true,
            SpecDict::Instance { args, .. } | SpecDict::Structural { fields: args, .. } => {
                args.iter().any(has_spec_quant)
            }
            SpecDict::Super { dict, .. } => has_spec_quant(dict),
            _ => false,
        }
    }

    fn expr_has_spec_quant(e: &SpecExpr) -> bool {
        match &e.kind {
            SpecExprKind::MethodCall { dict, .. } => has_spec_quant(dict),
            SpecExprKind::CallDirect { dicts, .. }
            | SpecExprKind::CallFallback { dicts, .. }
            | SpecExprKind::CallForeign { dicts, .. }
            | SpecExprKind::Construct { dicts, .. }
            | SpecExprKind::Perform { dicts, .. } => dicts.iter().any(has_spec_quant),
            SpecExprKind::Dicts(inner, dicts) => {
                dicts.iter().any(has_spec_quant) || expr_has_spec_quant(inner)
            }
            SpecExprKind::App { func, arg, .. } | SpecExprKind::Binary(_, func, arg) => {
                expr_has_spec_quant(func) || expr_has_spec_quant(arg)
            }
            SpecExprKind::Lambda { body, .. }
            | SpecExprKind::Box { expr: body, .. }
            | SpecExprKind::Unbox { expr: body, .. } => expr_has_spec_quant(body),
            _ => false,
        }
    }

    let str_t = bare("Prelude", "String");
    let fn_str = TypeInterner::new().fun(str_t.clone(), Stage::Pure, str_t.clone());
    let param_x = Param {
        pat: Pat::Bind("x".into()),
        stage: Stage::Pure,
        ty: Some(str_t.clone()),
        binder_types: vec![("x".into(), str_t.clone())],
    };

    let make_tag_inst = |name: &str, prefix: &str, has_ctx: bool| {
        let context = if has_ctx {
            vec!["Inner m".into()]
        } else {
            Vec::new()
        };
        let body = if has_ctx {
            Expr::with_ty(
                ExprKind::Lambda {
                    params: vec![param_x.clone()],
                    body: Box::new(Expr::with_ty(
                        ExprKind::Binary(
                            BinOp::Concat,
                            Box::new(Expr::with_ty(
                                ExprKind::Lit(Lit::String(prefix.into())),
                                span(),
                                Some(str_t.clone()),
                            )),
                            Box::new(Expr::with_ty(
                                ExprKind::App {
                                    func: Box::new(Expr::with_ty(
                                        ExprKind::Method {
                                            dict: Dict::Given("Inner m".into()),
                                            name: "tag".into(),
                                            type_args: Vec::new(),
                                        },
                                        span(),
                                        Some(fn_str.clone()),
                                    )),
                                    arg: Box::new(Expr::with_ty(
                                        ExprKind::Local("x".into()),
                                        span(),
                                        Some(str_t.clone()),
                                    )),
                                    stage: Stage::Pure,
                                    arg_first: false,
                                },
                                span(),
                                Some(str_t.clone()),
                            )),
                        ),
                        span(),
                        Some(str_t.clone()),
                    )),
                },
                span(),
                Some(fn_str.clone()),
            )
        } else {
            Expr::with_ty(
                ExprKind::Lambda {
                    params: vec![param_x.clone()],
                    body: Box::new(Expr::with_ty(
                        ExprKind::Binary(
                            BinOp::Concat,
                            Box::new(Expr::with_ty(
                                ExprKind::Lit(Lit::String(prefix.into())),
                                span(),
                                Some(str_t.clone()),
                            )),
                            Box::new(Expr::with_ty(
                                ExprKind::Local("x".into()),
                                span(),
                                Some(str_t.clone()),
                            )),
                        ),
                        span(),
                        Some(str_t.clone()),
                    )),
                },
                span(),
                Some(fn_str.clone()),
            )
        };
        Item {
            span: span(),
            kind: ItemKind::Instance {
                info: Box::new(InstanceInfo {
                    module: "App".into(),
                    name: name.into(),
                    class: ("App".into(), "Tag".into()),
                    span: (0, 0),
                    context,
                    supers: Vec::new(),
                    derived: None,
                    defaults: Vec::new(),
                    generic: None,
                    enumerates: None,
                }),
                methods: vec![("tag".into(), body)],
            },
        }
    };

    let make_quant_inst = |name: &str, target_inst: &str| Item {
        span: span(),
        kind: ItemKind::Instance {
            info: Box::new(InstanceInfo {
                module: "App".into(),
                name: name.into(),
                class: ("App".into(), "Quant".into()),
                span: (0, 0),
                context: Vec::new(),
                supers: vec![(
                    "Tag".into(),
                    Dict::Lambda {
                        params: vec!["$q0".into()],
                        body: Box::new(Dict::Instance {
                            module: "App".into(),
                            name: target_inst.into(),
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

    // run_quant [Quant t, Tag m] x = (t.Tag(m)).tag x
    let run_quant = Item {
        span: span(),
        kind: ItemKind::Value {
            name: "run_quant".into(),
            type_params: Vec::new(),
            dicts: vec!["Quant t".into(), "Tag m".into()],
            dict_constraints: Vec::new(),
            ty: Some(fn_str.clone()),
            inline: None,
            optimize: None,
            body: Expr::with_ty(
                ExprKind::Lambda {
                    params: vec![param_x.clone()],
                    body: Box::new(Expr::with_ty(
                        ExprKind::App {
                            func: Box::new(Expr::with_ty(
                                ExprKind::Method {
                                    dict: Dict::Apply {
                                        func: Box::new(Dict::Super {
                                            dict: Box::new(Dict::Given("Quant t".into())),
                                            class: "Tag".into(),
                                        }),
                                        args: vec![Dict::Given("Tag m".into())],
                                    },
                                    name: "tag".into(),
                                    type_args: Vec::new(),
                                },
                                span(),
                                Some(fn_str.clone()),
                            )),
                            arg: Box::new(Expr::with_ty(
                                ExprKind::Local("x".into()),
                                span(),
                                Some(str_t.clone()),
                            )),
                            stage: Stage::Pure,
                            arg_first: false,
                        },
                        span(),
                        Some(str_t.clone()),
                    )),
                },
                span(),
                Some(fn_str.clone()),
            ),
        },
    };

    // Dynamic dictionary values for negative control (must remain dynamic & distinct).
    let make_dyn_base = |name: &str, prefix: &str| Item {
        span: span(),
        kind: ItemKind::Value {
            name: name.into(),
            type_params: Vec::new(),
            dicts: Vec::new(),
            dict_constraints: Vec::new(),
            ty: None,
            inline: None,
            optimize: None,
            body: Expr::new(
                ExprKind::Dictionary(vec![(
                    "tag".into(),
                    Expr::with_ty(
                        ExprKind::Lambda {
                            params: vec![param_x.clone()],
                            body: Box::new(Expr::with_ty(
                                ExprKind::Binary(
                                    BinOp::Concat,
                                    Box::new(Expr::with_ty(
                                        ExprKind::Lit(Lit::String(prefix.into())),
                                        span(),
                                        Some(str_t.clone()),
                                    )),
                                    Box::new(Expr::with_ty(
                                        ExprKind::Local("x".into()),
                                        span(),
                                        Some(str_t.clone()),
                                    )),
                                ),
                                span(),
                                Some(str_t.clone()),
                            )),
                        },
                        span(),
                        Some(fn_str.clone()),
                    ),
                )]),
                span(),
            ),
        },
    };

    let call_rq = |t_dict: Dict, m_dict: Dict, arg: &str| {
        Expr::with_ty(
            ExprKind::App {
                func: Box::new(Expr::with_ty(
                    ExprKind::Dicts(
                        Box::new(Expr::with_ty(
                            ExprKind::Global {
                                module: "App".into(),
                                name: "run_quant".into(),
                                type_args: Vec::new(),
                            },
                            span(),
                            Some(fn_str.clone()),
                        )),
                        vec![t_dict, m_dict],
                    ),
                    span(),
                    Some(fn_str.clone()),
                )),
                arg: Box::new(Expr::with_ty(
                    ExprKind::Lit(Lit::String(arg.into())),
                    span(),
                    Some(str_t.clone()),
                )),
                stage: Stage::Pure,
                arg_first: false,
            },
            span(),
            Some(str_t.clone()),
        )
    };
    let concat = |l: Expr, r: Expr| {
        Expr::with_ty(
            ExprKind::Binary(BinOp::Concat, Box::new(l), Box::new(r)),
            span(),
            Some(str_t.clone()),
        )
    };

    let q_reader = Dict::Instance {
        module: "App".into(),
        name: "Quant ReaderT".into(),
        args: Vec::new(),
    };
    let base_id = Dict::Instance {
        module: "App".into(),
        name: "Tag Identity".into(),
        args: Vec::new(),
    };
    let main_item = Item {
        span: span(),
        kind: ItemKind::Value {
            name: "main".into(),
            type_params: Vec::new(),
            dicts: Vec::new(),
            dict_constraints: Vec::new(),
            ty: Some(str_t.clone()),
            inline: None,
            optimize: None,
            body: concat(
                concat(
                    call_rq(q_reader.clone(), base_id, "0"),
                    call_rq(
                        q_reader.clone(),
                        Dict::Value {
                            module: "App".into(),
                            name: "dyn_a".into(),
                        },
                        "1",
                    ),
                ),
                call_rq(
                    q_reader,
                    Dict::Value {
                        module: "App".into(),
                        name: "dyn_b".into(),
                    },
                    "2",
                ),
            ),
        },
    };

    let program = base_program(vec![empty_mod(
        "App",
        vec![
            make_tag_inst("Tag Identity", "I:", false),
            make_tag_inst("Tag ReaderT", "R:", true),
            make_quant_inst("Quant ReaderT", "Tag ReaderT"),
            run_quant,
            make_dyn_base("dyn_a", "A:"),
            make_dyn_base("dyn_b", "B:"),
            main_item,
        ],
        Vec::new(),
    )]);

    let spec = specialize(
        &program,
        &[("App".into(), "main".into())],
        &PrimitiveTable::target_64(),
        &SpecializeConfig::default(),
    )
    .expect("quantified specialization succeeds");

    // Static specialization of run_quant has zero runtime dicts and zero SpecDict::Apply/Lambda.
    let static_rq = spec
        .definitions
        .values()
        .find(|d| d.source.1 == "run_quant" && d.runtime_dicts.is_empty())
        .expect("fully static run_quant specialization");
    assert!(
        !expr_has_spec_quant(&static_rq.body),
        "static run_quant must eliminate SpecDict::Apply/Lambda: {:#?}",
        static_rq.body
    );

    // Dynamic specialization pins Quant ReaderT (eliminating Apply) while keeping Tag m runtime!
    let dyn_rq = spec
        .definitions
        .values()
        .find(|d| d.source.1 == "run_quant" && d.runtime_dicts == ["Tag m"])
        .expect("partially specialized dynamic run_quant keeping Tag m runtime");
    assert!(
        !expr_has_spec_quant(&dyn_rq.body),
        "partial specialization with static Quant ReaderT eliminates Apply while keeping Tag m dynamic: {:#?}",
        dyn_rq.body
    );

    // Independent runtime oracle: static gives R:I:0, dynamic witnesses keep distinct R:A:1 and R:B:2!
    let mut ev = FixtureEval::new(&spec);
    let res = ev.eval_root("App", "main");
    assert!(
        matches!(res, Val::String(ref s) if s == "R:I:0R:A:1R:B:2"),
        "expected distinct static & dynamic results R:I:0R:A:1R:B:2, got {res:?}"
    );
}
