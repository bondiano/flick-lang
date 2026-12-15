//! Unit tests for superclass, opened-module, and named dictionary resolution (#807).

use flick_ir::{Dict, ExprKind, Lit, Stmt};

use super::{
    DefTable, DictEnv, Env, EvalBudget, EvalConfig, EvalOutcome, Known, NoPrimitives, Value, app,
    evaluate, ex, int, lam, local,
};

fn string_lit(s: &str) -> flick_ir::Expr {
    ex(ExprKind::Lit(Lit::String(s.to_owned())))
}

#[test]
fn dict_value_and_super_projection_resolve_through_explicit_frames() {
    let mut defs = DefTable::default();
    let show_dict = ex(ExprKind::Dictionary(vec![(
        "show".to_owned(),
        lam(&["n"], string_lit("from-super")),
    )]));
    let display_dict = ex(ExprKind::Dictionary(vec![
        ("$Prelude.Show".to_owned(), show_dict),
        ("display".to_owned(), lam(&["n"], string_lit("disp"))),
    ]));
    defs.insert_value("App", "custom_display", Vec::new(), display_dict);

    let call = app(
        ex(ExprKind::Method {
            dict: Dict::Super {
                dict: Box::new(Dict::Value {
                    module: "App".to_owned(),
                    name: "custom_display".to_owned(),
                }),
                class: "Prelude.Show".to_owned(),
            },
            name: "show".to_owned(),
            type_args: Vec::new(),
        }),
        int(7),
    );
    let known = Known::of(&[]);
    let config = EvalConfig::default();
    let mut budget = EvalBudget::new(&config, config.max_module_steps);
    let out = evaluate(
        &call,
        &defs,
        Env::default(),
        DictEnv::default(),
        &known,
        &NoPrimitives,
        &mut budget,
    );
    match out {
        EvalOutcome::Known(Value::String(s)) => assert_eq!(&*s, "from-super"),
        other => panic!("expected Known(\"from-super\"), got {other:?}"),
    }
}

#[test]
fn dict_opened_reads_dictionary_field_from_known_module_record() {
    let defs = DefTable::default();
    let dict_expr = ex(ExprKind::Dictionary(vec![(
        "show".to_owned(),
        lam(&["x"], string_lit("opened-ok")),
    )]));
    let packed = ex(ExprKind::Record(vec![("showing".to_owned(), dict_expr)]));
    let block = ex(ExprKind::Block(
        vec![Stmt::Let {
            pat: flick_ir::Pat::Bind("m".to_owned()),
            value: packed,
            binder_types: Vec::new(),
        }],
        Box::new(app(
            ex(ExprKind::Method {
                dict: Dict::Opened {
                    binder: "m".to_owned(),
                    field: "showing".to_owned(),
                },
                name: "show".to_owned(),
                type_args: Vec::new(),
            }),
            int(1),
        )),
    ));
    let known = Known::of(&[]);
    let config = EvalConfig::default();
    let mut budget = EvalBudget::new(&config, config.max_module_steps);
    let out = evaluate(
        &block,
        &defs,
        Env::default(),
        DictEnv::default(),
        &known,
        &NoPrimitives,
        &mut budget,
    );
    match out {
        EvalOutcome::Known(Value::String(s)) => assert_eq!(&*s, "opened-ok"),
        other => panic!("expected Known(\"opened-ok\"), got {other:?}"),
    }

    // Dynamic (unbound) opened module binder stops cleanly with DynamicRead.
    let dynamic_call = app(
        ex(ExprKind::Method {
            dict: Dict::Opened {
                binder: "dyn_m".to_owned(),
                field: "showing".to_owned(),
            },
            name: "show".to_owned(),
            type_args: Vec::new(),
        }),
        local("x"),
    );
    let mut budget2 = EvalBudget::new(&config, config.max_module_steps);
    let out2 = evaluate(
        &dynamic_call,
        &defs,
        Env::default(),
        DictEnv::default(),
        &known,
        &NoPrimitives,
        &mut budget2,
    );
    assert!(matches!(
        out2,
        EvalOutcome::Stopped(super::StopReason::DynamicRead)
    ));
}
