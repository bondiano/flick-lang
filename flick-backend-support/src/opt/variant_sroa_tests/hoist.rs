use std::collections::BTreeMap;

use super::super::variant_sroa::hoist_constants;
use super::{app_con1, bool_ty, expr, expr_ty, has_con, int_ty, none_con, opt_ty, some_con, span};
use flick_ir::{ExprKind, Item, ItemKind, Lit, Module, Param, Pat, Stage};

#[test]
fn hoist_constants_lifts_and_deduplicates_inside_functions() {
    let opt_int = opt_ty(int_ty());
    let make_some_7 = || {
        app_con1(
            some_con(int_ty()),
            expr_ty(ExprKind::Lit(Lit::Int(7)), int_ty()),
            opt_int.clone(),
        )
    };
    let make_some_none = || {
        let opt_opt = opt_ty(opt_int.clone());
        app_con1(
            some_con(opt_int.clone()),
            expr_ty(ExprKind::Con(none_con(int_ty())), opt_int.clone()),
            opt_opt,
        )
    };
    let mut module = Module {
        builtin: false,
        name: "App.Test".into(),
        items: vec![
            // Top-level constant should NOT be re-hoisted
            Item {
                kind: ItemKind::Value {
                    name: "top_const".into(),
                    type_params: Vec::new(),
                    dicts: Vec::new(),
                    dict_constraints: Vec::new(),
                    ty: Some(opt_int.clone()),
                    inline: None,
                    optimize: None,
                    body: make_some_7(),
                },
                span: span(),
            },
            // Function containing two identical `Some 7` and one `Some None`
            Item {
                kind: ItemKind::Value {
                    name: "f".into(),
                    type_params: Vec::new(),
                    dicts: Vec::new(),
                    dict_constraints: Vec::new(),
                    ty: None,
                    inline: None,
                    optimize: None,
                    body: expr(ExprKind::Lambda {
                        params: vec![Param {
                            pat: Pat::Bind("b".into()),
                            stage: Stage::Pure,
                            ty: Some(bool_ty()),
                            binder_types: vec![("b".into(), bool_ty())],
                        }],
                        body: Box::new(expr(ExprKind::Tuple(vec![
                            make_some_7(),
                            make_some_7(),
                            make_some_none(),
                        ]))),
                    }),
                },
                span: span(),
            },
        ],
        types: Vec::new(),
        preambles: Vec::new(),
        labels: BTreeMap::new(),
        initialization: flick_ir::Initialization::default(),
        records: BTreeMap::new(),
        package: None,
        exports: flick_ir::Exports::default(),
    };

    assert!(hoist_constants(&mut module, true));
    let hoisted: Vec<&str> = module
        .items
        .iter()
        .filter_map(|i| match &i.kind {
            ItemKind::Value { name, .. } if name.starts_with("$c_") => Some(name.as_str()),
            _ => None,
        })
        .collect();
    assert_eq!(
        hoisted,
        vec!["$c_0", "$c_1"],
        "Some 7 deduplicated + Some None hoisted"
    );
    // top_const kept its direct constructor
    let ItemKind::Value { body: top_body, .. } = &module.items[0].kind else {
        panic!();
    };
    assert!(has_con(top_body, "Some"));
    // f now references $c_0 twice and $c_1 once
    let ItemKind::Value { body: f_body, .. } = &module.items[1].kind else {
        panic!();
    };
    let ExprKind::Lambda { body: lam_body, .. } = &f_body.kind else {
        panic!();
    };
    let ExprKind::Tuple(items) = &lam_body.kind else {
        panic!();
    };
    assert!(matches!(&items[0].kind, ExprKind::Global { name, .. } if name == "$c_0"));
    assert!(matches!(&items[1].kind, ExprKind::Global { name, .. } if name == "$c_0"));
    assert!(matches!(&items[2].kind, ExprKind::Global { name, .. } if name == "$c_1"));
}
