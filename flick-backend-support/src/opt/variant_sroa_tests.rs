mod hoist;

use super::variant_sroa::split_expr;
use crate::Known;
use flick_ir::{
    Arm, BinOp, Constructor, Expr, ExprKind, FileId, IrType, LangItem, Lit, Namespace, Param, Pat,
    Rep, Span, Stage, Stmt, TypeRef,
};

fn span() -> Span {
    Span::new(FileId::new(0), 0, 0)
}

fn expr(kind: ExprKind) -> Expr {
    Expr::new(kind, span())
}

fn expr_ty(kind: ExprKind, ty: TypeRef) -> Expr {
    Expr::with_ty(kind, span(), Some(ty))
}

fn int_ty() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Prelude".into(),
        name: "Int".into(),
        args: Vec::new(),
    })
}

fn bool_ty() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Prelude".into(),
        name: "Bool".into(),
        args: Vec::new(),
    })
}

fn unit_ty() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Prelude".into(),
        name: "Unit".into(),
        args: Vec::new(),
    })
}

fn opt_ty(inner: TypeRef) -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Prelude".into(),
        name: "Option".into(),
        args: vec![inner],
    })
}

fn lang_items() -> Vec<LangItem> {
    [
        ("int", "Int", Namespace::Type),
        ("bool", "Bool", Namespace::Type),
        ("unit", "Unit", Namespace::Type),
        ("string", "String", Namespace::Type),
        ("option", "Option", Namespace::Type),
        ("some", "Some", Namespace::Value),
        ("none", "None", Namespace::Value),
    ]
    .into_iter()
    .map(|(lang, name, namespace)| LangItem {
        lang: lang.into(),
        module: "Prelude".into(),
        namespace,
        name: name.into(),
        package: None,
    })
    .collect()
}

fn some_con(inner: TypeRef) -> Constructor {
    Constructor {
        module: "Prelude".into(),
        ty: "Option".into(),
        name: "Some".into(),
        arity: 1,
        rep: Rep::Tagged,
        dicts: 0,
        fields: vec![inner.clone()],
        type_args: vec![inner],
    }
}

fn none_con(inner: TypeRef) -> Constructor {
    Constructor {
        module: "Prelude".into(),
        ty: "Option".into(),
        name: "None".into(),
        arity: 0,
        rep: Rep::Tagged,
        dicts: 0,
        fields: Vec::new(),
        type_args: vec![inner],
    }
}

fn app_con1(con: Constructor, arg: Expr, ty: TypeRef) -> Expr {
    expr_ty(
        ExprKind::App {
            func: Box::new(expr(ExprKind::Con(con))),
            arg: Box::new(arg),
            stage: Stage::Pure,
            arg_first: false,
        },
        ty,
    )
}

fn has_con(e: &Expr, name: &str) -> bool {
    if let ExprKind::Con(c) = &e.kind
        && c.name == name
    {
        return true;
    }
    let mut found = false;
    e.each_child(&mut |c| found |= has_con(c, name));
    found
}

fn has_var(e: &Expr, name: &str) -> bool {
    if let ExprKind::Var(v) = &e.kind
        && v == name
    {
        return true;
    }
    let mut found = false;
    e.each_child(&mut |c| found |= has_var(c, name));
    found
}

#[test]
fn choice_read_by_two_matches_with_intervening_statements_splits() {
    let items = lang_items();
    let lang = Known::of(&items);
    let opt_int = opt_ty(int_ty());
    let cond = expr_ty(ExprKind::Local("flag".into()), bool_ty());
    let choice = expr_ty(
        ExprKind::If(
            Box::new(cond),
            Box::new(app_con1(
                some_con(int_ty()),
                expr_ty(ExprKind::Lit(Lit::Int(10)), int_ty()),
                opt_int.clone(),
            )),
            Box::new(expr_ty(ExprKind::Con(none_con(int_ty())), opt_int.clone())),
        ),
        opt_int.clone(),
    );
    let side_effect = Stmt::Expr(expr_ty(
        ExprKind::App {
            func: Box::new(expr(ExprKind::Global {
                module: "App".into(),
                name: "touch".into(),
                type_args: Vec::new(),
            })),
            arg: Box::new(expr_ty(ExprKind::Lit(Lit::Unit), unit_ty())),
            stage: Stage::Pure,
            arg_first: false,
        },
        unit_ty(),
    ));
    let first_match = expr_ty(
        ExprKind::Match(
            Box::new(expr_ty(ExprKind::Local("x".into()), opt_int.clone())),
            vec![
                Arm {
                    pat: Pat::Con(some_con(int_ty()), vec![Pat::Bind("a".into())]),
                    binder_types: vec![("a".into(), int_ty())],
                    guard: None,
                    body: expr_ty(ExprKind::Local("a".into()), int_ty()),
                },
                Arm {
                    pat: Pat::Con(none_con(int_ty()), Vec::new()),
                    binder_types: Vec::new(),
                    guard: None,
                    body: expr_ty(ExprKind::Lit(Lit::Int(0)), int_ty()),
                },
            ],
        ),
        int_ty(),
    );
    let second_match = expr_ty(
        ExprKind::Match(
            Box::new(expr_ty(ExprKind::Local("x".into()), opt_int.clone())),
            vec![
                Arm {
                    pat: Pat::Con(some_con(int_ty()), vec![Pat::Wild]),
                    binder_types: Vec::new(),
                    guard: None,
                    body: expr_ty(ExprKind::Lit(Lit::Int(1)), int_ty()),
                },
                Arm {
                    pat: Pat::Con(none_con(int_ty()), Vec::new()),
                    binder_types: Vec::new(),
                    guard: None,
                    body: expr_ty(ExprKind::Lit(Lit::Int(2)), int_ty()),
                },
            ],
        ),
        int_ty(),
    );
    let mut body = expr_ty(
        ExprKind::Block(
            vec![
                Stmt::let_typed(Pat::Bind("x".into()), vec![("x".into(), opt_int)], choice),
                side_effect.clone(),
                Stmt::let_typed(
                    Pat::Bind("first".into()),
                    vec![("first".into(), int_ty())],
                    first_match,
                ),
                side_effect,
            ],
            Box::new(second_match),
        ),
        int_ty(),
    );

    assert!(split_expr(&mut body, &lang, true));
    assert!(
        !has_con(&body, "Some"),
        "no Some allocation should remain: {body:?}"
    );
    assert!(!has_con(&body, "None"), "no None should remain: {body:?}");
    assert!(has_var(&body, "x$t"), "expected tag variable x$t");
    assert!(has_var(&body, "x$c0f0"), "expected field variable x$c0f0");
    assert_eq!(body.uses("x"), 0, "original local x must be gone");
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "covers all escape-analysis cases in one test"
)]
fn escaping_locals_keep_their_object() {
    let items = lang_items();
    let lang = Known::of(&items);
    let opt_int = opt_ty(int_ty());
    let make_choice = || {
        expr_ty(
            ExprKind::If(
                Box::new(expr_ty(ExprKind::Local("flag".into()), bool_ty())),
                Box::new(app_con1(
                    some_con(int_ty()),
                    expr_ty(ExprKind::Lit(Lit::Int(5)), int_ty()),
                    opt_int.clone(),
                )),
                Box::new(expr_ty(ExprKind::Con(none_con(int_ty())), opt_int.clone())),
            ),
            opt_int.clone(),
        )
    };
    let match_x = || {
        expr_ty(
            ExprKind::Match(
                Box::new(expr_ty(ExprKind::Local("x".into()), opt_int.clone())),
                vec![
                    Arm {
                        pat: Pat::Con(some_con(int_ty()), vec![Pat::Bind("n".into())]),
                        binder_types: vec![("n".into(), int_ty())],
                        guard: None,
                        body: expr_ty(ExprKind::Local("n".into()), int_ty()),
                    },
                    Arm {
                        pat: Pat::Con(none_con(int_ty()), Vec::new()),
                        binder_types: Vec::new(),
                        guard: None,
                        body: expr_ty(ExprKind::Lit(Lit::Int(0)), int_ty()),
                    },
                ],
            ),
            int_ty(),
        )
    };

    // 1. Escapes through a call
    let mut via_call = expr_ty(
        ExprKind::Block(
            vec![
                Stmt::let_typed(
                    Pat::Bind("x".into()),
                    vec![("x".into(), opt_int.clone())],
                    make_choice(),
                ),
                Stmt::Expr(expr(ExprKind::App {
                    func: Box::new(expr(ExprKind::Local("consume".into()))),
                    arg: Box::new(expr_ty(ExprKind::Local("x".into()), opt_int.clone())),
                    stage: Stage::Pure,
                    arg_first: false,
                })),
            ],
            Box::new(match_x()),
        ),
        int_ty(),
    );
    assert!(!split_expr(&mut via_call, &lang, true));
    assert!(has_con(&via_call, "Some"));

    // 2. Escapes through return (block result)
    let mut via_return = expr_ty(
        ExprKind::Block(
            vec![
                Stmt::let_typed(
                    Pat::Bind("x".into()),
                    vec![("x".into(), opt_int.clone())],
                    make_choice(),
                ),
                Stmt::Expr(match_x()),
            ],
            Box::new(expr_ty(ExprKind::Local("x".into()), opt_int.clone())),
        ),
        opt_int.clone(),
    );
    assert!(!split_expr(&mut via_return, &lang, true));
    assert!(has_con(&via_return, "Some"));

    // 3. Escapes through a closure (even if the closure only matches it)
    let mut via_closure = expr_ty(
        ExprKind::Block(
            vec![
                Stmt::let_typed(
                    Pat::Bind("x".into()),
                    vec![("x".into(), opt_int.clone())],
                    make_choice(),
                ),
                Stmt::let_bind(
                    Pat::Bind("f".into()),
                    expr(ExprKind::Lambda {
                        params: vec![Param {
                            pat: Pat::Wild,
                            stage: Stage::Pure,
                            ty: Some(unit_ty()),
                            binder_types: Vec::new(),
                        }],
                        body: Box::new(match_x()),
                    }),
                ),
            ],
            Box::new(match_x()),
        ),
        int_ty(),
    );
    assert!(!split_expr(&mut via_closure, &lang, true));
    assert!(has_con(&via_closure, "Some"));

    // 4. Escapes through `==`
    let mut via_eq = expr_ty(
        ExprKind::Block(
            vec![
                Stmt::let_typed(
                    Pat::Bind("x".into()),
                    vec![("x".into(), opt_int.clone())],
                    make_choice(),
                ),
                Stmt::Expr(expr_ty(
                    ExprKind::Binary(
                        BinOp::Eq,
                        Box::new(expr_ty(ExprKind::Local("x".into()), opt_int.clone())),
                        Box::new(expr_ty(ExprKind::Con(none_con(int_ty())), opt_int.clone())),
                    ),
                    bool_ty(),
                )),
            ],
            Box::new(match_x()),
        ),
        int_ty(),
    );
    assert!(!split_expr(&mut via_eq, &lang, true));
    assert!(has_con(&via_eq, "Some"));
}

#[test]
fn some_none_and_option_of_option_stay_distinct() {
    let items = lang_items();
    let lang = Known::of(&items);
    let opt_int = opt_ty(int_ty());
    let opt_opt = opt_ty(opt_int.clone());

    // `let x = if c1 then Some None else if c2 then Some (Some 42) else None`
    let some_none = app_con1(
        some_con(opt_int.clone()),
        expr_ty(ExprKind::Con(none_con(int_ty())), opt_int.clone()),
        opt_opt.clone(),
    );
    let some_some = app_con1(
        some_con(opt_int.clone()),
        app_con1(
            some_con(int_ty()),
            expr_ty(ExprKind::Lit(Lit::Int(42)), int_ty()),
            opt_int.clone(),
        ),
        opt_opt.clone(),
    );
    let outer_none = expr_ty(ExprKind::Con(none_con(opt_int.clone())), opt_opt.clone());
    let choice = expr_ty(
        ExprKind::If(
            Box::new(expr_ty(ExprKind::Local("c1".into()), bool_ty())),
            Box::new(some_none),
            Box::new(expr_ty(
                ExprKind::If(
                    Box::new(expr_ty(ExprKind::Local("c2".into()), bool_ty())),
                    Box::new(some_some),
                    Box::new(outer_none),
                ),
                opt_opt.clone(),
            )),
        ),
        opt_opt.clone(),
    );
    let match_nested = expr_ty(
        ExprKind::Match(
            Box::new(expr_ty(ExprKind::Local("x".into()), opt_opt.clone())),
            vec![
                Arm {
                    pat: Pat::Con(
                        some_con(opt_int.clone()),
                        vec![Pat::Con(none_con(int_ty()), Vec::new())],
                    ),
                    binder_types: Vec::new(),
                    guard: None,
                    body: expr_ty(ExprKind::Lit(Lit::Int(1)), int_ty()),
                },
                Arm {
                    pat: Pat::Con(
                        some_con(opt_int.clone()),
                        vec![Pat::Con(some_con(int_ty()), vec![Pat::Bind("n".into())])],
                    ),
                    binder_types: vec![("n".into(), int_ty())],
                    guard: None,
                    body: expr_ty(ExprKind::Local("n".into()), int_ty()),
                },
                Arm {
                    pat: Pat::Con(none_con(opt_int.clone()), Vec::new()),
                    binder_types: Vec::new(),
                    guard: None,
                    body: expr_ty(ExprKind::Lit(Lit::Int(0)), int_ty()),
                },
            ],
        ),
        int_ty(),
    );
    let mut body = expr_ty(
        ExprKind::Block(
            vec![Stmt::let_typed(
                Pat::Bind("x".into()),
                vec![("x".into(), opt_opt)],
                choice,
            )],
            Box::new(match_nested),
        ),
        int_ty(),
    );
    assert!(split_expr(&mut body, &lang, true));
    assert!(has_var(&body, "x$t") && has_var(&body, "x$c0f0"));
    let ExprKind::Block(_, tail) = &body.kind else {
        panic!("expected block");
    };
    let ExprKind::Match(tag_scrut, outer_arms) = &tail.kind else {
        panic!("expected outer tag match, got {tail:?}");
    };
    assert!(matches!(&tag_scrut.kind, ExprKind::Var(v) if v == "x$t"));
    assert_eq!(outer_arms.len(), 2);
    assert!(matches!(outer_arms[0].pat, Pat::Lit(Lit::Int(0))));
    assert!(matches!(outer_arms[1].pat, Pat::Wild));
    assert_eq!(outer_arms[1].body.kind, ExprKind::Lit(Lit::Int(0)));
    let ExprKind::Match(inner_scrut, inner_arms) = &outer_arms[0].body.kind else {
        panic!("expected inner match on x$c0f0");
    };
    assert!(matches!(&inner_scrut.kind, ExprKind::Var(v) if v == "x$c0f0"));
    assert_eq!(inner_arms.len(), 2);
    assert!(matches!(&inner_arms[0].pat, Pat::Con(c, ps) if c.name == "None" && ps.is_empty()));
    assert_eq!(inner_arms[0].body.kind, ExprKind::Lit(Lit::Int(1)));
    assert!(matches!(&inner_arms[1].pat, Pat::Con(c, ps) if c.name == "Some" && ps.len() == 1));
}

#[test]
fn gadt_constructor_with_dicts_is_not_split() {
    let items = lang_items();
    let lang = Known::of(&items);
    let mut gadt = some_con(int_ty());
    gadt.dicts = 1;
    let opt_int = opt_ty(int_ty());
    let mut body = expr_ty(
        ExprKind::Block(
            vec![Stmt::let_typed(
                Pat::Bind("x".into()),
                vec![("x".into(), opt_int.clone())],
                app_con1(
                    gadt.clone(),
                    expr_ty(ExprKind::Lit(Lit::Int(9)), int_ty()),
                    opt_int.clone(),
                ),
            )],
            Box::new(expr_ty(
                ExprKind::Match(
                    Box::new(expr_ty(ExprKind::Local("x".into()), opt_int)),
                    vec![Arm {
                        pat: Pat::Con(gadt, vec![Pat::Bind("n".into())]),
                        binder_types: vec![("n".into(), int_ty())],
                        guard: None,
                        body: expr_ty(ExprKind::Local("n".into()), int_ty()),
                    }],
                ),
                int_ty(),
            )),
        ),
        int_ty(),
    );
    assert!(!split_expr(&mut body, &lang, true));
}
