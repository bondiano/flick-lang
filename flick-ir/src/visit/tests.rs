use crate::{Dict, Expr, ExprKind, FileId, Lit, Span, Stage};

fn at() -> Span {
    Span::new(FileId::new(0), 0, 0)
}

fn app(func: Expr, arg: i32, stage: Stage) -> Expr {
    let arg = Box::new(Expr::new(ExprKind::Lit(Lit::Int(arg)), at()));
    let kind = ExprKind::App {
        func: Box::new(func),
        arg,
        stage,
        arg_first: false,
    };
    Expr::new(kind, at())
}

/// `f 1 2 3` with its second stage running: the arguments in order, and
/// the pure ones only up to that stage.
#[test]
fn a_spine_is_the_head_and_the_arguments_in_order() {
    let f = Expr::new(ExprKind::Local("f".to_owned()), at());
    let e = app(
        app(app(f, 1, Stage::Pure), 2, Stage::Runtime),
        3,
        Stage::Pure,
    );
    let (head, args) = e.spine();
    assert!(matches!(&head.kind, ExprKind::Local(f) if f == "f"));
    let found: Vec<_> = (args.iter()).map(|(a, s)| (a.kind.clone(), *s)).collect();
    let lit = |n| ExprKind::Lit(Lit::Int(n));
    let expected = [
        (lit(1), Stage::Pure),
        (lit(2), Stage::Runtime),
        (lit(3), Stage::Pure),
    ];
    assert_eq!(found, expected);
    let (head, args) = e.pure_spine();
    assert!(matches!(
        head.kind,
        ExprKind::App {
            stage: Stage::Runtime,
            ..
        }
    ));
    assert_eq!(args.len(), 1);
}

#[test]
fn dictionary_metadata_reads_are_counted_through_every_nested_dictionary_shape() {
    let dict = Dict::Instance {
        module: "Test".into(),
        name: "instance".into(),
        args: vec![
            Dict::Structural {
                class: "Base".into(),
                fields: vec![
                    Dict::Field("shared".into()),
                    Dict::Super {
                        class: "Parent".into(),
                        dict: Box::new(Dict::Opened {
                            binder: "shared".into(),
                            field: "dictionary".into(),
                        }),
                    },
                    Dict::Given("shared".into()),
                    Dict::Value {
                        module: "shared".into(),
                        name: "dictionary".into(),
                    },
                    Dict::Primitive {
                        constraint: "shared".into(),
                        labels: vec!["shared".into()],
                    },
                    Dict::Site {
                        place: "shared".into(),
                        definition: "shared".into(),
                    },
                    Dict::Error,
                ],
            },
            Dict::Opened {
                binder: "other".into(),
                field: "shared".into(),
            },
        ],
    };
    let applied = Expr::new(
        ExprKind::Dicts(
            Box::new(Expr::new(ExprKind::Local("shared".into()), at())),
            vec![dict.clone(), Dict::Field("shared".into())],
        ),
        at(),
    );
    assert_eq!(applied.uses("shared"), 4);
    assert_eq!(applied.uses("other"), 1);
    let method = Expr::new(
        ExprKind::Method {
            dict,
            name: "shared".into(),
            type_args: Vec::new(),
        },
        at(),
    );
    assert_eq!(method.uses("shared"), 2);
    assert_eq!(method.uses("other"), 1);
}

#[test]
fn owner_evidence_children_and_dictionary_metadata_are_each_counted_once() {
    let expression = Expr::new(
        ExprKind::WithOwnerEvidence(
            Box::new(Expr::new(ExprKind::Local("shared".into()), at())),
            Box::new(Expr::new(
                ExprKind::Method {
                    dict: Dict::Field("shared".into()),
                    name: "read".into(),
                    type_args: Vec::new(),
                },
                at(),
            )),
        ),
        at(),
    );
    assert_eq!(expression.uses("shared"), 2);
    assert_eq!(expression.uses("absent"), 0);
}

#[test]
fn record_overlay_visitors_preserve_operand_order() {
    let span = Span::new(FileId::new(0), 0, 1);
    let operand = |value| Box::new(Expr::new(ExprKind::Lit(Lit::Int(value)), span));
    let mut overlay = Expr::new(ExprKind::RecordOverlay(operand(1), operand(2)), span);
    let mut seen = Vec::new();
    overlay.each_child(&mut |child| {
        if let ExprKind::Lit(Lit::Int(value)) = child.kind {
            seen.push(value);
        }
    });
    assert_eq!(seen, [1, 2]);
    let mut next = 3;
    overlay.each_child_mut(&mut |child| {
        child.kind = ExprKind::Lit(Lit::Int(next));
        next += 1;
    });
    seen.clear();
    overlay.each_child(&mut |child| {
        if let ExprKind::Lit(Lit::Int(value)) = child.kind {
            seen.push(value);
        }
    });
    assert_eq!(seen, [3, 4]);
}

#[test]
fn quantified_dict_lambda_and_apply_traverse_locals_and_globals() {
    let dict = Dict::Lambda {
        params: vec!["$q0".into()],
        body: Box::new(Dict::Apply {
            func: Box::new(Dict::Super {
                dict: Box::new(Dict::Opened {
                    binder: "shared".into(),
                    field: "mt".into(),
                }),
                class: "Monad".into(),
            }),
            args: vec![
                Dict::Instance {
                    module: "Mtl".into(),
                    name: "Monad Identity".into(),
                    args: vec![Dict::Field("shared".into())],
                },
                Dict::Given("$q0".into()),
            ],
        }),
    };
    let mut globals = Vec::new();
    dict.each_global(&mut |is_inst, m, n| {
        globals.push((is_inst, m.to_owned(), n.to_owned()));
    });
    assert_eq!(
        globals,
        vec![(true, "Mtl".to_owned(), "Monad Identity".to_owned())]
    );
    let expr = Expr::new(
        ExprKind::Method {
            dict,
            name: "flat_map".into(),
            type_args: Vec::new(),
        },
        at(),
    );
    assert_eq!(expr.uses("shared"), 2);
}

#[test]
fn iterative_walks_preserve_order_including_arg_first_applications() {
    let mk = |n| Expr::new(ExprKind::Lit(Lit::Int(n)), at());
    let arg_first_app = Expr::new(
        ExprKind::App {
            func: Box::new(mk(2)),
            arg: Box::new(mk(1)),
            stage: Stage::Pure,
            arg_first: true,
        },
        at(),
    );
    let mut tree = Expr::new(
        ExprKind::Binary(
            crate::BinOp::Arith(crate::Arith::Add, crate::Num::Int),
            Box::new(arg_first_app),
            Box::new(mk(3)),
        ),
        at(),
    );
    let mut pre = Vec::new();
    tree.walk_preorder(&mut |e| {
        if let ExprKind::Lit(Lit::Int(n)) = e.kind {
            pre.push(n);
        }
    });
    assert_eq!(pre, [1, 2, 3]);

    let mut post = Vec::new();
    tree.walk_postorder_mut(&mut |e| match &mut e.kind {
        ExprKind::Lit(Lit::Int(n)) => {
            post.push(*n);
            *n *= 10;
        }
        ExprKind::App { .. } => post.push(-1),
        ExprKind::Binary(..) => post.push(-2),
        _ => {}
    });
    assert_eq!(post, [1, 2, -1, 3, -2]);

    let mut after = Vec::new();
    tree.walk_preorder(&mut |e| {
        if let ExprKind::Lit(Lit::Int(n)) = e.kind {
            after.push(n);
        }
    });
    assert_eq!(after, [10, 20, 30]);
}
