use super::*;
use flick_ir::{FileId, Span};

fn walk_assigns(
    e: &Expr,
    found_inner: &mut bool,
    found_inner_step: &mut bool,
    found_outer: &mut bool,
    found_outer_step: &mut bool,
) {
    if let ExprKind::Block(stmts, _) = &e.kind {
        for stmt in stmts {
            if let Stmt::Assign(name, _) = stmt {
                if name == "inner" {
                    *found_inner = true;
                }
                if name == "inner$step" {
                    *found_inner_step = true;
                }
                if name == "outer" {
                    *found_outer = true;
                }
                if name == "outer$step" {
                    *found_outer_step = true;
                }
            }
        }
    }
    e.each_child(&mut |c| {
        walk_assigns(
            c,
            found_inner,
            found_inner_step,
            found_outer,
            found_outer_step,
        );
    });
}

fn find_exit_block(e: &Expr, out: &mut Vec<String>) {
    if let ExprKind::Block(stmts, _) = &e.kind {
        let has_inner_step = stmts
            .iter()
            .any(|s| matches!(s, Stmt::Assign(n, _) if n == "inner$step"));
        if has_inner_step {
            for s in stmts {
                if let Stmt::Assign(n, _) = s {
                    out.push(n.clone());
                }
            }
            return;
        }
    }
    e.each_child(&mut |c| find_exit_block(c, out));
}

#[test]
fn iterable_without_an_exit_runs_its_clauses_and_returns_unit() {
    let span = Span::new(FileId::new(0), 0, 0);
    let known = Known::of(&[]);
    let clauses = Expr::new(
        ExprKind::Each {
            stop: None,
            pat: Pat::Bind("item".into()),
            binder_types: Vec::new(),
            source: Box::new(read("source", span)),
            body: Box::new(unit(span)),
        },
        span,
    );

    assert_eq!(
        lower(&known, "loop", None, &clauses, true, span).kind,
        ExprKind::Block(vec![Stmt::Expr(clauses)], Box::new(unit(span)))
    );
}

#[test]
fn multi_level_exit_clears_intervening_and_target_flags() {
    let span = Span::new(FileId::new(0), 0, 0);
    let known = Known::of(&[]);
    let inner_exit = Expr::new(
        ExprKind::LoopExit {
            id: "outer".into(),
            value: Some(Box::new(boolean(true, span))),
        },
        span,
    );
    let inner_loop = Expr::new(
        ExprKind::ControlLoop {
            id: "inner".into(),
            condition: None,
            body: Box::new(inner_exit),
            iterable: false,
        },
        span,
    );
    let lowered = lower(&known, "outer", None, &inner_loop, false, span);

    let mut found_inner = false;
    let mut found_inner_step = false;
    let mut found_outer = false;
    let mut found_outer_step = false;

    walk_assigns(
        &lowered,
        &mut found_inner,
        &mut found_inner_step,
        &mut found_outer,
        &mut found_outer_step,
    );

    assert!(found_inner, "inner loop flag must be cleared");
    assert!(found_inner_step, "inner loop step flag must be cleared");
    assert!(found_outer, "outer loop flag must be cleared");
    assert!(found_outer_step, "outer loop step flag must be cleared");
}

#[test]
fn multi_level_continue_clears_intervening_loop_but_retains_target_flag() {
    let span = Span::new(FileId::new(0), 0, 0);
    let known = Known::of(&[]);
    let inner_continue = Expr::new(
        ExprKind::LoopExit {
            id: "outer".into(),
            value: None,
        },
        span,
    );
    let inner_loop = Expr::new(
        ExprKind::ControlLoop {
            id: "inner".into(),
            condition: None,
            body: Box::new(inner_continue),
            iterable: false,
        },
        span,
    );
    let lowered = lower(&known, "outer", None, &inner_loop, false, span);

    let mut exit_block_assigns = Vec::new();
    find_exit_block(&lowered, &mut exit_block_assigns);

    assert!(
        exit_block_assigns.contains(&"inner".to_string()),
        "exit block must clear inner loop: {exit_block_assigns:?}"
    );
    assert!(
        exit_block_assigns.contains(&"inner$step".to_string()),
        "exit block must clear inner$step: {exit_block_assigns:?}"
    );
    assert!(
        !exit_block_assigns.contains(&"outer".to_string()),
        "exit block for continue must NOT clear outer: {exit_block_assigns:?}"
    );
    assert!(
        exit_block_assigns.contains(&"outer$step".to_string()),
        "exit block must clear outer$step: {exit_block_assigns:?}"
    );
}

fn find_control_loop_body<'a>(e: &'a Expr, target_id: &str) -> Option<&'a Expr> {
    if let ExprKind::ControlLoop { id, body, .. } = &e.kind
        && id == target_id
    {
        return Some(body);
    }
    let mut found = None;
    e.each_child(&mut |c| {
        if found.is_none() {
            found = find_control_loop_body(c, target_id);
        }
    });
    found
}

#[test]
fn direct_loop_accepts_structured_exits_and_rejects_expr_and_condition_exits() {
    let span = Span::new(FileId::new(0), 0, 0);
    let unit_break = Expr::new(
        ExprKind::LoopExit {
            id: "$loop".into(),
            value: Some(Box::new(unit(span))),
        },
        span,
    );
    let cont = Expr::new(
        ExprKind::LoopExit {
            id: "$loop".into(),
            value: None,
        },
        span,
    );
    let val_break = Expr::new(
        ExprKind::LoopExit {
            id: "$loop".into(),
            value: Some(Box::new(Expr::new(ExprKind::Lit(Lit::Int(42)), span))),
        },
        span,
    );

    let body = Expr::new(
        ExprKind::Block(
            vec![Stmt::Expr(Expr::new(
                ExprKind::If(
                    Box::new(boolean(true, span)),
                    Box::new(unit_break.clone()),
                    Box::new(cont),
                ),
                span,
            ))],
            Box::new(unit(span)),
        ),
        span,
    );
    assert_eq!(
        direct_loop("$loop", None, &body, false),
        Some(DirectLoop {
            has_value_break: false
        })
    );
    assert_eq!(
        direct_loop("$loop", Some(&boolean(true, span)), &body, false),
        Some(DirectLoop {
            has_value_break: false
        })
    );
    assert_eq!(direct_loop("$loop", None, &body, true), None);
    assert_eq!(
        direct_loop("$loop", None, &val_break, false),
        Some(DirectLoop {
            has_value_break: true
        })
    );
    assert_eq!(
        direct_loop("$loop", Some(&boolean(true, span)), &val_break, false),
        None
    );

    let expr_pos = Expr::new(
        ExprKind::Block(
            vec![Stmt::let_bind(Pat::Bind("x".into()), val_break)],
            Box::new(unit(span)),
        ),
        span,
    );
    assert_eq!(direct_loop("$loop", None, &expr_pos, false), None);
    assert_eq!(
        direct_loop("$loop", Some(&unit_break), &unit(span), false),
        None
    );
}

#[test]
fn direct_loop_handles_nested_single_level_and_rejects_multi_level_exits() {
    let span = Span::new(FileId::new(0), 0, 0);
    let inner_only = Expr::new(
        ExprKind::ControlLoop {
            id: "$inner".into(),
            condition: None,
            body: Box::new(Expr::new(
                ExprKind::LoopExit {
                    id: "$inner".into(),
                    value: Some(Box::new(unit(span))),
                },
                span,
            )),
            iterable: false,
        },
        span,
    );
    assert_eq!(
        direct_loop("$loop", None, &inner_only, false),
        Some(DirectLoop {
            has_value_break: false
        })
    );

    let outer_break = Expr::new(
        ExprKind::LoopExit {
            id: "$loop".into(),
            value: Some(Box::new(unit(span))),
        },
        span,
    );
    let multi = Expr::new(
        ExprKind::ControlLoop {
            id: "$inner".into(),
            condition: None,
            body: Box::new(outer_break),
            iterable: false,
        },
        span,
    );
    assert_eq!(direct_loop("$loop", None, &multi, false), None);
    let known = Known::of(&[]);
    let lowered_outer = lower(&known, "$loop", None, &multi, false, span);
    let inner_after = find_control_loop_body(&lowered_outer, "$inner").expect("inner retained");
    assert_eq!(direct_loop("$inner", None, inner_after, false), None);
}

#[test]
fn break_value_can_exit_an_outer_loop_before_the_inner_break() {
    fn has_outer_exit(e: &Expr) -> bool {
        let mut found = matches!(&e.kind, ExprKind::LoopExit { id, .. } if id == "outer");
        e.each_child(&mut |child| found |= has_outer_exit(child));
        found
    }
    let span = Span::new(FileId::new(0), 0, 0);
    let exit = |id: &str, value| {
        Expr::new(
            ExprKind::LoopExit {
                id: id.into(),
                value: Some(Box::new(value)),
            },
            span,
        )
    };
    let inner = Expr::new(
        ExprKind::ControlLoop {
            id: "inner".into(),
            condition: None,
            body: Box::new(exit("inner", exit("outer", boolean(true, span)))),
            iterable: false,
        },
        span,
    );
    let lowered = lower(&Known::of(&[]), "outer", None, &inner, false, span);
    assert!(!has_outer_exit(&lowered));
    let mut names = Vec::new();
    find_exit_block(&lowered, &mut names);
    assert!(names.iter().any(|name| name == "outer$result"));
}
