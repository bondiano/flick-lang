use std::collections::HashMap;
use std::rc::Rc;

use flick_core::ir::{self, ExprKind, Lit, Param, Pat, Stage, Stmt};
use flick_core::source::{FileId, Span};

use super::super::Tr;
use crate::syntax::Path;

fn span() -> Span {
    Span::new(FileId::new(0), 0, 0)
}

fn expr(kind: ExprKind) -> ir::Expr {
    ir::Expr::new(kind, span())
}

fn global(name: &str) -> ir::Expr {
    expr(ExprKind::Global {
        module: "Test".to_owned(),
        name: name.to_owned(),
        type_args: Vec::new(),
    })
}

fn param(name: &str) -> Param {
    Param {
        pat: Pat::Bind(name.to_owned()),
        stage: Stage::Pure,
        ty: None,
        binder_types: Vec::new(),
    }
}

fn app(func: ir::Expr, arg: ir::Expr) -> ir::Expr {
    expr(ExprKind::App {
        func: Box::new(func),
        arg: Box::new(arg),
        stage: Stage::Pure,
        arg_first: false,
    })
}

#[test]
fn cyclic_and_full_call_globals_are_not_unfolded_as_partial_callees() {
    let mut functions = HashMap::new();
    functions.insert(Path::new("Test", "cycle_a"), global("cycle_b"));
    functions.insert(Path::new("Test", "cycle_b"), global("cycle_a"));
    functions.insert(
        Path::new("Test", "make_id"),
        expr(ExprKind::Lambda {
            params: vec![param("seed")],
            body: Box::new(expr(ExprKind::Lambda {
                params: vec![param("x")],
                body: Box::new(expr(ExprKind::Local("x".to_owned()))),
            })),
        }),
    );
    functions.insert(
        Path::new("Test", "full_call"),
        app(global("make_id"), expr(ExprKind::Lit(Lit::Int(1)))),
    );
    functions.insert(
        Path::new("Test", "two_arg"),
        expr(ExprKind::Lambda {
            params: vec![param("a"), param("b")],
            body: Box::new(expr(ExprKind::Local("b".to_owned()))),
        }),
    );
    functions.insert(
        Path::new("Test", "strict_partial"),
        app(global("two_arg"), expr(ExprKind::Lit(Lit::Int(1)))),
    );

    let mut tr = Tr::new("Test");
    tr.functions = Rc::new(functions);
    tr.resumptions
        .push(("resume".to_owned(), "loop0".to_owned()));

    let resume = expr(ExprKind::Local("resume".to_owned()));
    let cyclic_call = app(global("cycle_a"), resume.clone());
    assert_eq!(tr.normalize_resumptions(&cyclic_call, "loop0"), cyclic_call);

    let full_call = app(global("full_call"), resume.clone());
    assert_eq!(tr.normalize_resumptions(&full_call, "loop0"), full_call);

    let partial_call = app(global("strict_partial"), resume.clone());
    assert_eq!(tr.normalize_resumptions(&partial_call, "loop0"), resume);
}

#[test]
fn repeated_inlining_renames_binders_inside_prefix_arguments() {
    let mut functions = HashMap::new();
    functions.insert(
        Path::new("Test", "pair_with"),
        expr(ExprKind::Lambda {
            params: vec![param("helper"), param("cont")],
            body: Box::new(expr(ExprKind::Block(
                vec![Stmt::Expr(expr(ExprKind::Ignore(Box::new(expr(
                    ExprKind::Local("helper".to_owned()),
                )))))],
                Box::new(expr(ExprKind::Local("cont".to_owned()))),
            ))),
        }),
    );
    functions.insert(
        Path::new("Test", "with_fn"),
        app(
            global("pair_with"),
            expr(ExprKind::Lambda {
                params: vec![param("inner")],
                body: Box::new(expr(ExprKind::Local("inner".to_owned()))),
            }),
        ),
    );

    let mut tr = Tr::new("Test");
    tr.functions = Rc::new(functions);
    tr.resumptions
        .push(("resume".to_owned(), "loop0".to_owned()));

    let resume = expr(ExprKind::Local("resume".to_owned()));
    let body = expr(ExprKind::Block(
        vec![Stmt::Let {
            pat: Pat::Bind("first".to_owned()),
            binder_types: Vec::new(),
            value: app(global("with_fn"), resume.clone()),
        }],
        Box::new(app(
            app(global("with_fn"), expr(ExprKind::Local("first".to_owned()))),
            expr(ExprKind::Lit(Lit::Int(7))),
        )),
    ));
    let normalized = tr.normalize_resumptions(&body, "loop0");
    let mut seen = Vec::new();
    collect_lambda_params(&normalized, &mut seen);
    assert_eq!(seen.len(), 2, "{normalized:?}");
    assert_ne!(seen[0], seen[1], "prefix lambda binders must stay distinct");
}

fn collect_lambda_params(e: &ir::Expr, out: &mut Vec<String>) {
    if let ExprKind::Lambda { params, .. } = &e.kind {
        for p in params {
            if let Pat::Bind(name) = &p.pat {
                out.push(name.clone());
            }
        }
    }
    e.each_child(&mut |c| collect_lambda_params(c, out));
}
