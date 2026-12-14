//! Closed pure templates for callback-taking `flick:rt` list operations.

use flick_ir::BinOp;

use super::expr_builder::{ExprBuilder, arm};
use super::{Expr, Pat, Span, Stmt};

pub(super) fn template(from: &str, bind: &str, stages: usize, span: Span) -> Option<Expr> {
    if from != "flick:rt" {
        return None;
    }
    let b = ExprBuilder::new(span, "$lcb");
    match (bind, stages) {
        ("listMapIndexed", 2) => Some(list_map_indexed(&b)),
        ("listFilter", 2) => Some(b.lam(
            &["p", "xs"],
            b.gen_strict(b.each(
                "x",
                b.loc("xs"),
                b.if_(
                    b.app(b.loc("p"), b.loc("x")),
                    b.yield_(b.loc("x")),
                    b.unit(),
                ),
            )),
        )),
        ("listFilterMap", 2) => Some(b.lam(
            &["f", "xs"],
            b.gen_strict(b.each(
                "x",
                b.loc("xs"),
                b.match_(
                    b.app(b.loc("f"), b.loc("x")),
                    vec![
                        arm(b.some_pat("y"), b.yield_(b.loc("y"))),
                        arm(Pat::Wild, b.unit()),
                    ],
                ),
            )),
        )),
        ("listFind", 2) => Some(list_find(&b, false)),
        ("listFindIndex", 2) => Some(list_find(&b, true)),
        ("listAll", 2) => Some(list_all(&b)),
        ("listPartition", 2) => Some(list_partition(&b)),
        ("listInitialize", 2) => Some(list_initialize(&b)),
        _ => None,
    }
}

fn list_map_indexed(b: &ExprBuilder) -> Expr {
    b.lam(
        &["f", "xs"],
        b.gen_strict(b.block(
            vec![b.var_decl("i", b.int(0))],
            b.each(
                "x",
                b.loc("xs"),
                b.block(
                    vec![
                        b.let_("idx", b.var("i")),
                        b.assign("i", b.add_i(b.var("i"), b.int(1))),
                    ],
                    b.yield_(b.app2(b.loc("f"), b.loc("idx"), b.loc("x"))),
                ),
            ),
        )),
    )
}

fn list_find(b: &ExprBuilder, index_only: bool) -> Expr {
    let found_val = if index_only { b.var("i") } else { b.loc("x") };
    let miss_step = if index_only {
        b.block(vec![b.assign("i", b.add_i(b.var("i"), b.int(1)))], b.unit())
    } else {
        b.unit()
    };
    let mut stmts = Vec::new();
    if index_only {
        stmts.push(b.var_decl("i", b.int(0)));
    }
    stmts.push(b.var_decl("found", b.none()));
    stmts.push(Stmt::Expr(b.for_ctrl(
        "$lfind",
        "x",
        b.loc("xs"),
        b.if_(
            b.app(b.loc("p"), b.loc("x")),
            b.block(
                vec![b.assign("found", b.some(found_val))],
                b.break_("$lfind", b.unit()),
            ),
            miss_step,
        ),
    )));
    b.lam(&["p", "xs"], b.block(stmts, b.var("found")))
}

fn list_all(b: &ExprBuilder) -> Expr {
    b.lam(
        &["p", "xs"],
        b.block(
            vec![
                b.var_decl("ok", b.bool_(true)),
                Stmt::Expr(b.for_ctrl(
                    "$lall",
                    "x",
                    b.loc("xs"),
                    b.if_(
                        b.app(b.loc("p"), b.loc("x")),
                        b.unit(),
                        b.block(
                            vec![b.assign("ok", b.bool_(false))],
                            b.break_("$lall", b.unit()),
                        ),
                    ),
                )),
            ],
            b.var("ok"),
        ),
    )
}

fn list_partition(b: &ExprBuilder) -> Expr {
    let push = |var: &str| {
        b.block(
            vec![b.assign(
                var,
                b.bin(BinOp::ListConcat, b.var(var), b.list(vec![b.loc("x")])),
            )],
            b.unit(),
        )
    };
    b.lam(
        &["p", "xs"],
        b.block(
            vec![
                b.var_decl("yes", b.list(vec![])),
                b.var_decl("no", b.list(vec![])),
                Stmt::Expr(b.each(
                    "x",
                    b.loc("xs"),
                    b.if_(b.app(b.loc("p"), b.loc("x")), push("yes"), push("no")),
                )),
            ],
            b.tuple(vec![b.var("yes"), b.var("no")]),
        ),
    )
}

fn list_initialize(b: &ExprBuilder) -> Expr {
    b.lam(
        &["n", "f"],
        b.gen_strict(b.block(
            vec![b.var_decl("i", b.int(0))],
            b.while_(
                b.bin(BinOp::Lt, b.var("i"), b.loc("n")),
                b.block(
                    vec![
                        b.let_("idx", b.var("i")),
                        b.assign("i", b.add_i(b.var("i"), b.int(1))),
                    ],
                    b.yield_(b.app(b.loc("f"), b.loc("idx"))),
                ),
            ),
        )),
    )
}
