//! Native Rust VM lowering of `Http.UrlParams` and of the query and form
//! parameters of `Http.ServerRequest`: parameters are the ordered list of
//! their key and value pairs.

use flick_ir::BinOp;

use super::expr_builder::{ExprBuilder, arm};
use super::std_schema_rt::{cat, pair_pat, rt, str_lit};
use super::{Expr, Pat, Stmt};

/// The `flick:http/UrlParams` binding `bind` with `stages` arguments.
pub(super) fn url_params_foreign(b: &ExprBuilder, bind: &str, stages: usize) -> Option<Expr> {
    Some(match (bind, stages) {
        ("make" | "fromInput", 1) => b.lam(&["inp"], b.loc("inp")),
        ("empty", 0) => b.list(Vec::new()),
        ("getAll", 2) => lookup(b, "all", b.list(Vec::new()), |b| {
            b.assign_e(
                "all",
                b.bin(BinOp::Concat, b.var("all"), b.list(vec![b.loc("pv")])),
            )
        }),
        ("getFirst", 2) => lookup(b, "first", b.none(), |b| {
            b.match_(
                b.var("first"),
                vec![
                    arm(b.some_pat("_seen"), b.unit()),
                    arm(Pat::Wild, b.assign_e("first", b.some(b.loc("pv")))),
                ],
            )
        }),
        ("getLast", 2) => lookup(b, "last", b.none(), |b| {
            b.assign_e("last", b.some(b.loc("pv")))
        }),
        _ => return None,
    })
}

/// `fun key params -> …` folding the values of `key` into the variable `out`.
fn lookup(b: &ExprBuilder, out: &str, init: Expr, found: impl Fn(&ExprBuilder) -> Expr) -> Expr {
    let step = b.match_(
        b.loc("pair"),
        vec![arm(
            pair_pat(b, "pk", "pv"),
            b.if_(
                b.bin(BinOp::Eq, b.loc("pk"), b.loc("key")),
                found(b),
                b.unit(),
            ),
        )],
    );
    b.lam(
        &["key", "params"],
        b.block(
            vec![
                b.var_decl(out, init),
                Stmt::Expr(b.each("pair", b.loc("params"), step)),
            ],
            b.var(out),
        ),
    )
}

/// The parameters of the query of a URL: `?` and what follows it.
pub(super) fn query_params(b: &ExprBuilder, url: Expr) -> Expr {
    b.match_(
        b.app(rt(b, "Schema.RouteParseUrl"), url),
        vec![
            arm(
                b.some_pat("parsed"),
                b.match_(
                    b.loc("parsed"),
                    vec![arm(pair_pat(b, "_path", "query"), b.loc("query"))],
                ),
            ),
            arm(Pat::Wild, b.list(Vec::new())),
        ],
    )
}

/// The parameters of a form body, decoded as a query is.
pub(super) fn form_params(b: &ExprBuilder, body: Expr) -> Expr {
    query_params(b, cat(b, str_lit(b, "?"), body))
}
