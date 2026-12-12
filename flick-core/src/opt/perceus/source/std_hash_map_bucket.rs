//! Shared HAMT collision-bucket lookup and mutation templates for `HashMap` and `HashSet`.

use flick_ir::BinOp;

use super::expr_builder::{ExprBuilder, arm};
use super::std_schema_rt::rt;
use super::{Expr, ExprKind, Pat, Stmt};

/// Inserts or replaces `(k, v)` at hash `kh` in `root` using witness `eq`.
/// When `keep` is true (`HashSet`), an existing equal key keeps `orig_coll` unchanged.
#[expect(
    clippy::too_many_arguments,
    reason = "shared HAMT bucket update template for HashMap and HashSet"
)]
pub(super) fn bucket_insert(
    b: &ExprBuilder,
    con: &flick_ir::Constructor,
    keep: bool,
    orig_coll: Expr,
    w: &Expr,
    root: &Expr,
    size: Expr,
    eq_fn: Expr,
    kh: Expr,
    k: Expr,
    v: Expr,
) -> Expr {
    let make = |next_root: Expr, next_size: Expr| {
        b.app3(
            b.at(ExprKind::Con(con.clone())),
            w.clone(),
            next_root,
            next_size,
        )
    };
    let fresh = make(
        b.app4(
            rt(b, "Hamt.InsertFresh"),
            root.clone(),
            b.loc("bkh"),
            k.clone(),
            v.clone(),
        ),
        b.add_i(size.clone(), b.int(1)),
    );
    let on_bucket = if keep {
        bucket_insert_keep(b, con, orig_coll, w, root, size, eq_fn, k, v)
    } else {
        bucket_insert_replace(b, con, w, root, size, eq_fn, k, v)
    };
    b.block(
        vec![b.let_("bkh", kh)],
        b.match_(
            b.app2(rt(b, "Hamt.LookupBucket"), root.clone(), b.loc("bkh")),
            vec![arm(b.some_pat("bkt"), on_bucket), arm(Pat::Wild, fresh)],
        ),
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "keep-existing bucket arm for HashSet insert"
)]
fn bucket_insert_keep(
    b: &ExprBuilder,
    con: &flick_ir::Constructor,
    orig_coll: Expr,
    w: &Expr,
    root: &Expr,
    size: Expr,
    eq_fn: Expr,
    k: Expr,
    v: Expr,
) -> Expr {
    let pair_pat = b.tup_pat(&["ek", "ev"]);
    b.block(
        vec![
            b.var_decl("present", b.bool_(false)),
            Stmt::Expr(b.for_ctrl(
                "$hsetchk",
                "ent",
                b.loc("bkt"),
                b.match_(
                    b.loc("ent"),
                    vec![arm(
                        pair_pat,
                        b.if_(
                            b.app2(eq_fn, b.loc("ek"), k.clone()),
                            b.block(
                                vec![b.assign("present", b.bool_(true))],
                                b.break_("$hsetchk", b.unit()),
                            ),
                            b.unit(),
                        ),
                    )],
                ),
            )),
        ],
        b.if_(
            b.var("present"),
            orig_coll,
            b.app3(
                b.at(ExprKind::Con(con.clone())),
                w.clone(),
                b.app3(
                    rt(b, "Hamt.SetBucket"),
                    root.clone(),
                    b.loc("bkh"),
                    b.bin(
                        BinOp::ListConcat,
                        b.loc("bkt"),
                        b.list(vec![b.tuple(vec![k, v])]),
                    ),
                ),
                b.add_i(size, b.int(1)),
            ),
        ),
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "replace-in-place bucket arm for HashMap insert"
)]
fn bucket_insert_replace(
    b: &ExprBuilder,
    con: &flick_ir::Constructor,
    w: &Expr,
    root: &Expr,
    size: Expr,
    eq_fn: Expr,
    k: Expr,
    v: Expr,
) -> Expr {
    let pair_pat = b.tup_pat(&["ek", "ev"]);
    let updated = b.gen_strict(b.block(
        vec![Stmt::Expr(b.each(
            "ent",
            b.loc("bkt"),
            b.match_(
                b.loc("ent"),
                vec![arm(
                    pair_pat,
                    b.if_(
                        b.bin(
                            BinOp::And,
                            b.not(b.var("found")),
                            b.app2(eq_fn, b.loc("ek"), k.clone()),
                        ),
                        b.block(
                            vec![b.assign("found", b.bool_(true))],
                            b.yield_(b.tuple(vec![k.clone(), v.clone()])),
                        ),
                        b.yield_(b.tuple(vec![b.loc("ek"), b.loc("ev")])),
                    ),
                )],
            ),
        ))],
        b.if_(b.var("found"), b.unit(), b.yield_(b.tuple(vec![k, v]))),
    ));
    b.block(
        vec![b.var_decl("found", b.bool_(false)), b.let_("nbkt", updated)],
        b.app3(
            b.at(ExprKind::Con(con.clone())),
            w.clone(),
            b.app3(
                rt(b, "Hamt.SetBucket"),
                root.clone(),
                b.loc("bkh"),
                b.loc("nbkt"),
            ),
            b.if_(b.var("found"), size.clone(), b.add_i(size, b.int(1))),
        ),
    )
}

/// Removes `k` at hash `kh` from `root` using witness `eq`, returning `orig_coll` if absent.
#[expect(
    clippy::too_many_arguments,
    reason = "shared HAMT bucket removal template for HashMap and HashSet"
)]
pub(super) fn bucket_remove(
    b: &ExprBuilder,
    con: flick_ir::Constructor,
    orig_coll: Expr,
    w: Expr,
    root: &Expr,
    size: Expr,
    eq_fn: Expr,
    kh: Expr,
    k: Expr,
) -> Expr {
    let pair_pat = b.tup_pat(&["ek", "ev"]);
    let rest = b.gen_strict(b.each(
        "ent",
        b.loc("bkt"),
        b.match_(
            b.loc("ent"),
            vec![arm(
                pair_pat,
                b.if_(
                    b.bin(
                        BinOp::And,
                        b.not(b.var("rem")),
                        b.app2(eq_fn, b.loc("ek"), k),
                    ),
                    b.assign_e("rem", b.bool_(true)),
                    b.yield_(b.tuple(vec![b.loc("ek"), b.loc("ev")])),
                ),
            )],
        ),
    ));
    let on_bucket = b.block(
        vec![b.var_decl("rem", b.bool_(false)), b.let_("rest", rest)],
        b.if_(
            b.var("rem"),
            b.app3(
                b.at(ExprKind::Con(con)),
                w,
                b.app3(
                    rt(b, "Hamt.SetBucket"),
                    root.clone(),
                    b.loc("rkh"),
                    b.loc("rest"),
                ),
                b.sub_i(size, b.int(1)),
            ),
            orig_coll.clone(),
        ),
    );
    b.block(
        vec![b.let_("rkh", kh)],
        b.match_(
            b.app2(rt(b, "Hamt.LookupBucket"), root.clone(), b.loc("rkh")),
            vec![arm(b.some_pat("bkt"), on_bucket), arm(Pat::Wild, orig_coll)],
        ),
    )
}

/// Looks up `k` at hash `kh` inside `root` using witness `eq`, returning `Option v`.
pub(super) fn bucket_get(b: &ExprBuilder, root: Expr, eq_fn: Expr, kh: Expr, k: Expr) -> Expr {
    let pair_pat = b.tup_pat(&["ek", "ev"]);
    let scan = b.block(
        vec![
            b.var_decl("found", b.none()),
            Stmt::Expr(b.for_ctrl(
                "$hmget",
                "ent",
                b.loc("bkt"),
                b.match_(
                    b.loc("ent"),
                    vec![arm(
                        pair_pat,
                        b.if_(
                            b.app2(eq_fn, b.loc("ek"), k),
                            b.block(
                                vec![b.assign("found", b.some(b.loc("ev")))],
                                b.break_("$hmget", b.unit()),
                            ),
                            b.unit(),
                        ),
                    )],
                ),
            )),
        ],
        b.var("found"),
    );
    b.match_(
        b.app2(rt(b, "Hamt.LookupBucket"), root, kh),
        vec![arm(b.some_pat("bkt"), scan), arm(Pat::Wild, b.none())],
    )
}

/// Tests whether `k` at hash `kh` exists inside `root` using witness `eq`.
pub(super) fn bucket_has(b: &ExprBuilder, root: Expr, eq_fn: Expr, kh: Expr, k: Expr) -> Expr {
    let pair_pat = b.tup_pat(&["ek", "_"]);
    let scan = b.block(
        vec![
            b.var_decl("found", b.bool_(false)),
            Stmt::Expr(b.for_ctrl(
                "$hmhas",
                "ent",
                b.loc("bkt"),
                b.match_(
                    b.loc("ent"),
                    vec![arm(
                        pair_pat,
                        b.if_(
                            b.app2(eq_fn, b.loc("ek"), k),
                            b.block(
                                vec![b.assign("found", b.bool_(true))],
                                b.break_("$hmhas", b.unit()),
                            ),
                            b.unit(),
                        ),
                    )],
                ),
            )),
        ],
        b.var("found"),
    );
    b.match_(
        b.app2(rt(b, "Hamt.LookupBucket"), root, kh),
        vec![arm(b.some_pat("bkt"), scan), arm(Pat::Wild, b.bool_(false))],
    )
}
