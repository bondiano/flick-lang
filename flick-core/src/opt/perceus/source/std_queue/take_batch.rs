//! Batch `Queue` consumption IR templates (`take_all`, `take_between`, `collect`).

use flick_ir::BinOp;

use super::super::expr_builder::{ExprBuilder, arm};
use super::super::{Expr, Pat};
use super::shared::{q_park_take_expr, q_rt, q_wake_offers};

pub(super) fn take_all_template(b: &ExprBuilder) -> Expr {
    let on_got = b.block(
        [q_wake_offers(b, b.loc("woken"), true)],
        b.match_(
            b.loc("payload"),
            [arm(
                b.tup_pat(&["h", "tl"]),
                b.break_(
                    "qta",
                    b.some(b.app2(b.global("NonEmpty", "cons"), b.loc("h"), b.loc("tl"))),
                ),
            )],
        ),
    );
    let step = b.match_(
        b.app(q_rt(b, "TakeAllStep"), b.loc("q")),
        [arm(
            b.tup_pat(&["tag", "payload", "woken"]),
            b.if_(
                b.bin(BinOp::Eq, b.loc("tag"), b.int(0)),
                on_got,
                b.if_(
                    b.bin(BinOp::Eq, b.loc("tag"), b.int(1)),
                    b.break_("qta", b.none()),
                    b.if_(
                        b.bin(BinOp::Eq, b.loc("tag"), b.int(2)),
                        b.app(b.global("Failure", "rethrow"), b.loc("payload")),
                        q_park_take_expr(b),
                    ),
                ),
            ),
        )],
    );
    b.lam(&["q"], b.loop_ctrl("qta", step))
}

fn take_between_more_gen(b: &ExprBuilder) -> Expr {
    let yield_chunk =
        |id: &str, src: Expr| b.let_("_yc", b.for_ctrl(id, "x", src, b.yield_(b.loc("x"))));
    let on_more = b.block(
        [
            q_wake_offers(b, b.loc("w2"), true),
            yield_chunk("qtby1", b.loc("p2")),
            b.assign(
                "got",
                b.add_i(
                    b.var("got"),
                    b.app(b.global("List.Core", "length"), b.loc("p2")),
                ),
            ),
        ],
        b.if_(
            b.bin(BinOp::Ge, b.var("got"), b.loc("mn")),
            b.break_("qtbm", b.unit()),
            b.unit(),
        ),
    );
    let more_step = b.block(
        [b.let_("need", b.sub_i(b.loc("mx"), b.var("got")))],
        b.if_(
            b.bin(BinOp::Le, b.loc("need"), b.int(0)),
            b.break_("qtbm", b.unit()),
            b.match_(
                b.app2(q_rt(b, "TakeUpTo"), b.loc("need"), b.loc("q")),
                [arm(
                    b.tup_pat(&["t2", "p2", "w2"]),
                    b.if_(
                        b.bin(BinOp::Eq, b.loc("t2"), b.int(0)),
                        on_more,
                        b.if_(
                            b.bin(BinOp::Eq, b.loc("t2"), b.int(3)),
                            q_park_take_expr(b),
                            b.break_("qtbm", b.unit()),
                        ),
                    ),
                )],
            ),
        ),
    );
    b.gen_strict(b.block(
        [
            yield_chunk("qtby0", b.loc("payload")),
            b.var_decl("got", b.loc("got0")),
        ],
        b.loop_ctrl("qtbm", more_step),
    ))
}

pub(super) fn take_between_template(b: &ExprBuilder) -> Expr {
    let on_first_chunk = b.block(
        [
            q_wake_offers(b, b.loc("woken"), true),
            b.let_(
                "got0",
                b.app(b.global("List.Core", "length"), b.loc("payload")),
            ),
        ],
        b.if_(
            b.bin(BinOp::Ge, b.loc("got0"), b.loc("mn")),
            b.break_("qtb", b.some(b.loc("payload"))),
            b.break_("qtb", b.some(take_between_more_gen(b))),
        ),
    );
    let on_open_empty = b.if_(
        b.bin(BinOp::Le, b.loc("mn"), b.int(0)),
        b.break_("qtb", b.some(b.list(vec![]))),
        q_park_take_expr(b),
    );
    let step = b.match_(
        b.app2(q_rt(b, "TakeUpTo"), b.loc("mx"), b.loc("q")),
        [arm(
            b.tup_pat(&["tag", "payload", "woken"]),
            b.if_(
                b.bin(BinOp::Eq, b.loc("tag"), b.int(0)),
                on_first_chunk,
                b.if_(
                    b.bin(BinOp::Eq, b.loc("tag"), b.int(1)),
                    b.break_("qtb", b.none()),
                    b.if_(
                        b.bin(BinOp::Eq, b.loc("tag"), b.int(2)),
                        b.app(b.global("Failure", "rethrow"), b.loc("payload")),
                        on_open_empty,
                    ),
                ),
            ),
        )],
    );
    let invalid_range = b.bin(
        BinOp::Or,
        b.bin(BinOp::Lt, b.loc("mx"), b.loc("mn")),
        b.bin(BinOp::Le, b.loc("mx"), b.int(0)),
    );
    b.lam(
        &["mn", "mx", "q"],
        b.if_(
            invalid_range,
            b.some(b.list(vec![])),
            b.loop_ctrl("qtb", step),
        ),
    )
}

pub(super) fn collect_template(b: &ExprBuilder) -> Expr {
    let step = b.match_(
        b.app(b.global("Queue", "take"), b.loc("q")),
        [
            arm(b.some_pat("x"), b.yield_(b.loc("x"))),
            arm(Pat::Wild, b.break_("qcol", b.unit())),
        ],
    );
    b.lam(&["q"], b.gen_strict(b.loop_ctrl("qcol", step)))
}
