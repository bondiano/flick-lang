//! Single-element `Queue` consumption IR templates (`clear`, `take`, `poll`, `peek`).

use flick_ir::BinOp;

use super::super::expr_builder::{ExprBuilder, arm};
use super::super::{Expr, Pat};
use super::shared::{q_park_take_expr, q_rt, q_wake_offers, some_wild_pat};

pub(super) fn clear_template(b: &ExprBuilder) -> Expr {
    let body = b.match_(
        b.app(q_rt(b, "Clear"), b.loc("q")),
        [arm(
            b.tup_pat(&["tag", "payload", "woken"]),
            b.if_(
                b.bin(BinOp::Eq, b.loc("tag"), b.int(2)),
                b.app(b.global("Failure", "rethrow"), b.loc("payload")),
                b.block([q_wake_offers(b, b.loc("woken"), true)], b.loc("payload")),
            ),
        )],
    );
    b.lam(&["q"], body)
}

pub(super) fn take_one_template(b: &ExprBuilder) -> Expr {
    let slow_step = b.match_(
        b.app(q_rt(b, "TakeStep"), b.loc("q")),
        [arm(
            b.tup_pat(&["tag", "payload", "woken"]),
            b.if_(
                b.bin(BinOp::Eq, b.loc("tag"), b.int(0)),
                b.block(
                    [q_wake_offers(b, b.loc("woken"), true)],
                    b.break_("qt1", b.loc("payload")),
                ),
                b.if_(
                    b.bin(BinOp::Eq, b.loc("tag"), b.int(1)),
                    b.break_("qt1", b.none()),
                    b.if_(
                        b.bin(BinOp::Eq, b.loc("tag"), b.int(2)),
                        b.app(b.global("Failure", "rethrow"), b.loc("payload")),
                        q_park_take_expr(b),
                    ),
                ),
            ),
        )],
    );
    let body = b.block(
        [b.let_("fast", b.app(q_rt(b, "TakeFast"), b.loc("q")))],
        b.match_(
            b.loc("fast"),
            [
                arm(some_wild_pat(), b.loc("fast")),
                arm(Pat::Wild, b.loop_ctrl("qt1", slow_step)),
            ],
        ),
    );
    b.lam(&["q"], body)
}

pub(super) fn poll_template(b: &ExprBuilder) -> Expr {
    let slow = b.match_(
        b.app(q_rt(b, "TakeStep"), b.loc("q")),
        [arm(
            b.tup_pat(&["tag", "payload", "woken"]),
            b.if_(
                b.bin(BinOp::Eq, b.loc("tag"), b.int(0)),
                b.block([q_wake_offers(b, b.loc("woken"), true)], b.loc("payload")),
                b.none(),
            ),
        )],
    );
    let body = b.block(
        [b.let_("fast", b.app(q_rt(b, "TakeFast"), b.loc("q")))],
        b.match_(
            b.loc("fast"),
            [arm(some_wild_pat(), b.loc("fast")), arm(Pat::Wild, slow)],
        ),
    );
    b.lam(&["q"], body)
}

pub(super) fn peek_template(b: &ExprBuilder) -> Expr {
    let slow_step = b.match_(
        b.app(q_rt(b, "PeekStep"), b.loc("q")),
        [arm(
            b.tup_pat(&["tag", "payload"]),
            b.if_(
                b.bin(BinOp::Eq, b.loc("tag"), b.int(0)),
                b.break_("qpk", b.loc("payload")),
                b.if_(
                    b.bin(BinOp::Eq, b.loc("tag"), b.int(1)),
                    b.break_("qpk", b.none()),
                    b.if_(
                        b.bin(BinOp::Eq, b.loc("tag"), b.int(2)),
                        b.app(b.global("Failure", "rethrow"), b.loc("payload")),
                        q_park_take_expr(b),
                    ),
                ),
            ),
        )],
    );
    let body = b.block(
        [b.let_("fast", b.app(q_rt(b, "PeekFast"), b.loc("q")))],
        b.match_(
            b.loc("fast"),
            [
                arm(some_wild_pat(), b.loc("fast")),
                arm(Pat::Wild, b.loop_ctrl("qpk", slow_step)),
            ],
        ),
    );
    b.lam(&["q"], body)
}
