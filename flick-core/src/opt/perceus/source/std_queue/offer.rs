//! `Queue.offer`, `Queue.offer_owned`, and `Queue.offer_all` IR templates.

use flick_ir::BinOp;

use super::super::expr_builder::{ExprBuilder, arm};
use super::super::{Expr, Stmt};
use super::shared::{q_drain_and_wake_takes, q_rt};

fn offer_park_expr(b: &ExprBuilder) -> Expr {
    let cleanup = b.lam(
        &["ex"],
        b.if_(
            b.app(b.global("Exit", "is_failure"), b.loc("ex")),
            b.some(b.task(b.app2(q_rt(b, "CancelOffer"), b.loc("wid"), b.loc("q")))),
            b.none(),
        ),
    );
    let await_d = b.app3(
        b.global("Effect.Errors", "on_exit_primitive"),
        b.bool_(false),
        cleanup,
        b.app(b.loc("restore"), b.task(b.dawait(b.loc("d")))),
    );
    let wake_and_true = b.block([q_drain_and_wake_takes(b)], b.bool_(true));
    let masked = b.lam(
        &["restore"],
        b.block(
            [
                b.let_("d", b.dmake()),
                b.let_(
                    "wid",
                    b.app3(q_rt(b, "OfferPark"), b.loc("x"), b.loc("d"), b.loc("q")),
                ),
            ],
            b.if_(
                b.bin(BinOp::Ge, b.loc("wid"), b.int(0)),
                await_d,
                b.if_(
                    b.bin(BinOp::Eq, b.loc("wid"), b.int(-2)),
                    b.bool_(true),
                    b.if_(
                        b.bin(BinOp::Eq, b.loc("wid"), b.int(-3)),
                        wake_and_true,
                        b.bool_(false),
                    ),
                ),
            ),
        ),
    );
    b.app(
        b.global("Effect.Concurrency", "uninterruptible_mask"),
        masked,
    )
}

pub(super) fn offer_template(b: &ExprBuilder) -> Expr {
    let wake_and_true = b.block([q_drain_and_wake_takes(b)], b.bool_(true));
    let body = b.block(
        [b.let_("r", b.app2(q_rt(b, "OfferFast"), b.loc("x"), b.loc("q")))],
        b.if_(
            b.bin(BinOp::Eq, b.loc("r"), b.int(1)),
            b.bool_(true),
            b.if_(
                b.bin(BinOp::Eq, b.loc("r"), b.int(0)),
                b.bool_(false),
                b.if_(
                    b.bin(BinOp::Eq, b.loc("r"), b.int(2)),
                    wake_and_true,
                    offer_park_expr(b),
                ),
            ),
        ),
    );
    b.lam(&["x", "q"], body)
}

pub(super) fn offer_owned_template(b: &ExprBuilder) -> Expr {
    b.lam(
        &["x", "q"],
        b.if_(
            b.app2(b.global("Queue", "offer"), b.loc("x"), b.loc("q")),
            b.ok(b.unit()),
            b.err(b.loc("x")),
        ),
    )
}

pub(super) fn offer_all_template(b: &ExprBuilder) -> Expr {
    let offer_rem = b.gen_strict(b.for_ctrl(
        "qoa",
        "x",
        b.loc("rest"),
        b.if_(
            b.app2(b.global("Queue", "offer"), b.loc("x"), b.loc("q")),
            b.unit(),
            b.yield_(b.loc("x")),
        ),
    ));
    let suspend_rem = b.block(
        [Stmt::Expr(b.if_(
            b.bin(BinOp::Eq, b.loc("mode"), b.int(3)),
            b.block([q_drain_and_wake_takes(b)], b.unit()),
            b.unit(),
        ))],
        offer_rem,
    );
    let body = b.match_(
        b.app2(q_rt(b, "OfferAllFast"), b.loc("xs"), b.loc("q")),
        [arm(
            b.tup_pat(&["mode", "rest"]),
            b.if_(
                b.bin(BinOp::Eq, b.loc("mode"), b.int(0)),
                b.loc("rest"),
                b.if_(
                    b.bin(BinOp::Eq, b.loc("mode"), b.int(1)),
                    b.block([q_drain_and_wake_takes(b)], b.loc("rest")),
                    suspend_rem,
                ),
            ),
        )],
    );
    b.lam(&["xs", "q"], body)
}
