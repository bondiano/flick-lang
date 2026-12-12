//! Shared native `Queue` intrinsic helpers and waiter parking/wakeup IR builders.

use flick_ir::BinOp;

use super::super::expr_builder::{ExprBuilder, arm};
use super::super::{Expr, Pat, Stmt};

pub(super) fn q_rt(b: &ExprBuilder, op: &str) -> Expr {
    b.global("$rt", &format!("Queue.{op}"))
}

pub(super) fn some_wild_pat() -> Pat {
    Pat::Con(
        ExprBuilder::con("Prelude", "Option", "Some", 1),
        vec![Pat::Wild],
    )
}

pub(super) fn q_make_expr(b: &ExprBuilder, cap: Expr, strat: Expr) -> Expr {
    b.app3(q_rt(b, "New"), cap, strat, b.dmake())
}

fn uninterruptible_task(b: &ExprBuilder, body: Expr) -> Expr {
    b.app(
        b.global("Effect.Concurrency", "uninterruptible"),
        b.task(body),
    )
}

pub(super) fn q_wake_takes_list(b: &ExprBuilder, takes_expr: Expr) -> Stmt {
    let wake_loop = b.for_ctrl(
        "qt",
        "td",
        b.loc("takes_w"),
        b.block([b.dsucceed(b.unit(), b.loc("td"))], b.unit()),
    );
    b.let_(
        "_wt",
        b.block(
            [b.let_("takes_w", takes_expr)],
            b.match_(
                b.loc("takes_w"),
                [
                    arm(Pat::List(vec![], None), b.unit()),
                    arm(Pat::Wild, uninterruptible_task(b, wake_loop)),
                ],
            ),
        ),
    )
}

pub(super) fn q_drain_and_wake_takes(b: &ExprBuilder) -> Stmt {
    let body = b.for_ctrl(
        "qt",
        "td",
        b.app(q_rt(b, "DrainTakes"), b.loc("q")),
        b.block([b.dsucceed(b.unit(), b.loc("td"))], b.unit()),
    );
    b.let_("_wt", uninterruptible_task(b, body))
}

pub(super) fn q_wake_offers(b: &ExprBuilder, offers_expr: Expr, accepted: bool) -> Stmt {
    let wake_loop = b.for_ctrl(
        "qo",
        "od",
        b.loc("offers_w"),
        b.block([b.dsucceed(b.bool_(accepted), b.loc("od"))], b.unit()),
    );
    b.let_(
        "_wo",
        b.block(
            [b.let_("offers_w", offers_expr)],
            b.match_(
                b.loc("offers_w"),
                [
                    arm(Pat::List(vec![], None), b.unit()),
                    arm(Pat::Wild, uninterruptible_task(b, wake_loop)),
                ],
            ),
        ),
    )
}

pub(super) fn q_park_take_expr(b: &ExprBuilder) -> Expr {
    let cleanup = b.lam(
        &["ex"],
        b.if_(
            b.app(b.global("Exit", "is_failure"), b.loc("ex")),
            b.some(b.task(b.app2(q_rt(b, "CancelTake"), b.loc("wid"), b.loc("q")))),
            b.none(),
        ),
    );
    let await_td = b.app3(
        b.global("Effect.Errors", "on_exit_primitive"),
        b.bool_(false),
        cleanup,
        b.app(b.loc("restore"), b.task(b.dawait(b.loc("td")))),
    );
    let masked = b.lam(
        &["restore"],
        b.block(
            [
                b.let_("td", b.dmake()),
                b.let_("wid", b.app2(q_rt(b, "ParkTake"), b.loc("td"), b.loc("q"))),
            ],
            b.if_(b.bin(BinOp::Ge, b.loc("wid"), b.int(0)), await_td, b.unit()),
        ),
    );
    b.app(
        b.global("Effect.Concurrency", "uninterruptible_mask"),
        masked,
    )
}

pub(super) fn q_finish_expr(b: &ExprBuilder, clear_items: bool, opt_cause: Expr) -> Expr {
    let close_now = b.block(
        [
            q_wake_offers(b, b.loc("offers"), false),
            q_wake_takes_list(b, b.loc("takes")),
            b.dsucceed(b.loc("oc"), b.loc("done_d")),
        ],
        b.bool_(true),
    );
    let body = b.block(
        [b.let_("oc", opt_cause)],
        b.match_(
            b.app3(
                q_rt(b, "Finish"),
                b.bool_(clear_items),
                b.loc("oc"),
                b.loc("q"),
            ),
            [arm(
                b.tup_pat(&["closed", "offers", "takes", "done_d"]),
                b.if_(b.loc("closed"), close_now, b.bool_(false)),
            )],
        ),
    );
    b.lam(&["q"], body)
}
