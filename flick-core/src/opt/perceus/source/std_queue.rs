//! Native `Queue` IR adapter backed by tier-neutral `QueueIntrinsic` ring buffers.
//!
//! Uncontended fast paths execute in one atomic VM intrinsic call; contended
//! blocking (`Suspend` offer / empty take) parks on a `Deferred` with
//! interrupt-safe cancellation cleanup.

mod offer;
mod shared;
mod take;
mod take_batch;

use flick_ir::memory::QueueIntrinsic;
use flick_ir::{Foreign, ForeignMode};

use super::expr_builder::{ExprBuilder, arm};
use super::lazy_scope::has_standard_shape;
use super::{Code, Env, Expr, Intrinsic, Local, Lower, LowerError, Pat, Span};
use shared::{q_drain_and_wake_takes, q_finish_expr, q_make_expr, q_rt};

impl Lower<'_> {
    pub(super) fn std_queue_foreign(
        &mut self,
        value: &Foreign,
        span: Span,
        block: &mut Code,
    ) -> Option<Result<Local, LowerError>> {
        if value.dicts != 0 || value.mode != ForeignMode::Effect || !has_standard_shape(value) {
            return None;
        }
        if value.binding.from()? != "flick:Queue" {
            return None;
        }
        let bind = value.binding.export_name().unwrap_or("");
        let stages = value.stages.len();
        if let Some(op) = direct_queue_intrinsic(bind, stages) {
            return Some(self.intrinsic(Intrinsic::Queue(op), false, vec![], block, span));
        }
        let b = ExprBuilder::new(span, "$q");
        let expr = queue_template(&b, bind, stages)?;
        Some(self.expr(&expr, &Env::new(), block))
    }
}

fn direct_queue_intrinsic(bind: &str, stages: usize) -> Option<QueueIntrinsic> {
    match (bind, stages) {
        ("size", 1) => Some(QueueIntrinsic::Size),
        ("isFull", 1) => Some(QueueIntrinsic::IsFull),
        _ => None,
    }
}

fn queue_template(b: &ExprBuilder, bind: &str, stages: usize) -> Option<Expr> {
    match (bind, stages) {
        ("flickMake", 1) => Some(make_template(b)),
        ("bounded", 1) => Some(b.lam(&["c"], q_make_expr(b, b.loc("c"), b.int(0)))),
        ("dropping", 1) => Some(b.lam(&["c"], q_make_expr(b, b.loc("c"), b.int(1)))),
        ("sliding", 1) => Some(b.lam(&["c"], q_make_expr(b, b.loc("c"), b.int(2)))),
        ("unbounded", 1) => Some(b.lam(&["_u"], q_make_expr(b, b.int(-1), b.int(0)))),
        ("offer", 2) => Some(offer::offer_template(b)),
        ("flickOfferOwned", 2) => Some(offer::offer_owned_template(b)),
        ("flickOfferOwnedOrCancel", 3) => Some(offer::offer_owned_or_cancel_template(b)),
        ("offerAll", 2) => Some(offer::offer_all_template(b)),
        ("fail", 2) => Some(b.lam(
            &["e", "q"],
            b.app(
                q_finish_expr(
                    b,
                    false,
                    b.some(b.app(b.global("Cause", "fail"), b.loc("e"))),
                ),
                b.loc("q"),
            ),
        )),
        ("flickFailCause", 2) => Some(b.lam(
            &["c", "q"],
            b.app(q_finish_expr(b, false, b.some(b.loc("c"))), b.loc("q")),
        )),
        ("end", 1) => Some(q_finish_expr(b, false, b.none())),
        ("interrupt", 1) => Some(q_finish_expr(
            b,
            false,
            b.some(b.app(b.global("Cause", "interrupt"), b.none())),
        )),
        ("shutdown", 1) => Some(q_finish_expr(
            b,
            true,
            b.some(b.app(b.global("Cause", "interrupt"), b.none())),
        )),
        ("clear", 1) => Some(take::clear_template(b)),
        ("flickTakeAll", 1) => Some(take_batch::take_all_template(b)),
        ("collect", 1) => Some(take_batch::collect_template(b)),
        ("flickTakeN", 2) => Some(b.lam(
            &["n", "q"],
            b.app3(
                b.global("Queue", "take_between"),
                b.loc("n"),
                b.loc("n"),
                b.loc("q"),
            ),
        )),
        ("flickTakeBetween", 3) => Some(take_batch::take_between_template(b)),
        ("flickTake", 1) => Some(take::take_one_template(b)),
        ("poll", 1) => Some(take::poll_template(b)),
        ("flickPeek", 1) => Some(take::peek_template(b)),
        ("flush", 1) => Some(flush_template(b)),
        ("await", 1) => Some(await_template(b)),
        ("into", 2) => Some(into_template(b)),
        _ => None,
    }
}

fn make_template(b: &ExprBuilder) -> Expr {
    let strat_pat = |name: &str| Pat::Con(ExprBuilder::con("Queue", "Strategy", name, 0), vec![]);
    let cap = b.match_(
        b.field(b.loc("opts"), "capacity"),
        [arm(b.some_pat("c"), b.loc("c")), arm(Pat::Wild, b.int(-1))],
    );
    let decode_strat = b.match_(
        b.loc("st"),
        [
            arm(strat_pat("Dropping"), b.int(1)),
            arm(strat_pat("Sliding"), b.int(2)),
            arm(Pat::Wild, b.int(0)),
        ],
    );
    let strat = b.match_(
        b.field(b.loc("opts"), "strategy"),
        [
            arm(b.some_pat("st"), decode_strat),
            arm(Pat::Wild, b.int(0)),
        ],
    );
    b.lam(
        &["opts"],
        b.block(
            [b.let_("cap", cap), b.let_("strat", strat)],
            q_make_expr(b, b.loc("cap"), b.loc("strat")),
        ),
    )
}

fn flush_template(b: &ExprBuilder) -> Expr {
    b.lam(&["q"], b.block([q_drain_and_wake_takes(b)], b.unit()))
}

fn await_template(b: &ExprBuilder) -> Expr {
    let on_done = b.match_(
        b.dawait(b.app(q_rt(b, "DoneDeferred"), b.loc("q"))),
        [
            arm(
                b.some_pat("c"),
                b.app(b.global("Failure", "rethrow"), b.loc("c")),
            ),
            arm(Pat::Wild, b.unit()),
        ],
    );
    b.lam(&["q"], on_done)
}

fn into_template(b: &ExprBuilder) -> Expr {
    let exit_fail = b.app(
        b.global("Exit", "failure"),
        b.app(b.global("Effect.Core", "exit"), b.loc("t")),
    );
    let body = b.match_(
        exit_fail,
        [
            arm(
                b.some_pat("c"),
                b.app2(b.global("Queue", "fail_cause"), b.loc("c"), b.loc("q")),
            ),
            arm(Pat::Wild, b.app(b.global("Queue", "end"), b.loc("q"))),
        ],
    );
    b.lam(&["q", "t"], body)
}
