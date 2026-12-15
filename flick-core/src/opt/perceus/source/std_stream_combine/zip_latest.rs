//! `Stream.Combine` `zipLatestAll` helper.

use flick_ir::BinOp;

use super::super::expr_builder::{ExprBuilder, arm};
use super::super::std_schema_rt::rt;
use super::super::{Expr, ExprKind, Pat, Stmt};

fn unwrap_all_some(b: &ExprBuilder, slots: Expr) -> Expr {
    let step = b.match_(
        b.rget(b.loc("slot")),
        [
            arm(b.some_pat("v"), b.yield_(b.loc("v"))),
            arm(Pat::Wild, b.unit()),
        ],
    );
    b.gen_strict(b.each("slot", slots, step))
}

fn latest_channel_step(b: &ExprBuilder) -> Expr {
    let wait_ready = b.block(
        [Stmt::Expr(
            b.app(b.global("Latch", "await_"), b.loc("ready")),
        )],
        b.none(),
    );
    let emit_snap = b.block(
        [
            b.let_("snap", unwrap_all_some(b, b.loc("slots"))),
            b.let_("_op", b.app(b.global("Latch", "open"), b.loc("ready"))),
        ],
        b.some(b.list([b.loc("snap")])),
    );
    let next_cnt = b.if_(
        b.loc("was"),
        b.rget(b.loc("seen")),
        b.add_i(b.rget(b.loc("seen")), b.int(1)),
    );
    let critical = b.task(b.block(
        [
            b.let_("was", b.rget(b.loc("has_i"))),
            b.rset(b.loc("has_i"), b.bool_(true)),
            b.rset(b.loc("slot_i"), b.some(b.loc("a"))),
            b.let_("cnt", next_cnt),
            b.rset(b.loc("seen"), b.loc("cnt")),
        ],
        b.if_(
            b.bin(BinOp::Lt, b.loc("cnt"), b.loc("n")),
            b.none(),
            emit_snap,
        ),
    ));
    let on_elem = b.lam(
        &["a"],
        b.match_(
            b.app2(b.global("Semaphore", "with_permit"), b.loc("lk"), critical),
            [
                arm(b.some_pat("chunks"), b.some(b.loc("chunks"))),
                arm(Pat::Wild, wait_ready),
            ],
        ),
    );
    let filter_opt = b.lam(
        &["o"],
        b.match_(
            b.loc("o"),
            [
                arm(b.some_pat("v"), b.ok(b.loc("v"))),
                arm(Pat::Wild, b.err(b.unit())),
            ],
        ),
    );
    let on_done = b.lam(
        &["_d"],
        b.if_(
            b.not(b.rget(b.loc("has_i"))),
            b.block(
                [b.let_("_o", b.app(b.global("Latch", "open"), b.loc("empty_l")))],
                b.unit(),
            ),
            b.unit(),
        ),
    );
    let flat_s = b.app(rt(b, "Helper.ch_flatten_array"), b.loc("s"));
    let stmts = [
        b.let_("ci", b.var("i")),
        b.assign("i", b.add_i(b.loc("ci"), b.int(1))),
        b.let_(
            "slot_i",
            b.app2(rt(b, "Helper.list_at"), b.loc("ci"), b.loc("slots")),
        ),
        b.let_("has_i", b.rmake(b.bool_(false))),
        b.let_("mapped", b.app2(rt(b, "Helper.ch_map"), on_elem, flat_s)),
        b.let_(
            "kept",
            b.app2(rt(b, "Helper.ch_filter_map"), filter_opt, b.loc("mapped")),
        ),
        b.let_(
            "ch",
            b.app2(rt(b, "Helper.ch_map_done"), on_done, b.loc("kept")),
        ),
    ];
    b.block(stmts, b.yield_(b.loc("ch")))
}

pub(super) fn st_zip_latest_all_helper(b: &ExprBuilder) -> Expr {
    let init_slots = b.gen_strict(b.each("_s", b.loc("streams"), b.yield_(b.rmake(b.none()))));
    let merge_opts = b.at(ExprKind::Record(vec![
        ("bufferSize".into(), b.some(b.int(1))),
        ("concurrency".into(), b.none()),
        ("switch".into(), b.bool_(false)),
    ]));
    let merged = b.app2(
        rt(b, "Helper.ch_merge_all"),
        merge_opts,
        b.app(rt(b, "Helper.ch_from_list"), b.loc("chs")),
    );
    let fin = b.app2(
        rt(b, "Helper.ch_interrupt_when"),
        b.task(b.app(b.global("Latch", "await_"), b.loc("empty_l"))),
        b.loc("merged"),
    );
    let stmts = [
        b.let_(
            "n",
            b.app(b.global("List.Core", "length"), b.loc("streams")),
        ),
        b.let_("slots", init_slots),
        b.let_("seen", b.rmake(b.int(0))),
        b.let_("lk", b.app(b.global("Semaphore", "make"), b.int(1))),
        b.let_("ready", b.app(b.global("Latch", "make"), b.bool_(false))),
        b.let_("empty_l", b.app(b.global("Latch", "make"), b.bool_(false))),
        b.var_decl("i", b.int(0)),
        b.let_(
            "chs",
            b.gen_strict(b.each("s", b.loc("streams"), latest_channel_step(b))),
        ),
        b.let_("merged", merged),
        b.let_("fin", fin),
    ];
    b.lam(
        &["streams", "up", "own"],
        b.block(stmts, b.app2(b.loc("fin"), b.loc("up"), b.loc("own"))),
    )
}
