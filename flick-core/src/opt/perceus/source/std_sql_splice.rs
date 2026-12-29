//! Template subquery/CTE placeholder renumbering (`$n` and `?n`) and splicing
//! helpers for pure `flick:sql` lowering.

use flick_ir::{Arith, BinOp, Num};

use super::expr_builder::{ExprBuilder, arm};
use super::std_schema_rt::{cat, rt, str_lit};
use super::std_sql::record;
use super::{Expr, Pat, Stmt};

fn char_code_or_neg(b: &ExprBuilder, idx: Expr, text: Expr) -> Expr {
    b.match_(
        b.app2(rt(b, "String.CharCodeAt"), idx, text),
        [arm(b.some_pat("c"), b.loc("c")), arm(Pat::Wild, b.int(-1))],
    )
}

fn is_ascii_digit(b: &ExprBuilder, code: Expr) -> Expr {
    b.bin(
        BinOp::And,
        b.bin(BinOp::Ge, code.clone(), b.int(48)),
        b.bin(BinOp::Le, code, b.int(57)),
    )
}

fn sql_renumber_quote_branch(b: &ExprBuilder) -> Expr {
    let next_q = char_code_or_neg(b, b.add_i(b.var("i"), b.int(1)), b.loc("text"));
    let on_quote_char = b.if_(
        b.bin(BinOp::Eq, next_q, b.int(34)),
        b.assign_e("i", b.add_i(b.var("i"), b.int(2))),
        b.block(
            [b.assign("i", b.add_i(b.var("i"), b.int(1)))],
            b.break_("$sqq", b.unit()),
        ),
    );
    let q_step = b.if_(
        b.bin(BinOp::Lt, b.var("i"), b.loc("len")),
        b.block(
            [b.let_("c2", char_code_or_neg(b, b.var("i"), b.loc("text")))],
            b.if_(
                b.bin(BinOp::Eq, b.loc("c2"), b.int(34)),
                on_quote_char,
                b.assign_e("i", b.add_i(b.var("i"), b.int(1))),
            ),
        ),
        b.break_("$sqq", b.unit()),
    );
    b.block(
        [
            b.let_("start", b.var("i")),
            b.assign("i", b.add_i(b.var("i"), b.int(1))),
            Stmt::Expr(b.loop_ctrl("$sqq", q_step)),
            b.assign(
                "out",
                cat(
                    b,
                    b.var("out"),
                    b.app3(
                        rt(b, "String.Slice"),
                        b.loc("start"),
                        b.var("i"),
                        b.loc("text"),
                    ),
                ),
            ),
        ],
        b.unit(),
    )
}

fn sql_renumber_dollar_branch(b: &ExprBuilder) -> Expr {
    let mul10 = b.bin(BinOp::Arith(Arith::Mul, Num::Int), b.var("num"), b.int(10));
    let digit_add = b.add_i(mul10, b.sub_i(b.loc("d"), b.int(48)));
    let mark = b.if_(
        b.bin(BinOp::Eq, b.loc("ch"), b.int(63)),
        str_lit(b, "?"),
        str_lit(b, "$"),
    );
    let d_step = b.if_(
        b.bin(BinOp::Lt, b.var("i"), b.loc("len")),
        b.block(
            [b.let_("d", char_code_or_neg(b, b.var("i"), b.loc("text")))],
            b.if_(
                is_ascii_digit(b, b.loc("d")),
                b.block(
                    [
                        b.assign("num", digit_add),
                        b.assign("i", b.add_i(b.var("i"), b.int(1))),
                    ],
                    b.unit(),
                ),
                b.break_("$sqd", b.unit()),
            ),
        ),
        b.break_("$sqd", b.unit()),
    );
    let dollar_digits = b.block(
        [
            b.assign("i", b.add_i(b.var("i"), b.int(1))),
            b.var_decl("num", b.int(0)),
            Stmt::Expr(b.loop_ctrl("$sqd", d_step)),
            b.assign(
                "out",
                cat(
                    b,
                    b.var("out"),
                    b.app2(b.loc("slot"), b.loc("mark"), b.var("num")),
                ),
            ),
        ],
        b.unit(),
    );
    let literal_dollar = b.block(
        [
            b.assign("out", cat(b, b.var("out"), b.loc("mark"))),
            b.assign("i", b.add_i(b.var("i"), b.int(1))),
        ],
        b.unit(),
    );
    b.block(
        [
            b.let_("mark", mark),
            b.let_(
                "d0",
                char_code_or_neg(b, b.add_i(b.var("i"), b.int(1)), b.loc("text")),
            ),
        ],
        b.if_(
            is_ascii_digit(b, b.loc("d0")),
            dollar_digits,
            literal_dollar,
        ),
    )
}

pub(super) fn sql_renumber_helper(b: &ExprBuilder) -> Expr {
    let plain_branch = b.block(
        [
            b.assign(
                "out",
                cat(
                    b,
                    b.var("out"),
                    b.app3(
                        rt(b, "String.Slice"),
                        b.var("i"),
                        b.add_i(b.var("i"), b.int(1)),
                        b.loc("text"),
                    ),
                ),
            ),
            b.assign("i", b.add_i(b.var("i"), b.int(1))),
        ],
        b.unit(),
    );
    let is_marker = b.bin(
        BinOp::Or,
        b.bin(BinOp::Eq, b.loc("ch"), b.int(36)),
        b.bin(BinOp::Eq, b.loc("ch"), b.int(63)),
    );
    let main_step = b.block(
        [b.let_("ch", char_code_or_neg(b, b.var("i"), b.loc("text")))],
        b.if_(
            b.bin(BinOp::Eq, b.loc("ch"), b.int(34)),
            sql_renumber_quote_branch(b),
            b.if_(is_marker, sql_renumber_dollar_branch(b), plain_branch),
        ),
    );
    let body = b.block(
        [
            b.let_("len", b.app(rt(b, "String.Length"), b.loc("text"))),
            b.var_decl("i", b.int(0)),
            b.var_decl("out", str_lit(b, "")),
            Stmt::Expr(b.while_(b.bin(BinOp::Lt, b.var("i"), b.loc("len")), main_step)),
        ],
        b.var("out"),
    );
    b.lam(&["text", "slot"], body)
}

pub(super) fn sql_shift_param_helper(b: &ExprBuilder) -> Expr {
    let kv_pat = b.tup_pat(&["k", "v"]);
    let updated_pair = b.if_(
        b.bin(BinOp::Eq, b.loc("k"), str_lit(b, "table")),
        b.yield_(b.tuple([b.loc("k"), b.add_i(b.loc("t"), b.loc("shift"))])),
        b.yield_(b.tuple([b.loc("k"), b.loc("v")])),
    );
    let rebuilt = b.app(
        rt(b, "Schema.RecordFromEntries"),
        b.gen_strict(b.each(
            "pair",
            b.loc("ents"),
            b.match_(b.loc("pair"), [arm(kv_pat, updated_pair)]),
        )),
    );
    let on_table = b.match_(
        b.app(rt(b, "Schema.RecordEntries"), b.loc("q")),
        [arm(b.some_pat("ents"), rebuilt), arm(Pat::Wild, b.loc("q"))],
    );
    b.lam(
        &["shift", "q"],
        b.match_(
            b.app2(
                rt(b, "Schema.RecordLookup"),
                b.loc("q"),
                str_lit(b, "table"),
            ),
            [arm(b.some_pat("t"), on_table), arm(Pat::Wild, b.loc("q"))],
        ),
    )
}

fn is_template_param(b: &ExprBuilder, p: Expr) -> Expr {
    let lookup = b.app2(rt(b, "Schema.RecordLookup"), p, str_lit(b, "sql_kind"));
    b.match_(
        lookup,
        [
            arm(
                b.some_pat("sk"),
                b.bin(BinOp::Eq, b.loc("sk"), str_lit(b, "template")),
            ),
            arm(Pat::Wild, b.bool_(false)),
        ],
    )
}

fn sql_splice_sub_branch(b: &ExprBuilder) -> Expr {
    let shifted = b.gen_strict(b.each(
        "q",
        b.field(b.loc("sub"), "params"),
        b.yield_(b.app2(rt(b, "Helper.sql_shift_param"), b.loc("shift"), b.loc("q"))),
    ));
    let sub_slot = b.lam(
        &["mark", "n"],
        cat(
            b,
            b.loc("mark"),
            b.app(rt(b, "Show"), b.add_i(b.loc("base"), b.loc("n"))),
        ),
    );
    let sub_text = b.app2(
        rt(b, "Helper.sql_renumber"),
        b.field(b.loc("sub"), "text"),
        sub_slot,
    );
    b.block(
        [
            b.let_("sub", b.field(b.loc("p"), "value")),
            b.let_(
                "base",
                b.app(b.global("List.Core", "length"), b.var("params")),
            ),
            b.let_(
                "shift",
                b.app(b.global("List.Core", "length"), b.var("tables")),
            ),
            b.assign(
                "tables",
                b.app2(
                    b.global("List.Core", "append"),
                    b.var("tables"),
                    b.field(b.loc("sub"), "tables"),
                ),
            ),
            b.assign(
                "params",
                b.app2(b.global("List.Core", "append"), b.var("params"), shifted),
            ),
            b.assign(
                "texts",
                b.app2(
                    b.global("List.Core", "append"),
                    b.var("texts"),
                    b.list([record(b, vec![("raw", b.bool_(true)), ("text", sub_text)])]),
                ),
            ),
        ],
        b.unit(),
    )
}

fn sql_splice_plain_branch(b: &ExprBuilder) -> Expr {
    b.block(
        [
            b.assign(
                "params",
                b.app2(
                    b.global("List.Core", "append"),
                    b.var("params"),
                    b.list([b.loc("p")]),
                ),
            ),
            b.let_(
                "idx",
                b.app(b.global("List.Core", "length"), b.var("params")),
            ),
            b.assign(
                "texts",
                b.app2(
                    b.global("List.Core", "append"),
                    b.var("texts"),
                    b.list([record(
                        b,
                        vec![
                            ("raw", b.bool_(false)),
                            ("text", b.app(rt(b, "Show"), b.loc("idx"))),
                        ],
                    )]),
                ),
            ),
        ],
        b.unit(),
    )
}

pub(super) fn sql_template_splice(b: &ExprBuilder) -> Expr {
    let check_each = b.each(
        "p0",
        b.field(b.loc("tpl"), "params"),
        b.if_(
            is_template_param(b, b.loc("p0")),
            b.assign_e("has_sub", b.bool_(true)),
            b.unit(),
        ),
    );
    let outer_slot = b.lam(
        &["mark", "n"],
        b.match_(
            b.app2(
                b.global("List.Core", "at"),
                b.sub_i(b.loc("n"), b.int(1)),
                b.var("texts"),
            ),
            [
                arm(
                    b.some_pat("entry"),
                    b.if_(
                        b.field(b.loc("entry"), "raw"),
                        b.field(b.loc("entry"), "text"),
                        cat(b, b.loc("mark"), b.field(b.loc("entry"), "text")),
                    ),
                ),
                arm(
                    Pat::Wild,
                    cat(b, b.loc("mark"), b.app(rt(b, "Show"), b.loc("n"))),
                ),
            ],
        ),
    );
    let final_text = b.app2(
        rt(b, "Helper.sql_renumber"),
        b.field(b.loc("tpl"), "text"),
        outer_slot,
    );
    let spliced = b.block(
        [
            b.var_decl("tables", b.field(b.loc("tpl"), "tables")),
            b.var_decl("params", b.list([])),
            b.var_decl("texts", b.list([])),
            Stmt::Expr(b.each(
                "p",
                b.field(b.loc("tpl"), "params"),
                b.if_(
                    is_template_param(b, b.loc("p")),
                    sql_splice_sub_branch(b),
                    sql_splice_plain_branch(b),
                ),
            )),
            b.let_("new_text", final_text),
        ],
        record(
            b,
            vec![
                ("text", b.loc("new_text")),
                ("tables", b.var("tables")),
                ("params", b.var("params")),
                ("columns", b.field(b.loc("tpl"), "columns")),
            ],
        ),
    );
    let body = b.block(
        [
            b.var_decl("has_sub", b.bool_(false)),
            Stmt::Expr(check_each),
        ],
        b.if_(b.var("has_sub"), spliced, b.loc("tpl")),
    );
    b.lam(&["tpl"], body)
}
