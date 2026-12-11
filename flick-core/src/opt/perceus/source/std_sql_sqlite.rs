//! `Vm.Sqlite.typed_params` and `typed_rows` (`flick:sql` `sqliteParams`,
//! `sqliteRows`): the placeholders of a typed SQLite query as
//! `Vm.Sqlite.Value`s, and the rows SQLite returned as records of its
//! results. A value crosses as its column's codec and then its kind say:
//! `integer` (`Int64`), `int` (`Int`), `real`, `text`, `blob` and `bool`,
//! stored as the integers 0 and 1. What does not fit is a record of the
//! parameter or column and why, which `Vm.Sqlite` fails with as
//! `Sql.EncodeError` or `Sql.DecodeError`.

use flick_ir::{BinOp, Lit};

use super::expr_builder::{ExprBuilder, arm};
use super::std_schema_rt::{cat, con_app, rt, str_lit};
use super::{Expr, ExprKind, Pat, Stmt};

/// The lowering of the binding `bind` of `stages` arguments.
pub(super) fn sqlite_expr(b: &ExprBuilder, bind: &str, stages: usize) -> Option<Expr> {
    match (bind, stages) {
        ("sqliteParams", 1) => Some(params(b)),
        ("sqliteRows", 2) => Some(rows(b)),
        _ => None,
    }
}

/// The helpers the lowering calls, once each per program.
pub(super) fn sqlite_helper_expr(name: &str, b: &ExprBuilder) -> Option<Expr> {
    match name {
        "sqlite_column" => Some(column(b)),
        "sqlite_encode" => Some(encode(b)),
        "sqlite_decode" => Some(decode(b)),
        "sqlite_schema_error" => Some(schema_error_message(b)),
        _ => None,
    }
}

fn record(b: &ExprBuilder, fields: Vec<(&str, Expr)>) -> Expr {
    b.at(ExprKind::Record(
        fields.into_iter().map(|(k, v)| (k.into(), v)).collect(),
    ))
}

fn eq(b: &ExprBuilder, l: Expr, r: Expr) -> Expr {
    b.bin(BinOp::Eq, l, r)
}

fn value_con(b: &ExprBuilder, name: &str, args: Vec<Expr>) -> Expr {
    con_app(b, "Vm.Sqlite", "Value", name, args)
}

fn value_pat(b: &ExprBuilder, name: &str, bind: Option<&str>) -> Pat {
    let args = bind.map_or_default(|v| vec![Pat::Bind(b.name(v))]);
    Pat::Con(
        ExprBuilder::con("Vm.Sqlite", "Value", name, args.len()),
        args,
    )
}

fn int64(b: &ExprBuilder, n: i64) -> Expr {
    b.at(ExprKind::Lit(Lit::Int64(n)))
}

fn lookup(b: &ExprBuilder, record: Expr, label: &str) -> Expr {
    b.app2(rt(b, "Schema.RecordLookup"), record, str_lit(b, label))
}

/// `match o with Some x -> some | _ -> none`.
fn or_else(b: &ExprBuilder, o: Expr, x: &str, some: Expr, none: Expr) -> Expr {
    b.match_(o, [arm(b.some_pat(x), some), arm(Pat::Wild, none)])
}

/// `fun tpl v -> (kind, codec)`: the kind of the placeholder or result `v`
/// and, when a column with a codec decides it, `Some` of that codec.
fn column(b: &ExprBuilder) -> Expr {
    let table = b.app2(
        rt(b, "Helper.list_at"),
        b.loc("t"),
        b.field(b.loc("tpl"), "tables"),
    );
    let named = b.gen_strict(b.each(
        "c",
        b.field(b.loc("table"), "columns"),
        b.if_(
            eq(
                b,
                b.field(b.loc("c"), "name"),
                b.field(b.loc("v"), "column"),
            ),
            b.yield_(b.loc("c")),
            b.unit(),
        ),
    ));
    let found = b.app2(b.global("List.Core", "get"), b.int(0), named);
    let via = or_else(
        b,
        lookup(b, b.loc("v"), "via"),
        "w",
        b.loc("w"),
        b.bool_(false),
    );
    let of_column = b.tuple([
        b.field(b.loc("col"), "kind"),
        b.if_(via, b.some(b.field(b.loc("col"), "codec")), b.none()),
    ]);
    let in_table = b.block(
        [b.let_("table", table)],
        or_else(
            b,
            found,
            "col",
            of_column,
            b.tuple([str_lit(b, "text"), b.none()]),
        ),
    );
    let kind = or_else(
        b,
        lookup(b, b.loc("v"), "sql_kind"),
        "k",
        b.loc("k"),
        str_lit(b, "text"),
    );
    b.lam(
        &["tpl", "v"],
        or_else(
            b,
            lookup(b, b.loc("v"), "table"),
            "t",
            in_table,
            b.tuple([kind, b.none()]),
        ),
    )
}

/// `fun kind x -> value`: `x`, of the Flick type of `kind`, as SQLite takes it.
fn encode(b: &ExprBuilder) -> Expr {
    let is = |k: &str| eq(b, b.loc("kind"), str_lit(b, k));
    let integer = |x: Expr| value_con(b, "Integer", vec![x]);
    let boolean = b.if_(b.loc("x"), int64(b, 1), int64(b, 0));
    let body = b.if_(
        is("integer"),
        integer(b.loc("x")),
        b.if_(
            is("int"),
            integer(b.app(rt(b, "FixedWidth.ToInt64"), b.loc("x"))),
            b.if_(
                is("real"),
                value_con(b, "Real", vec![b.loc("x")]),
                b.if_(
                    is("bool"),
                    integer(boolean),
                    b.if_(
                        is("blob"),
                        value_con(b, "Blob", vec![b.loc("x")]),
                        value_con(b, "Text", vec![b.loc("x")]),
                    ),
                ),
            ),
        ),
    );
    b.lam(&["kind", "x"], body)
}

/// The storage class a value of `kind` is stored in, for messages.
fn class(b: &ExprBuilder) -> Expr {
    let is = |k: &str| eq(b, b.loc("kind"), str_lit(b, k));
    b.if_(
        is("real"),
        str_lit(b, "REAL"),
        b.if_(
            is("text"),
            str_lit(b, "TEXT"),
            b.if_(is("blob"), str_lit(b, "BLOB"), str_lit(b, "INTEGER")),
        ),
    )
}

/// `fun kind v -> Result String x`: the value `v` SQLite returned, not
/// `Null`, as the Flick type of `kind`; else why not.
fn decode(b: &ExprBuilder) -> Expr {
    let is = |k: &str| eq(b, b.loc("kind"), str_lit(b, k));
    let wrong = |got: &str| {
        b.err(b.bin(
            BinOp::Concat,
            b.bin(BinOp::Concat, str_lit(b, "expected "), b.loc("class")),
            str_lit(b, &format!(", got {got}")),
        ))
    };
    let narrow = b.app(rt(b, "FixedWidth.ToInt32"), b.loc("n"));
    let int = b.block(
        [b.let_("i", narrow)],
        b.if_(
            eq(
                b,
                b.app(rt(b, "FixedWidth.ToInt64"), b.loc("i")),
                b.loc("n"),
            ),
            b.ok(b.loc("i")),
            b.err(str_lit(b, "an INTEGER out of the range of `Int`")),
        ),
    );
    let boolean = b.if_(
        eq(b, b.loc("n"), int64(b, 0)),
        b.ok(b.bool_(false)),
        b.if_(
            eq(b, b.loc("n"), int64(b, 1)),
            b.ok(b.bool_(true)),
            b.err(str_lit(b, "expected the INTEGER 0 or 1 of a boolean")),
        ),
    );
    let integer = b.if_(
        is("integer"),
        b.ok(b.loc("n")),
        b.if_(
            is("int"),
            int,
            b.if_(
                is("bool"),
                boolean,
                // a REAL affinity column hands back integers too
                b.if_(
                    is("real"),
                    b.ok(b.app(rt(b, "FixedWidth.ToFloat64"), b.loc("n"))),
                    wrong("INTEGER"),
                ),
            ),
        ),
    );
    let only = |k: &str, got: &str, x: &str| b.if_(is(k), b.ok(b.loc(x)), wrong(got));
    let body = b.block(
        [b.let_("class", class(b))],
        b.match_(
            b.loc("v"),
            [
                arm(value_pat(b, "Integer", Some("n")), integer),
                arm(value_pat(b, "Real", Some("x")), only("real", "REAL", "x")),
                arm(value_pat(b, "Text", Some("s")), only("text", "TEXT", "s")),
                arm(value_pat(b, "Blob", Some("y")), only("blob", "BLOB", "y")),
                arm(Pat::Wild, b.err(str_lit(b, "unexpected NULL"))),
            ],
        ),
    );
    b.lam(&["kind", "v"], body)
}

/// `{ parameter; message }`, or `{ column; message }`.
fn failure(b: &ExprBuilder, label: &str, name: Expr, message: Expr) -> Expr {
    record(b, vec![(label, name), ("message", message)])
}

/// `fun err -> String`: formats a `SchemaError`'s issues as `path: message`
/// joined with `"; "`, matching the PostgreSQL runtimes.
fn schema_error_message(b: &ExprBuilder) -> Expr {
    let se_con = ExprBuilder::con("Prelude", "SchemaError", "SchemaError", 1);
    let shown_path = b.if_(
        eq(b, b.loc("path"), str_lit(b, "")),
        str_lit(b, "(root)"),
        b.loc("path"),
    );
    let line = cat(
        b,
        shown_path,
        cat(b, str_lit(b, ": "), b.field(b.loc("issue"), "message")),
    );
    let step = b.block(
        [
            b.let_("path", b.field(b.loc("issue"), "path")),
            b.let_("line", line),
            b.assign(
                "out",
                b.if_(
                    eq(b, b.var("out"), str_lit(b, "")),
                    b.loc("line"),
                    cat(b, b.var("out"), cat(b, str_lit(b, "; "), b.loc("line"))),
                ),
            ),
        ],
        b.unit(),
    );
    let format_issues = b.block(
        [
            b.var_decl("out", str_lit(b, "")),
            Stmt::Expr(b.each("issue", b.loc("issues"), step)),
        ],
        b.if_(
            eq(b, b.var("out"), str_lit(b, "")),
            str_lit(b, "its codec refused the value"),
            b.var("out"),
        ),
    );
    b.lam(
        &["err"],
        b.match_(
            b.loc("err"),
            [
                arm(
                    Pat::Con(se_con, vec![Pat::Bind(b.name("issues"))]),
                    format_issues,
                ),
                arm(Pat::Wild, str_lit(b, "its codec refused the value")),
            ],
        ),
    )
}

/// `fun q -> Result { parameter; message } (List Value)`.
fn params(b: &ExprBuilder) -> Expr {
    // the value of a capture or literal, else the parameter of its name
    let raw = or_else(
        b,
        lookup(b, b.loc("p"), "value"),
        "v",
        b.loc("v"),
        or_else(
            b,
            b.app2(
                rt(b, "Schema.RecordLookup"),
                b.field(b.loc("q"), "values"),
                b.field(b.loc("p"), "name"),
            ),
            "g",
            b.loc("g"),
            b.unit(),
        ),
    );
    // the value `x`, through the column's codec when it has one; stops at
    // the first parameter whose codec refuses it
    let coded = |x: &str| {
        let send = |v: Expr| b.yield_(b.app2(rt(b, "Helper.sqlite_encode"), b.loc("kind"), v));
        let refused = b.block(
            [b.assign(
                "failed",
                b.some(failure(
                    b,
                    "parameter",
                    b.field(b.loc("p"), "name"),
                    b.app(rt(b, "Helper.sqlite_schema_error"), b.loc("se")),
                )),
            )],
            b.break_("$sqlp", b.unit()),
        );
        b.match_(
            b.loc("codec"),
            [
                arm(
                    b.some_pat("c"),
                    b.match_(
                        b.app(b.app(rt(b, "Helper.codec_enc"), b.loc("c")), b.loc(x)),
                        [
                            arm(b.ok_pat("w"), send(b.loc("w"))),
                            arm(b.err_pat("se"), refused),
                        ],
                    ),
                ),
                arm(Pat::Wild, send(b.loc(x))),
            ],
        )
    };
    let step = b.block(
        [
            b.let_("raw", raw),
            Stmt::let_bind(
                b.tup_pat(&["kind", "codec"]),
                b.app2(rt(b, "Helper.sqlite_column"), b.loc("tpl"), b.loc("p")),
            ),
        ],
        b.if_(
            b.field(b.loc("p"), "nullable"),
            or_else(
                b,
                b.loc("raw"),
                "y",
                coded("y"),
                b.yield_(value_con(b, "Null", vec![])),
            ),
            coded("raw"),
        ),
    );
    let values = b.gen_strict(b.for_ctrl("$sqlp", "p", b.field(b.loc("tpl"), "params"), step));
    b.lam(
        &["q"],
        b.block(
            [
                b.let_("tpl", b.field(b.loc("q"), "template")),
                b.var_decl("failed", b.none()),
                b.let_("values", values),
            ],
            or_else(
                b,
                b.var("failed"),
                "e",
                b.err(b.loc("e")),
                b.ok(b.loc("values")),
            ),
        ),
    )
}

/// Each result of the template `tpl` with its kind, its codec and its
/// index among the columns `rs` returned: `(c, kind, codec, at)`.
fn results(b: &ExprBuilder) -> Expr {
    // the index of each result among the columns SQLite returned
    let index = b.block(
        [
            b.var_decl("i", b.int(0)),
            b.var_decl("at", b.none()),
            Stmt::Expr(b.for_ctrl(
                "$sqli",
                "n",
                b.field(b.loc("rs"), "columns"),
                b.if_(
                    eq(b, b.loc("n"), b.field(b.loc("c"), "name")),
                    b.block(
                        [b.assign("at", b.some(b.var("i")))],
                        b.break_("$sqli", b.unit()),
                    ),
                    b.assign_e("i", b.add_i(b.var("i"), b.int(1))),
                ),
            )),
        ],
        b.var("at"),
    );
    b.gen_strict(b.each(
        "c",
        b.field(b.loc("tpl"), "columns"),
        b.block(
            [Stmt::let_bind(
                b.tup_pat(&["kind", "codec"]),
                b.app2(rt(b, "Helper.sqlite_column"), b.loc("tpl"), b.loc("c")),
            )],
            b.yield_(b.tuple([b.loc("c"), b.loc("kind"), b.loc("codec"), index])),
        ),
    ))
}

/// The entry `(label, value)` of `result` in the row `row`, or breaking
/// `"$sqlc"` once `failed` says why the first broken value does not fit.
fn field(b: &ExprBuilder) -> Expr {
    let fail = |message: Expr| {
        b.block(
            [b.assign(
                "failed",
                b.some(failure(b, "column", b.field(b.loc("c"), "name"), message)),
            )],
            b.break_("$sqlc", b.unit()),
        )
    };
    let wrapped = b.if_(
        b.field(b.loc("c"), "nullable"),
        b.some(b.loc("d")),
        b.loc("d"),
    );
    let kept = b.yield_(b.tuple([b.field(b.loc("c"), "name"), wrapped]));
    let coded = b.match_(
        b.loc("codec"),
        [
            arm(
                b.some_pat("k"),
                b.match_(
                    b.app(b.app(rt(b, "Helper.codec_dec"), b.loc("k")), b.loc("base")),
                    [
                        arm(b.ok_pat("d"), kept.clone()),
                        arm(
                            b.err_pat("se"),
                            fail(b.app(rt(b, "Helper.sqlite_schema_error"), b.loc("se"))),
                        ),
                    ],
                ),
            ),
            arm(Pat::Wild, b.block([b.let_("d", b.loc("base"))], kept)),
        ],
    );
    let present = b.match_(
        b.app2(rt(b, "Helper.sqlite_decode"), b.loc("kind"), b.loc("v")),
        [
            arm(b.ok_pat("base"), coded),
            arm(b.err_pat("why"), fail(b.loc("why"))),
        ],
    );
    let cell = b.match_(
        b.loc("v"),
        [
            arm(
                value_pat(b, "Null", None),
                b.if_(
                    b.field(b.loc("c"), "nullable"),
                    b.yield_(b.tuple([b.field(b.loc("c"), "name"), b.none()])),
                    fail(str_lit(b, "unexpected NULL")),
                ),
            ),
            arm(Pat::Wild, present),
        ],
    );
    b.match_(
        b.loc("result"),
        [arm(
            b.tup_pat(&["c", "kind", "codec", "at"]),
            or_else(
                b,
                b.loc("at"),
                "j",
                or_else(
                    b,
                    b.app2(b.global("List.Core", "get"), b.loc("j"), b.loc("row")),
                    "v",
                    cell,
                    fail(str_lit(b, "the row has no such column")),
                ),
                fail(str_lit(b, "the statement returns no such column")),
            ),
        )],
    )
}

/// `fun q rs -> Result { column; message } (List r)`: each row of `rs` a
/// record of the results of `q`, each read from the column of its name,
/// stopping at the first column of the first row that does not fit.
fn rows(b: &ExprBuilder) -> Expr {
    let entries = b.gen_strict(b.for_ctrl("$sqlc", "result", b.loc("results"), field(b)));
    let row_step = b.block(
        [b.let_("entries", entries)],
        or_else(
            b,
            b.var("failed"),
            "_err",
            b.break_("$sqlr", b.unit()),
            b.yield_(b.app(rt(b, "Schema.RecordFromEntries"), b.loc("entries"))),
        ),
    );
    let decoded = b.gen_strict(b.for_ctrl("$sqlr", "row", b.field(b.loc("rs"), "rows"), row_step));
    b.lam(
        &["q", "rs"],
        b.block(
            [
                b.let_("tpl", b.field(b.loc("q"), "template")),
                b.var_decl("failed", b.none()),
                b.let_("results", results(b)),
                b.let_("decoded", decoded),
            ],
            or_else(
                b,
                b.var("failed"),
                "e",
                b.err(b.loc("e")),
                b.ok(b.loc("decoded")),
            ),
        ),
    )
}
