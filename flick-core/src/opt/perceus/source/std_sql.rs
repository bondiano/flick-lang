//! Audited pure `flick:sql` query/template/raw-SQL builders (`Sql`, `Sql.Derive`).

use flick_ir::{BinOp, Foreign, ForeignMode};

use super::expr_builder::{ExprBuilder, arm};
use super::lazy_scope::has_standard_shape;
use super::std_codec::REFUSE_FALLIBLE;
use super::std_schema_rt::{cat, extra_con, make_codec, meta_con, rt, str_lit};
use super::std_sql_splice::{sql_renumber_helper, sql_shift_param_helper, sql_template_splice};
use super::std_sql_sqlite::{sqlite_expr, sqlite_helper_expr};
use super::{Code, Env, Expr, ExprKind, Local, Lower, LowerError, Span, Stmt};

impl Lower<'_> {
    pub(super) fn std_sql_foreign(
        &mut self,
        value: &Foreign,
        span: Span,
        block: &mut Code,
    ) -> Option<Result<Local, LowerError>> {
        if value.binding.from() != Some("flick:sql")
            || value.mode != ForeignMode::Pure
            || value.dicts != 0
        {
            return None;
        }
        let bind = value.binding.export_name().unwrap_or("");
        let stages = value.stages.len();
        let b = ExprBuilder::new(span, "$sql");

        // `Sql.identifier` uses `nullable` result adaptation (`String -> Option Identifier`).
        if bind == "sqlIdentifier"
            && stages == 1
            && value.catch.is_none()
            && value.adapter.words.is_empty()
            && value.adapter.optional.is_empty()
            && value.adapter.owned.is_empty()
            && value.adapter.result.nullable
        {
            let expr = sql_identifier(&b);
            return Some(self.expr(&expr, &Env::new(), block));
        }

        if !has_standard_shape(value) {
            return None;
        }
        let expr = sql_template_expr(&b, bind, stages)?;
        Some(self.expr(&expr, &Env::new(), block))
    }
}

pub(super) fn sql_helper_expr(name: &str, span: Span) -> Option<Expr> {
    let b = ExprBuilder::new(span, "$sqh");
    match name {
        "sql_renumber" => Some(sql_renumber_helper(&b)),
        "sql_shift_param" => Some(sql_shift_param_helper(&b)),
        _ => sqlite_helper_expr(name, &b),
    }
}

pub(super) fn record(b: &ExprBuilder, fields: Vec<(&str, Expr)>) -> Expr {
    b.at(ExprKind::Record(
        fields.into_iter().map(|(k, v)| (k.into(), v)).collect(),
    ))
}

fn sql_template_expr(b: &ExprBuilder, bind: &str, stages: usize) -> Option<Expr> {
    match (bind, stages) {
        ("sqlTable", 1) => Some(b.lam(&["t"], b.loc("t"))),
        ("sqlColumn", 4) => Some(b.lam(
            &["name", "kind", "nullable", "codec"],
            record(
                b,
                vec![
                    ("name", b.loc("name")),
                    ("kind", b.loc("kind")),
                    ("nullable", b.loc("nullable")),
                    ("codec", b.loc("codec")),
                ],
            ),
        )),
        ("sqlCodec", 2) => Some(sql_codec(b)),
        ("sqlBind", 2) => Some(b.lam(
            &["template", "values"],
            record(
                b,
                vec![
                    ("_tag", str_lit(b, "Typed")),
                    ("template", b.loc("template")),
                    ("values", b.loc("values")),
                ],
            ),
        )),
        ("sqlText", 1) => Some(b.lam(
            &["q"],
            b.if_(
                b.bin(BinOp::Eq, b.field(b.loc("q"), "_tag"), str_lit(b, "Typed")),
                b.field(b.field(b.loc("q"), "template"), "text"),
                b.field(b.loc("q"), "text"),
            ),
        )),
        ("sqlTemplateText", 1) => Some(b.lam(&["t"], b.field(b.loc("t"), "text"))),
        ("sqlParameterCount", 1) => Some(b.lam(
            &["q"],
            b.if_(
                b.bin(BinOp::Eq, b.field(b.loc("q"), "_tag"), str_lit(b, "Typed")),
                b.app(
                    b.global("List.Core", "length"),
                    b.field(b.field(b.loc("q"), "template"), "params"),
                ),
                b.app(
                    b.global("List.Core", "length"),
                    b.field(b.loc("q"), "values"),
                ),
            ),
        )),
        ("sqlRawText", 1) => Some(b.lam(
            &["text"],
            record(
                b,
                vec![("_tag", str_lit(b, "Text")), ("text", b.loc("text"))],
            ),
        )),
        ("sqlRawIdent", 1) => Some(b.lam(
            &["name"],
            record(
                b,
                vec![
                    ("_tag", str_lit(b, "Text")),
                    (
                        "text",
                        cat(
                            b,
                            str_lit(b, "\""),
                            cat(
                                b,
                                b.app3(
                                    rt(b, "String.ReplaceAll"),
                                    str_lit(b, "\""),
                                    str_lit(b, "\"\""),
                                    b.loc("name"),
                                ),
                                str_lit(b, "\""),
                            ),
                        ),
                    ),
                ],
            ),
        )),
        ("sqlRawParam", 2) => Some(b.lam(
            &["codec", "value"],
            record(
                b,
                vec![
                    ("_tag", str_lit(b, "Param")),
                    ("codec", b.loc("codec")),
                    ("value", b.loc("value")),
                ],
            ),
        )),
        ("sqlRawQuery", 2) => Some(sql_raw_query(b)),
        ("sqlTemplate", 1) => Some(sql_template_splice(b)),
        _ => sqlite_expr(b, bind, stages),
    }
}

fn sql_codec(b: &ExprBuilder) -> Expr {
    let dec_body = b.match_(
        b.app(b.loc("dec"), b.loc("in")),
        [
            arm(b.ok_pat("w"), b.ok(b.loc("w"))),
            arm(
                b.err_pat("e"),
                b.err(b.app(rt(b, "Schema.JoinErrorMessages"), b.loc("e"))),
            ),
        ],
    );
    let dec_fn = b.lam(&["in"], dec_body);
    let enc_fn = b.lam(&["v"], b.ok(b.app(b.loc("enc"), b.loc("v"))));
    let acc_fn = b.lam(&["_"], b.bool_(true));
    let meta = meta_con(b, "$Refused", vec![str_lit(b, REFUSE_FALLIBLE)]);
    let extra = extra_con(b, "$None", vec![]);
    b.lam(
        &["dec", "enc"],
        make_codec(b, dec_fn, enc_fn, acc_fn, meta, extra),
    )
}

fn sql_identifier(b: &ExprBuilder) -> Expr {
    let is_upper = b.bin(
        BinOp::And,
        b.bin(BinOp::Ge, b.loc("c"), b.int(65)),
        b.bin(BinOp::Le, b.loc("c"), b.int(90)),
    );
    let is_lower = b.bin(
        BinOp::And,
        b.bin(BinOp::Ge, b.loc("c"), b.int(97)),
        b.bin(BinOp::Le, b.loc("c"), b.int(122)),
    );
    let is_under = b.bin(BinOp::Eq, b.loc("c"), b.int(95));
    let is_alpha = b.bin(BinOp::Or, b.bin(BinOp::Or, is_upper, is_lower), is_under);
    let is_digit = b.bin(
        BinOp::And,
        b.bin(BinOp::Ge, b.loc("c"), b.int(48)),
        b.bin(BinOp::Le, b.loc("c"), b.int(57)),
    );
    let check_first = b.block(
        [
            b.assign("first", b.bool_(false)),
            Stmt::Expr(b.if_(is_alpha.clone(), b.unit(), b.assign_e("ok", b.bool_(false)))),
        ],
        b.unit(),
    );
    let check_rest = b.if_(
        b.bin(BinOp::Or, is_alpha, is_digit),
        b.unit(),
        b.assign_e("ok", b.bool_(false)),
    );
    let step = b.if_(b.var("first"), check_first, check_rest);
    let check_bytes = b.block(
        [
            b.var_decl("ok", b.bool_(true)),
            b.var_decl("first", b.bool_(true)),
            Stmt::Expr(b.each("c", b.loc("bs"), step)),
        ],
        b.if_(b.var("ok"), b.some(b.loc("name")), b.none()),
    );
    let len_ok = b.bin(
        BinOp::And,
        b.bin(BinOp::Ge, b.loc("n"), b.int(1)),
        b.bin(BinOp::Le, b.loc("n"), b.int(63)),
    );
    let encoded = b.app(rt(b, "Bytes.EncodeUtf8"), b.loc("name"));
    let bs = b.app(rt(b, "Bytes.ToList"), encoded);
    let body = b.block(
        [
            b.let_("bs", bs),
            b.let_("n", b.app(b.global("List.Core", "length"), b.loc("bs"))),
        ],
        b.if_(len_ok, check_bytes, b.none()),
    );
    b.lam(&["name"], body)
}

fn sql_raw_query(b: &ExprBuilder) -> Expr {
    let on_text = b.assign_e(
        "text",
        cat(b, b.var("text"), b.field(b.loc("piece"), "text")),
    );
    let on_param = b.block(
        [
            b.assign("count", b.add_i(b.var("count"), b.int(1))),
            b.assign(
                "text",
                cat(
                    b,
                    b.var("text"),
                    cat(b, str_lit(b, "$"), b.app(rt(b, "Show"), b.var("count"))),
                ),
            ),
        ],
        b.yield_(b.loc("piece")),
    );
    let is_text = b.bin(
        BinOp::Eq,
        b.field(b.loc("piece"), "_tag"),
        str_lit(b, "Text"),
    );
    let values = b.gen_strict(b.each("piece", b.loc("pieces"), b.if_(is_text, on_text, on_param)));
    let result = record(
        b,
        vec![
            ("_tag", str_lit(b, "Raw")),
            ("text", b.var("text")),
            ("values", b.loc("values")),
            ("decoder", b.loc("decoder")),
        ],
    );
    b.lam(
        &["pieces", "decoder"],
        b.block(
            [
                b.var_decl("text", str_lit(b, "")),
                b.var_decl("count", b.int(0)),
                b.let_("values", values),
            ],
            result,
        ),
    )
}
