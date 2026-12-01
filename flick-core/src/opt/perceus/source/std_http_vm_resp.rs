//! Native Rust VM lowering for `Http.ServerResponse` and `Http.Headers`.

use flick_ir::BinOp;

use super::expr_builder::{ExprBuilder, arm};
use super::std_http_vm::{overlay, rec};
use super::std_schema_rt::{pair_pat, rt, str_lit};
use super::{Expr, Pat, Stmt};

pub(super) fn make_response(
    b: &ExprBuilder,
    opts: Expr,
    default_status: i32,
    default_ct: Expr,
    body_kind: i32,
    body_text: Expr,
    body_bytes: Expr,
) -> Expr {
    b.block(
        vec![
            b.let_(
                "st",
                b.match_(
                    b.field(opts.clone(), "status"),
                    vec![
                        arm(b.some_pat("s"), b.loc("s")),
                        arm(Pat::Wild, b.int(default_status)),
                    ],
                ),
            ),
            b.let_(
                "hdrs",
                b.match_(
                    b.field(opts.clone(), "headers"),
                    vec![
                        arm(b.some_pat("h"), normalize_headers_expr(b, b.loc("h"))),
                        arm(Pat::Wild, b.list(Vec::new())),
                    ],
                ),
            ),
            b.let_(
                "ct",
                b.match_(
                    b.field(opts.clone(), "contentType"),
                    vec![
                        arm(b.some_pat("c"), b.some(b.loc("c"))),
                        arm(Pat::Wild, default_ct),
                    ],
                ),
            ),
        ],
        rec(
            b,
            vec![
                ("bodyBytes", body_bytes),
                ("bodyKind", b.int(body_kind)),
                ("bodyText", body_text),
                ("contentType", b.loc("ct")),
                ("headers", b.loc("hdrs")),
                ("omitBody", b.bool_(false)),
                ("status", b.loc("st")),
                ("statusText", b.field(opts, "statusText")),
            ],
        ),
    )
}

pub(super) fn response_foreign(b: &ExprBuilder, bind: &str, stages: usize) -> Option<Expr> {
    if let Some(expr) = response_constructor_foreign(b, bind, stages) {
        return Some(expr);
    }
    response_transform_foreign(b, bind, stages)
}

fn response_constructor_foreign(b: &ExprBuilder, bind: &str, stages: usize) -> Option<Expr> {
    Some(match (bind, stages) {
        ("flickEmpty", 1) => b.lam(
            &["opts"],
            make_response(
                b,
                b.loc("opts"),
                204,
                b.none(),
                0,
                str_lit(b, ""),
                b.list(Vec::new()),
            ),
        ),
        ("flickRedirect", 2) => b.lam(
            &["loc_url", "opts"],
            b.block(
                vec![b.let_(
                    "base",
                    make_response(
                        b,
                        b.loc("opts"),
                        302,
                        b.none(),
                        0,
                        str_lit(b, ""),
                        b.list(Vec::new()),
                    ),
                )],
                set_header_on_resp(b, str_lit(b, "location"), b.loc("loc_url"), b.loc("base")),
            ),
        ),
        ("flickUint8Array", 2) => b.lam(
            &["bytes", "opts"],
            make_response(
                b,
                b.loc("opts"),
                200,
                b.some(str_lit(b, "application/octet-stream")),
                2,
                str_lit(b, ""),
                b.loc("bytes"),
            ),
        ),
        ("flickText", 2) => b.lam(
            &["txt", "opts"],
            make_response(
                b,
                b.loc("opts"),
                200,
                b.some(str_lit(b, "text/plain; charset=utf-8")),
                1,
                b.loc("txt"),
                b.list(Vec::new()),
            ),
        ),
        ("html", 1) => b.lam(
            &["markup"],
            rec(
                b,
                vec![
                    ("bodyBytes", b.list(Vec::new())),
                    ("bodyKind", b.int(1)),
                    ("bodyText", b.loc("markup")),
                    (
                        "contentType",
                        b.some(str_lit(b, "text/html; charset=utf-8")),
                    ),
                    ("headers", b.list(Vec::new())),
                    ("omitBody", b.bool_(false)),
                    ("status", b.int(200)),
                    ("statusText", b.none()),
                ],
            ),
        ),
        ("flickJson", 2) => b.lam(
            &["doc", "opts"],
            b.block(
                vec![b.let_("txt", b.app(rt(b, "Json.Stringify"), b.loc("doc")))],
                make_response(
                    b,
                    b.loc("opts"),
                    200,
                    b.some(str_lit(b, "application/json")),
                    1,
                    b.loc("txt"),
                    b.list(Vec::new()),
                ),
            ),
        ),
        _ => return None,
    })
}

fn response_transform_foreign(b: &ExprBuilder, bind: &str, stages: usize) -> Option<Expr> {
    Some(match (bind, stages) {
        ("flickSchemaJson", 3) => b.lam(
            &["coder", "val", "opts"],
            b.block(
                vec![
                    b.let_(
                        "doc",
                        b.app2(b.global("Codec", "encode"), b.loc("coder"), b.loc("val")),
                    ),
                    b.let_("txt", b.app(rt(b, "Json.Stringify"), b.loc("doc"))),
                ],
                make_response(
                    b,
                    b.loc("opts"),
                    200,
                    b.some(str_lit(b, "application/json")),
                    1,
                    b.loc("txt"),
                    b.list(Vec::new()),
                ),
            ),
        ),
        ("flickStatus", 1) => b.lam(&["r"], b.field(b.loc("r"), "status")),
        ("flickStatusText", 1) => b.lam(&["r"], b.field(b.loc("r"), "statusText")),
        ("flickHeaders", 1) => b.lam(&["r"], b.field(b.loc("r"), "headers")),
        ("flickCookies", 1) => b.lam(&["_r"], b.list(Vec::new())),
        ("setHeader", 3) => b.lam(
            &["k", "v", "r"],
            set_header_on_resp(b, b.loc("k"), b.loc("v"), b.loc("r")),
        ),
        ("removeHeader", 2) => b.lam(
            &["k", "r"],
            overlay(
                b,
                b.loc("r"),
                vec![(
                    "headers",
                    remove_header_expr(b, b.loc("k"), b.field(b.loc("r"), "headers")),
                )],
            ),
        ),
        ("setHeaders", 2) => b.lam(
            &["inp", "r"],
            overlay(
                b,
                b.loc("r"),
                vec![(
                    "headers",
                    merge_headers_expr(
                        b,
                        normalize_headers_expr(b, b.loc("inp")),
                        b.field(b.loc("r"), "headers"),
                    ),
                )],
            ),
        ),
        ("setStatus", 3) => b.lam(
            &["st", "st_txt", "r"],
            overlay(
                b,
                b.loc("r"),
                vec![("status", b.loc("st")), ("statusText", b.loc("st_txt"))],
            ),
        ),
        ("flickOmitsBody", 2) => b.lam(
            &["without_body", "r"],
            b.block(
                vec![b.let_("s", b.field(b.loc("r"), "status"))],
                b.if_(
                    b.loc("without_body"),
                    b.bool_(true),
                    b.if_(
                        b.bin(BinOp::Eq, b.loc("s"), b.int(204)),
                        b.bool_(true),
                        b.if_(
                            b.bin(BinOp::Eq, b.loc("s"), b.int(205)),
                            b.bool_(true),
                            b.bin(BinOp::Eq, b.loc("s"), b.int(304)),
                        ),
                    ),
                ),
            ),
        ),
        ("flickCauseResponse", 1) => cause_response_expr(b),
        _ => return None,
    })
}

fn status_from_reason_expr(b: &ExprBuilder, reason: Expr) -> Expr {
    b.match_(
        b.app(rt(b, "Schema.DeconstructAdt"), reason),
        vec![
            arm(
                b.some_pat("rdf"),
                b.match_(
                    b.loc("rdf"),
                    vec![arm(
                        pair_pat(b, "rtag", "_rfields"),
                        b.if_(
                            b.bin(
                                BinOp::Eq,
                                b.loc("rtag"),
                                str_lit(b, "Http.ServerError.ServerErrorReason.RequestParseError"),
                            ),
                            b.int(400),
                            b.if_(
                                b.bin(
                                    BinOp::Eq,
                                    b.loc("rtag"),
                                    str_lit(b, "Http.ServerError.ServerErrorReason.RouteNotFound"),
                                ),
                                b.int(404),
                                b.int(500),
                            ),
                        ),
                    )],
                ),
            ),
            arm(Pat::Wild, b.int(500)),
        ],
    )
}

fn status_from_primary_expr(b: &ExprBuilder, err_val: Expr) -> Expr {
    b.match_(
        b.app(rt(b, "Schema.DeconstructAdt"), err_val),
        vec![
            arm(
                b.some_pat("edf"),
                b.match_(
                    b.loc("edf"),
                    vec![arm(
                        pair_pat(b, "etag", "efields"),
                        b.if_(
                            b.bin(
                                BinOp::Eq,
                                b.loc("etag"),
                                str_lit(b, "Http.ServerError.HttpServerError.HttpServerError"),
                            ),
                            b.match_(
                                b.loc("efields"),
                                vec![
                                    arm(
                                        Pat::List(
                                            vec![Pat::Bind(b.name("reason"))],
                                            Some(Box::new(Pat::Wild)),
                                        ),
                                        status_from_reason_expr(b, b.loc("reason")),
                                    ),
                                    arm(Pat::Wild, b.int(500)),
                                ],
                            ),
                            b.int(500),
                        ),
                    )],
                ),
            ),
            arm(Pat::Wild, b.int(500)),
        ],
    )
}

fn cause_response_expr(b: &ExprBuilder) -> Expr {
    let status_from_primary = status_from_primary_expr(b, b.loc("err_v"));

    let status_from_inspect = b.block(
        vec![b.let_("rep", b.app(rt(b, "Async.FailureInspect"), b.loc("fail")))],
        b.if_(
            b.field(b.loc("rep"), "interrupted"),
            b.match_(
                b.field(b.loc("rep"), "defects"),
                vec![
                    arm(
                        Pat::List(vec![Pat::Wild], Some(Box::new(Pat::Wild))),
                        b.int(500),
                    ),
                    arm(Pat::Wild, b.int(503)),
                ],
            ),
            b.int(500),
        ),
    );

    b.lam(
        &["fail"],
        b.block(
            vec![b.let_(
                "code",
                b.match_(
                    b.app(b.global("Failure", "primary"), b.loc("fail")),
                    vec![
                        arm(b.some_pat("err_v"), status_from_primary),
                        arm(Pat::Wild, status_from_inspect),
                    ],
                ),
            )],
            rec(
                b,
                vec![
                    ("bodyBytes", b.list(Vec::new())),
                    ("bodyKind", b.int(0)),
                    ("bodyText", str_lit(b, "")),
                    ("contentType", b.none()),
                    ("headers", b.list(Vec::new())),
                    ("omitBody", b.bool_(false)),
                    ("status", b.loc("code")),
                    ("statusText", b.none()),
                ],
            ),
        ),
    )
}

fn lower_key(b: &ExprBuilder, k: Expr) -> Expr {
    b.app(rt(b, "String.ToLowerCase"), k)
}

fn remove_header_expr(b: &ExprBuilder, key: Expr, hdrs: Expr) -> Expr {
    b.block(
        vec![b.let_("lk", lower_key(b, key))],
        b.gen_strict(b.each(
            "pair",
            hdrs,
            b.match_(
                b.loc("pair"),
                vec![arm(
                    pair_pat(b, "pk", "pv"),
                    b.if_(
                        b.bin(BinOp::Eq, b.loc("pk"), b.loc("lk")),
                        b.unit(),
                        b.yield_(b.tuple(vec![b.loc("pk"), b.loc("pv")])),
                    ),
                )],
            ),
        )),
    )
}

fn set_header_expr(b: &ExprBuilder, key: Expr, val: Expr, hdrs: Expr) -> Expr {
    b.block(
        vec![
            b.let_("lk2", lower_key(b, key)),
            b.let_("filtered", remove_header_expr(b, b.loc("lk2"), hdrs)),
        ],
        b.gen_strict(b.block(
            vec![Stmt::Expr(b.each(
                "p",
                b.loc("filtered"),
                b.yield_(b.loc("p")),
            ))],
            b.yield_(b.tuple(vec![b.loc("lk2"), val])),
        )),
    )
}

fn set_header_on_resp(b: &ExprBuilder, key: Expr, val: Expr, resp: Expr) -> Expr {
    overlay(
        b,
        resp.clone(),
        vec![(
            "headers",
            set_header_expr(b, key, val, b.field(resp, "headers")),
        )],
    )
}

fn normalize_headers_expr(b: &ExprBuilder, inp: Expr) -> Expr {
    b.block(
        vec![
            b.var_decl("acc", b.list(Vec::new())),
            Stmt::Expr(b.each(
                "item",
                inp,
                b.match_(
                    b.loc("item"),
                    vec![arm(
                        pair_pat(b, "ik", "iv"),
                        b.assign_e(
                            "acc",
                            set_header_expr(b, b.loc("ik"), b.loc("iv"), b.var("acc")),
                        ),
                    )],
                ),
            )),
        ],
        b.var("acc"),
    )
}

fn merge_headers_expr(b: &ExprBuilder, over: Expr, base: Expr) -> Expr {
    b.block(
        vec![
            b.var_decl("macc", base),
            Stmt::Expr(b.each(
                "mp",
                over,
                b.match_(
                    b.loc("mp"),
                    vec![arm(
                        pair_pat(b, "mk", "mv"),
                        b.assign_e(
                            "macc",
                            set_header_expr(b, b.loc("mk"), b.loc("mv"), b.var("macc")),
                        ),
                    )],
                ),
            )),
        ],
        b.var("macc"),
    )
}

pub(super) fn headers_foreign(b: &ExprBuilder, bind: &str, stages: usize) -> Option<Expr> {
    Some(match (bind, stages) {
        ("empty", 0) => b.list(Vec::new()),
        ("fromInput", 1) => b.lam(&["inp"], normalize_headers_expr(b, b.loc("inp"))),
        ("has", 2) => b.lam(
            &["k", "hdrs"],
            b.block(
                vec![
                    b.let_("lk", lower_key(b, b.loc("k"))),
                    b.var_decl("found", b.bool_(false)),
                    Stmt::Expr(b.each(
                        "hp",
                        b.loc("hdrs"),
                        b.match_(
                            b.loc("hp"),
                            vec![arm(
                                pair_pat(b, "hk", "_hv"),
                                b.if_(
                                    b.bin(BinOp::Eq, b.loc("hk"), b.loc("lk")),
                                    b.assign_e("found", b.bool_(true)),
                                    b.unit(),
                                ),
                            )],
                        ),
                    )),
                ],
                b.var("found"),
            ),
        ),
        ("get", 2) => b.lam(
            &["k", "hdrs"],
            b.block(
                vec![
                    b.let_("lk", lower_key(b, b.loc("k"))),
                    b.var_decl("out", b.none()),
                    Stmt::Expr(b.each(
                        "gp",
                        b.loc("hdrs"),
                        b.match_(
                            b.loc("gp"),
                            vec![arm(
                                pair_pat(b, "gk", "gv"),
                                b.if_(
                                    b.bin(BinOp::Eq, b.loc("gk"), b.loc("lk")),
                                    b.assign_e("out", b.some(b.loc("gv"))),
                                    b.unit(),
                                ),
                            )],
                        ),
                    )),
                ],
                b.var("out"),
            ),
        ),
        ("set", 3) => b.lam(
            &["k", "v", "hdrs"],
            set_header_expr(b, b.loc("k"), b.loc("v"), b.loc("hdrs")),
        ),
        ("setAll", 2) => b.lam(
            &["inp", "hdrs"],
            merge_headers_expr(b, normalize_headers_expr(b, b.loc("inp")), b.loc("hdrs")),
        ),
        ("merge", 2) => b.lam(
            &["over", "base"],
            merge_headers_expr(b, b.loc("over"), b.loc("base")),
        ),
        ("remove", 2) => b.lam(
            &["k", "hdrs"],
            remove_header_expr(b, b.loc("k"), b.loc("hdrs")),
        ),
        ("removeMany", 2) => b.lam(
            &["ks", "hdrs"],
            b.block(
                vec![
                    b.var_decl("racc", b.loc("hdrs")),
                    Stmt::Expr(b.each(
                        "rk",
                        b.loc("ks"),
                        b.assign_e("racc", remove_header_expr(b, b.loc("rk"), b.var("racc"))),
                    )),
                ],
                b.var("racc"),
            ),
        ),
        ("flickToList", 1) => b.lam(&["hdrs"], b.loc("hdrs")),
        ("flickToUnknown", 1) => b.lam(
            &["hdrs"],
            b.app(rt(b, "Schema.RecordFromEntries"), b.loc("hdrs")),
        ),
        ("Equivalence", 2) => b.lam(&["a", "c"], b.bin(BinOp::Eq, b.loc("a"), b.loc("c"))),
        ("flickShow", 1) => b.lam(&["hdrs"], b.app(rt(b, "Show"), b.loc("hdrs"))),
        _ => return None,
    })
}
