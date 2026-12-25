//! Native Rust VM lowering for `packages/void-http` and `packages/http` (`Http.Server`, `Http.Router`,
//! `Http.ServerRequest`, `Http.ServerResponse`, `Http.Platform`, `Http.Etag`,
//! and `Http.Headers`).
//!
//! Active only in closed-world VM lowering (`!self.allow_foreign_bridge`);
//! `HostBridge`-enabled model executions keep routing these bindings through
//! the single-owner Node/Effect-TS bridge unchanged.

use flick_ir::{BinOp, Foreign, ForeignMode};

use super::expr_builder::{ExprBuilder, arm};
use super::std_http_vm_params::{form_params, query_params, url_params_foreign};
use super::std_http_vm_resp::{headers_foreign, make_response, response_foreign};
use super::std_schema_rt::{cat, con_app, rt, str_lit, triple_pat};
use super::{Code, Env, Expr, ExprKind, Local, Lower, LowerError, Pat, Span, Stmt};

impl Lower<'_> {
    pub(super) fn std_http_vm_foreign(
        &mut self,
        value: &Foreign,
        span: Span,
        block: &mut Code,
    ) -> Option<Result<Local, LowerError>> {
        if self.allow_foreign_bridge || value.dicts != 0 || value.catch.is_some() {
            return None;
        }
        let (from, bind) = value.binding.module_export()?;
        if !from.starts_with("flick:http/") {
            return None;
        }
        let stages = value.stages.len();
        let b = ExprBuilder::new(span, "$htvm");
        let expr = match (from, bind, value.mode, stages) {
            ("flick:http/HttpPlatform", "flickNode", ForeignMode::Pure, 1) => {
                http_platform_node(&b)
            }
            ("flick:http/Etag", "flickLayer", ForeignMode::Pure, 1) => etag_layer(&b, true),
            ("flick:http/Etag", "flickLayerWeak", ForeignMode::Pure, 1) => etag_layer(&b, false),

            ("flick:http/HttpServer", "flickServe", ForeignMode::Effect, 2) => http_serve(&b),
            ("flick:http/HttpServer", "flickAddress", ForeignMode::Pure, 1) => http_address(&b),
            ("flick:http/HttpServer", "flickLogAddress", ForeignMode::Effect, 1) => {
                b.lam(&["_srv"], b.unit())
            }

            ("flick:http/HttpRouter", "flickRoute", ForeignMode::Pure, 3) => router_route(&b),
            ("flick:http/HttpRouter", "prefixPath", ForeignMode::Pure, 2) => router_prefix_path(&b),
            ("flick:http/HttpRouter", "prefixRoute", ForeignMode::Pure, 2) => {
                router_prefix_route(&b)
            }
            ("flick:http/HttpRouter", "flickParamsUnknown", ForeignMode::Pure, 1) => b.lam(
                &["pairs"],
                b.app(rt(&b, "Schema.RecordFromEntries"), b.loc("pairs")),
            ),
            ("flick:http/HttpRouter", "flickRouter", ForeignMode::Effect, 3) => router_dispatch(&b),

            ("flick:http/HttpServerRequest", _, _, _) => request_foreign(&b, bind, stages)?,
            ("flick:http/HttpServerResponse", _, _, _) => response_foreign(&b, bind, stages)?,
            ("flick:http/Headers", _, _, _) => headers_foreign(&b, bind, stages)?,
            ("flick:http/UrlParams", _, _, _) => url_params_foreign(&b, bind, stages)?,
            _ => return None,
        };
        Some(self.expr(&expr, &Env::new(), block))
    }
}

fn unwrap_res(b: &ExprBuilder, call: Expr) -> Expr {
    b.app(rt(b, "Prelude.FromResult"), call)
}

pub(super) fn overlay(b: &ExprBuilder, left: Expr, fields: Vec<(&str, Expr)>) -> Expr {
    let rec = b.at(ExprKind::Record(
        fields.into_iter().map(|(k, v)| (k.to_owned(), v)).collect(),
    ));
    b.at(ExprKind::RecordOverlay(Box::new(left), Box::new(rec)))
}

pub(super) fn rec(b: &ExprBuilder, fields: Vec<(&str, Expr)>) -> Expr {
    b.at(ExprKind::Record(
        fields.into_iter().map(|(k, v)| (k.to_owned(), v)).collect(),
    ))
}

fn http_platform_node(b: &ExprBuilder) -> Expr {
    let file_response = b.lam(
        &["opts", "path"],
        b.block(
            vec![b.let_(
                "bytes",
                unwrap_res(b, b.app(rt(b, "HostService.FsReadFile"), b.loc("path"))),
            )],
            make_response(
                b,
                b.field(b.loc("opts"), "response"),
                200,
                b.some(str_lit(b, "application/octet-stream")),
                2,
                str_lit(b, ""),
                b.loc("bytes"),
            ),
        ),
    );
    let svc = rec(b, vec![("file_response", file_response)]);
    b.lam(&["tag"], b.app2(rt(b, "Layer.Succeed"), b.loc("tag"), svc))
}

fn etag_layer(b: &ExprBuilder, strong: bool) -> Expr {
    let ctor = if strong { "Strong" } else { "Weak" };
    let from_file_info = b.lam(
        &["info"],
        con_app(
            b,
            "Http.Etag",
            "Etag",
            ctor,
            vec![b.app(rt(b, "Show"), b.field(b.loc("info"), "size"))],
        ),
    );
    let svc = rec(b, vec![("from_file_info", from_file_info)]);
    b.lam(&["tag"], b.app2(rt(b, "Layer.Succeed"), b.loc("tag"), svc))
}

/// The callback of every request: the handler's exit as a response, with
/// the body of a `HEAD` answer left out. The owner and the workers run this
/// one closure, so a request answers alike wherever it runs.
fn http_respond(b: &ExprBuilder) -> Expr {
    let is_head = b.bin(
        BinOp::Eq,
        b.app(rt(b, "Show"), b.field(b.loc("req"), "method")),
        str_lit(b, "HEAD"),
    );
    let body = b.block(
        vec![
            b.let_(
                "ex",
                b.app(
                    rt(b, "Effect.Exit"),
                    b.task(b.app(b.loc("handler"), b.loc("req"))),
                ),
            ),
            b.let_(
                "resp",
                b.app(
                    b.global("Http.ServerResponse", "exit_response"),
                    b.loc("ex"),
                ),
            ),
        ],
        b.if_(
            is_head,
            overlay(b, b.loc("resp"), vec![("omitBody", b.bool_(true))]),
            b.loc("resp"),
        ),
    );
    b.lam(&["handler"], b.lam(&["req"], body))
}

fn sleep_millis(b: &ExprBuilder) -> Expr {
    b.match_(
        b.app(rt(b, "Duration.Millis"), b.float(1.0)),
        vec![
            arm(
                b.ok_pat("wd"),
                b.app(rt(b, "Async.EffectSleep"), b.loc("wd")),
            ),
            arm(Pat::Wild, b.unit()),
        ],
    )
}

/// Serves one request the owner took from the listener's inbox on a fiber
/// of the server's own scope, with the handler the host holds now.
fn http_spawn_request(b: &ExprBuilder, supervisor: Expr) -> Expr {
    let serve_one = b.task(b.block(
        vec![
            b.let_(
                "resp",
                b.app2(b.loc("respond"), b.loc("handler"), b.loc("req")),
            ),
            b.let_(
                "_sent",
                unwrap_res(
                    b,
                    b.app2(
                        rt(b, "HostService.HttpRespond"),
                        b.field(b.loc("req"), "connId"),
                        b.loc("resp"),
                    ),
                ),
            ),
        ],
        b.unit(),
    ));
    b.block(
        vec![
            b.let_(
                "handler",
                b.app(rt(b, "HostService.HttpHandler"), b.loc("srv_id")),
            ),
            b.let_(
                "_rf",
                b.app3(
                    rt(b, "Async.FiberSpawn"),
                    b.loc("srv_owner"),
                    supervisor,
                    serve_one,
                ),
            ),
        ],
        b.unit(),
    )
}

/// The host owns the listener, its sockets and its workers; Flick code
/// owns the requests that run on this VM. Those run on fibers of a scope
/// of the server, not of the caller's, so closing the caller's scope first
/// stops the listener and lets them finish within the grace period before
/// that scope interrupts what is left.
fn http_serve(b: &ExprBuilder) -> Expr {
    // The host holds the handler, so a hot swap of its binding reaches the
    // requests that arrive after it.
    let acquire = b.task(b.match_(
        unwrap_res(
            b,
            b.app3(
                rt(b, "HostService.HttpBind"),
                b.loc("opts"),
                b.loc("app"),
                b.loc("respond"),
            ),
        ),
        vec![arm(
            triple_pat(b, "sid", "bhost", "bport"),
            b.tuple(vec![
                b.loc("sid"),
                b.loc("bhost"),
                b.loc("bport"),
                b.app(rt(b, "Layer.OwnerNew"), b.unit()),
            ]),
        )],
    ));
    // `HttpClose` answers `false` while requests this VM took are running
    // and the grace period lasts; sleeping lets their fibers finish.
    let drain = b.loop_ctrl(
        "http_close",
        b.if_(
            b.app(rt(b, "HostService.HttpClose"), b.loc("sid")),
            b.break_("http_close", b.unit()),
            sleep_millis(b),
        ),
    );
    let release = b.lam(
        &["acq"],
        b.match_(
            b.loc("acq"),
            vec![arm(
                b.tup_pat(&["sid", "_", "_", "own"]),
                b.block(
                    vec![Stmt::Expr(drain)],
                    b.app2(rt(b, "Layer.OwnerClose"), b.loc("own"), b.none()),
                ),
            )],
        ),
    );
    let noop_sup = b.lam(&["_cause"], b.unit());

    let spawn_req = http_spawn_request(b, noop_sup.clone());
    let poll_once = unwrap_res(b, b.app(rt(b, "HostService.HttpAccept"), b.loc("srv_id")));
    let loop_body = b.match_(
        poll_once,
        vec![
            arm(
                b.some_pat("inner"),
                b.match_(
                    b.loc("inner"),
                    vec![
                        arm(b.some_pat("req"), spawn_req),
                        arm(Pat::Wild, sleep_millis(b)),
                    ],
                ),
            ),
            arm(Pat::Wild, b.break_("http_accept", b.unit())),
        ],
    );
    let accept_task = b.task(b.loop_ctrl("http_accept", loop_body));

    let started = b.match_(
        b.loc("bound"),
        vec![arm(
            b.tup_pat(&["srv_id", "bhost", "bport", "srv_owner"]),
            b.block(
                vec![b.let_(
                    "_af",
                    b.app3(
                        rt(b, "Async.FiberSpawn"),
                        b.loc("srv_owner"),
                        noop_sup,
                        accept_task,
                    ),
                )],
                rec(
                    b,
                    vec![
                        ("handle", b.loc("srv_id")),
                        ("host", b.loc("bhost")),
                        ("port", b.loc("bport")),
                    ],
                ),
            ),
        )],
    );

    b.lam(
        &["opts", "app"],
        b.block(
            vec![
                b.let_("respond", http_respond(b)),
                b.let_("bound", b.app2(rt(b, "AcquireRelease"), acquire, release)),
            ],
            started,
        ),
    )
}

fn http_address(b: &ExprBuilder) -> Expr {
    b.lam(
        &["srv"],
        con_app(
            b,
            "Http.Server",
            "Address",
            "TcpAddress",
            vec![b.field(b.loc("srv"), "host"), b.field(b.loc("srv"), "port")],
        ),
    )
}

fn router_route(b: &ExprBuilder) -> Expr {
    b.lam(
        &["method", "pattern", "handler"],
        rec(
            b,
            vec![
                ("handler", b.loc("handler")),
                ("method", b.loc("method")),
                ("pattern", b.loc("pattern")),
                ("prefix", str_lit(b, "")),
            ],
        ),
    )
}

fn join_prefix_expr(b: &ExprBuilder, prefix: Expr, path: Expr) -> Expr {
    b.if_(
        b.bin(BinOp::Eq, prefix.clone(), str_lit(b, "")),
        path.clone(),
        b.if_(
            b.bin(BinOp::Eq, prefix.clone(), str_lit(b, "/")),
            path.clone(),
            b.if_(
                b.bin(BinOp::Eq, path.clone(), str_lit(b, "/")),
                prefix.clone(),
                cat(b, prefix, path),
            ),
        ),
    )
}

fn router_prefix_path(b: &ExprBuilder) -> Expr {
    b.lam(
        &["pfx", "path"],
        join_prefix_expr(b, b.loc("pfx"), b.loc("path")),
    )
}

fn router_prefix_route(b: &ExprBuilder) -> Expr {
    b.lam(
        &["pfx", "rt_rec"],
        b.block(
            vec![
                b.let_(
                    "new_pat",
                    join_prefix_expr(b, b.loc("pfx"), b.field(b.loc("rt_rec"), "pattern")),
                ),
                b.let_(
                    "new_pfx",
                    join_prefix_expr(b, b.loc("pfx"), b.field(b.loc("rt_rec"), "prefix")),
                ),
            ],
            overlay(
                b,
                b.loc("rt_rec"),
                vec![("pattern", b.loc("new_pat")), ("prefix", b.loc("new_pfx"))],
            ),
        ),
    )
}

fn raise_http_server_error(b: &ExprBuilder, reason_ctor: &str, req: Expr, desc: Expr) -> Expr {
    let details = rec(
        b,
        vec![
            ("description", desc),
            ("method", b.field(req.clone(), "method")),
            ("url", b.field(req, "url")),
        ],
    );
    let reason = con_app(
        b,
        "Http.ServerError",
        "ServerErrorReason",
        reason_ctor,
        vec![details],
    );
    let err_val = con_app(
        b,
        "Http.ServerError",
        "HttpServerError",
        "HttpServerError",
        vec![reason],
    );
    b.app(rt(b, "Prelude.Raise"), err_val)
}

fn router_dispatch(b: &ExprBuilder) -> Expr {
    let matched_call = b.app4(
        rt(b, "HostService.HttpRouteMatch"),
        b.loc("cfg"),
        b.loc("routes"),
        b.app(rt(b, "Show"), b.field(b.loc("req"), "method")),
        b.field(b.loc("req"), "url"),
    );
    let run_matched = b.match_(
        b.loc("hit"),
        vec![arm(
            triple_pat(b, "handler", "params", "eff_url"),
            b.block(
                vec![
                    b.let_(
                        "req1",
                        overlay(b, b.loc("req"), vec![("url", b.loc("eff_url"))]),
                    ),
                    b.let_(
                        "ctx_layer",
                        b.app2(
                            rt(b, "Layer.Succeed"),
                            b.at(ExprKind::ServiceTag("Http.Router.RouteContext".into())),
                            rec(b, vec![("params", b.lam(&["_u"], b.loc("params")))]),
                        ),
                    ),
                ],
                b.app2(
                    rt(b, "Layer.Run"),
                    b.loc("ctx_layer"),
                    b.lam(&["_u"], b.app(b.loc("handler"), b.loc("req1"))),
                ),
            ),
        )],
    );
    let not_found = raise_http_server_error(b, "RouteNotFound", b.loc("req"), b.none());
    b.lam(
        &["cfg", "routes", "req"],
        b.match_(
            matched_call,
            vec![
                arm(b.some_pat("hit"), run_matched),
                arm(Pat::Wild, not_found),
            ],
        ),
    )
}

fn request_foreign(b: &ExprBuilder, bind: &str, stages: usize) -> Option<Expr> {
    Some(match (bind, stages) {
        ("flickMethod", 1) => b.lam(&["r"], b.field(b.loc("r"), "method")),
        ("flickUrl", 1) => b.lam(&["r"], b.field(b.loc("r"), "url")),
        ("flickOriginalUrl", 1) => b.lam(&["r"], b.field(b.loc("r"), "originalUrl")),
        ("flickHeaders", 1) => b.lam(&["r"], b.field(b.loc("r"), "headers")),
        ("flickRemoteAddress", 1) => b.lam(&["r"], b.field(b.loc("r"), "remoteAddress")),
        ("flickCookies", 1) => b.lam(&["_r"], b.list(Vec::new())),
        ("flickText", 1) => b.lam(&["r"], b.field(b.loc("r"), "bodyText")),
        ("flickBytes", 1) => b.lam(&["r"], b.field(b.loc("r"), "bodyBytes")),
        ("flickSearchParams", 1) => b.lam(&["r"], query_params(b, b.field(b.loc("r"), "url"))),
        ("flickUrlParamsBody", 1) => b.lam(&["r"], form_params(b, b.field(b.loc("r"), "bodyText"))),
        ("flickJson", 1) => b.lam(&["r"], json_body(b)),
        ("flickSchemaBodyJson", 2) => b.lam(
            &["codec", "r"],
            b.app2(b.global("Codec", "decode"), b.loc("codec"), json_body(b)),
        ),
        _ => return None,
    })
}

/// The body of the request `r` as JSON, or its `RequestParseError`.
fn json_body(b: &ExprBuilder) -> Expr {
    b.match_(
        b.app(rt(b, "Json.Parse"), b.field(b.loc("r"), "bodyText")),
        vec![
            arm(b.ok_pat("doc"), b.loc("doc")),
            arm(
                b.err_pat("msg"),
                raise_http_server_error(b, "RequestParseError", b.loc("r"), b.some(b.loc("msg"))),
            ),
        ],
    )
}
