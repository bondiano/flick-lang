//! Native Rust VM lowering of `Http.Server.serve`: the listener the host
//! owns, the callback every request runs, and the fibers of the requests
//! the owner VM takes. Not built for wasm32, whose VM serves no HTTP.

use flick_ir::BinOp;

use super::expr_builder::{ExprBuilder, arm};
use super::std_http_vm::{overlay, rec, unwrap_res};
use super::std_schema_rt::{rt, str_lit, triple_pat};
use super::{Expr, Pat, Stmt};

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
pub(super) fn http_serve(b: &ExprBuilder) -> Expr {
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
