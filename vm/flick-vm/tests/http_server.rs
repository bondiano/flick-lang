//! The VM's HTTP server over loopback: the POST and scope fixture of
//! `vm/tests/http`, persistent connections, certified callbacks on worker
//! VMs against `Ref`-capturing ones on the owner, and host interruption.

#![cfg(all(feature = "http", not(target_arch = "wasm32")))]

mod http_support;

use std::thread;
use std::time::Duration;

use flick_vm::stdlib::http_counters;
use http_support::{
    Server, assert_no_threads, assert_refused, closed, connect, exchange, lower, read_reply,
    request, send, serial,
};

const FIXTURE: [(&str, &str); 4] = [
    (
        "/App/Routes.fl",
        include_str!("../../tests/http/src/App/Routes.fl"),
    ),
    (
        "/App/Main.fl",
        include_str!("../../tests/http/src/App/Main.fl"),
    ),
    (
        "/App/CloseOk.fl",
        include_str!("../../tests/http/src/App/CloseOk.fl"),
    ),
    (
        "/App/CloseError.fl",
        include_str!("../../tests/http/src/App/CloseError.fl"),
    ),
];

const SERVERS: &str = r#"
module App.Main exposing (pure_server, ref_server)

import Http.Router exposing (RouteContext)
import Http.ServerRequest exposing (ServerRequest)
import Http.ServerResponse exposing (ServerResponse)
import Http.Server
import Host
import Platform
import Http.ServerError
import Http.Method
import Effect
import App
import Option
import Ref

ok : Http.ServerResponse.Options
let ok = Http.ServerResponse.defaults

options : Http.Server.ServeOptions
let options = { host = "127.0.0.1"; port = 0; gracefulShutdownTimeout = None }

announce : Http.Server.Server s ->{Host.Console} Unit
let announce server =
  Platform.stdout_line ("listening on " ++ Http.Server.format_address (Http.Server.address server))

reply_id : { prefix : String } -> ServerRequest ->{RouteContext} ServerResponse
let reply_id cfg _ =
  Http.ServerResponse.text (cfg.prefix ++ Option.with_default "?" (Http.Router.param "id")) ok

upload : ServerRequest ->{Async; Http.ServerError.HttpServerError} ServerResponse
let upload request = Http.ServerResponse.text (Http.ServerRequest.text request) ok

counted : { prefix : String } -> Ref Int -> ServerRequest ->{State, RouteContext, Async} ServerResponse
let counted cfg hits request =
  let _ = Ref.update hits (+ 1)
  reply_id cfg request

count : Ref Int -> ServerRequest ->{State, Async} ServerResponse
let count hits _ = Http.ServerResponse.text (show (Ref.get hits)) ok

pure_server : Unit ->{Alloc, Host.Console, Async; AppError} Unit
let pure_server () =
  let cfg = { prefix = "ok:" }
  try
    provide Http.Server.layer_services {
      scope s {
        let app =
          Http.Router.router Http.Router.config [
            Http.Router.route (Some Http.Method.GET) "/echo/:id" (reply_id cfg),
            Http.Router.route (Some Http.Method.POST) "/upload" upload,
          ]
        announce (Http.Server.serve options app)
        Effect.never ()
      }
    }
  with
  | Http.ServerError.ServeError message -> App.fail message

ref_server : Unit ->{State, Alloc, Host.Console, Async; AppError} Unit
let ref_server () =
  let cfg = { prefix = "ok:" }
  let hits = Ref.make 0
  try
    provide Http.Server.layer_services {
      scope s {
        let app =
          Http.Router.router Http.Router.config [
            Http.Router.route (Some Http.Method.GET) "/echo/:id" (counted cfg hits),
            Http.Router.route (Some Http.Method.GET) "/count" (count hits),
          ]
        announce (Http.Server.serve options app)
        Effect.never ()
      }
    }
  with
  | Http.ServerError.ServeError message -> App.fail message
"#;

fn get(path: &str) -> String {
    request("GET", path, "", "")
}

#[test]
fn the_post_fixture_answers_and_its_scope_closes_the_listener() {
    let _serial = serial();
    let before = http_counters();
    let server = Server::start(lower(&FIXTURE, &["App.Main"]), "App.Main");
    let address = server.address();

    let inspect = exchange(
        address,
        &request(
            "GET",
            "/inspect/7?search=a+b%21&search=z",
            "x-request-id: req-1\r\n",
            "",
        ),
    );
    assert_eq!(
        (inspect.status, inspect.body.as_str()),
        (200, "7 | req-1 | a b!")
    );
    assert_eq!(inspect.header("x-flick-vm"), Some("on"));
    assert_eq!(inspect.header("content-type"), Some("text/plain"));
    let created = exchange(
        address,
        &request("POST", "/item", "", r#"{"label": "new", "size": 2}"#),
    );
    assert_eq!(
        (created.status, created.body.as_str()),
        (201, r#"{"label":"new","size":3}"#)
    );
    assert_eq!(created.header("content-type"), Some("application/json"));
    let undecoded = exchange(
        address,
        &request("POST", "/item", "", r#"{"label": "new"}"#),
    );
    assert_eq!(
        undecoded.status, 500,
        "a SchemaError the handler lets through"
    );
    let unparsed = exchange(address, &request("POST", "/item", "", r#"{"label": "#));
    assert_eq!(unparsed.status, 400, "a body that is not JSON");
    let form = exchange(
        address,
        &request("POST", "/form", "", "message=hello+there%21&x=1"),
    );
    assert_eq!((form.status, form.body.as_str()), (200, "hello there!"));
    assert_eq!(exchange(address, &get("/boom")).status, 500);
    assert_eq!(exchange(address, &get("/missing")).status, 404);
    let head = exchange(address, &request("HEAD", "/inspect/1", "", ""));
    assert_eq!(
        (head.status, head.header("content-length")),
        (200, Some("9"))
    );
    let close = exchange(address, &request("POST", "/close", "", ""));
    assert_eq!((close.status, close.body.as_str()), (200, "scope released"));

    server.join();
    assert_refused(address);
    assert_no_threads();
    let after = http_counters();
    assert_eq!(
        after.owner_requests - before.owner_requests,
        9,
        "a handler that sleeps and one that holds a `Deferred` keep the router on the owner"
    );
    assert_eq!(after.worker_requests, before.worker_requests);
}

#[test]
fn a_scope_that_returns_or_fails_closes_its_listener_while_the_program_runs() {
    let _serial = serial();
    let program = lower(&FIXTURE, &["App.CloseOk", "App.CloseError"]);
    for (entry, said) in [
        ("App.CloseOk", "returned from scope"),
        ("App.CloseError", "caught scope failure"),
    ] {
        let server = Server::start(program.clone(), entry);
        let address = server.address();
        let close = exchange(address, &request("POST", "/close", "", ""));
        assert_eq!(close.body, "scope released", "{entry}");
        assert_eq!(server.line(), said, "{entry}");
        assert_refused(address);
        assert_no_threads();
        server.interrupt();
    }
}

#[test]
fn a_certified_callback_runs_on_a_worker_and_a_ref_capture_on_the_owner_alike() {
    let _serial = serial();
    let program = lower(
        &[("/App/Main.fl", SERVERS)],
        &["App.Main.pure_server", "App.Main.ref_server"],
    );
    let mut replies = Vec::new();
    for entry in ["App.Main.pure_server", "App.Main.ref_server"] {
        let before = http_counters();
        let server = Server::start(program.clone(), entry);
        let address = server.address();
        let answers: Vec<(u16, String)> = (0..12)
            .map(|i| {
                let reply = exchange(address, &get(&format!("/echo/{i}")));
                (reply.status, reply.body)
            })
            .collect();
        let after = http_counters();
        if entry.ends_with("ref_server") {
            assert_eq!(exchange(address, &get("/count")).body, "12");
            assert_eq!(after.worker_requests, before.worker_requests, "{entry}");
            assert_eq!(after.owner_requests - before.owner_requests, 12, "{entry}");
        } else {
            assert_eq!(
                after.worker_requests - before.worker_requests,
                12,
                "{entry}"
            );
            assert_eq!(after.owner_requests, before.owner_requests, "{entry}");
        }
        replies.push(answers);
        server.interrupt();
        assert_no_threads();
    }
    assert_eq!(replies[0], replies[1]);
    assert_eq!(replies[0][3], (200, "ok:3".to_owned()));
}

#[test]
fn connections_persist_on_http_1_1_and_on_http_1_0_when_asked() {
    let _serial = serial();
    let program = lower(&[("/App/Main.fl", SERVERS)], &["App.Main.pure_server"]);
    let server = Server::start(program, "App.Main.pure_server");
    let address = server.address();

    let mut conn = connect(address);
    for i in 0..3 {
        send(&mut conn, &get(&format!("/echo/{i}")));
        let reply = read_reply(&mut conn, false).expect("a reply on the same connection");
        assert_eq!(reply.body, format!("ok:{i}"));
        assert_eq!(reply.header("connection"), Some("keep-alive"));
    }
    // A kept-alive connection may idle longer than a head may take.
    thread::sleep(Duration::from_millis(2500));
    send(&mut conn, &get("/echo/idle"));
    assert_eq!(
        read_reply(&mut conn, false).expect("after idling").body,
        "ok:idle"
    );
    // Two requests in one write answer in order.
    send(
        &mut conn,
        &format!(
            "{}{}",
            get("/echo/a"),
            request("POST", "/upload", "", "body")
        ),
    );
    assert_eq!(read_reply(&mut conn, false).expect("first").body, "ok:a");
    assert_eq!(read_reply(&mut conn, false).expect("second").body, "body");

    let mut kept = connect(address);
    for i in 0..2 {
        send(
            &mut kept,
            &format!("GET /echo/{i} HTTP/1.0\r\nconnection: keep-alive\r\n\r\n"),
        );
        let reply = read_reply(&mut kept, false).expect("an HTTP/1.0 keep-alive reply");
        assert_eq!(reply.body, format!("ok:{i}"));
        assert_eq!(reply.header("connection"), Some("keep-alive"));
    }

    let mut once = connect(address);
    send(&mut once, "GET /echo/x HTTP/1.0\r\n\r\n");
    let reply = read_reply(&mut once, false).expect("an HTTP/1.0 reply");
    assert_eq!(
        (reply.body.as_str(), reply.header("connection")),
        ("ok:x", Some("close"))
    );
    assert!(closed(&mut once), "HTTP/1.0 without keep-alive closes");
    server.interrupt();
    assert_no_threads();
}

#[test]
fn a_host_interruption_closes_the_listener_and_its_threads() {
    let _serial = serial();
    let program = lower(&[("/App/Main.fl", SERVERS)], &["App.Main.pure_server"]);
    let server = Server::start(program, "App.Main.pure_server");
    let address = server.address();
    let mut conn = connect(address);
    send(&mut conn, &get("/echo/1"));
    assert_eq!(read_reply(&mut conn, false).expect("a reply").body, "ok:1");
    assert!(
        http_counters().live_threads > 1,
        "an acceptor and workers serve"
    );

    server.interrupt();
    assert!(
        closed(&mut conn),
        "the idle connection closes with its listener"
    );
    assert_refused(address);
    assert_no_threads();
}
