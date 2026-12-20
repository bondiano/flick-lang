//! The limits of the VM's HTTP listeners and how closing their scope ends
//! the requests still running: owner requests drain within the grace
//! period, and a callback past it is cancelled, on the owner and on a
//! worker VM alike.

#![cfg(all(feature = "http", not(target_arch = "wasm32")))]

mod http_support;

use std::io::{BufRead as _, Write as _};
use std::thread;
use std::time::{Duration, Instant};

use flick_core::ir::memory::Program;
use flick_vm::stdlib::http_counters;
use http_support::{
    Server, assert_no_threads, assert_refused, closed, connect, exchange, lower, read_reply,
    request, send, serial,
};

const SERVERS: &str = r#"
module App.Main exposing (pure_server, drain_server, expire_server)

import Http.Router
import Http.ServerRequest exposing (ServerRequest)
import Http.ServerResponse exposing (ServerResponse)
import Duration
import Http.Server
import Host
import Platform
import Http.ServerError
import Effect
import Deferred
import Http.Method
import App
import Result

ok : Http.ServerResponse.Options
let ok = Http.ServerResponse.defaults

millis : Float -> Duration.Duration
let millis value = Result.with_default Duration.zero (Duration.millis value)

options : Float -> Http.Server.ServeOptions
let options grace = { host = "127.0.0.1"; port = 0; gracefulShutdownTimeout = Some (millis grace) }

announce : Http.Server.Server s ->{Host.Console} Unit
let announce server =
  Platform.stdout_line ("listening on " ++ Http.Server.format_address (Http.Server.address server))

upload : ServerRequest ->{Async; Http.ServerError.HttpServerError} ServerResponse
let upload request = Http.ServerResponse.text (Http.ServerRequest.text request) ok

spin : Int -> Int
let rec spin n = if n < 0 then n else spin (n + 1)

spinning : ServerRequest ->{} ServerResponse
let spinning _ = Http.ServerResponse.text (show (spin 0)) ok

slow : Float -> ServerRequest ->{Async} ServerResponse
let slow ms _ =
  Effect.sleep (millis ms)
  Http.ServerResponse.text "slow" ok

done : Deferred.Deferred none Unit -> ServerRequest ->{State, Async} ServerResponse
let done gate _ =
  let _ = Deferred.succeed () gate
  Http.ServerResponse.text "closing" ok

pure_server : Unit ->{Alloc, Host.Console, Async; AppError} Unit
let pure_server () =
  try
    provide Http.Server.layer_services {
      scope s {
        let app =
          Http.Router.router Http.Router.config [
            Http.Router.route (Some Http.Method.POST) "/upload" upload,
            Http.Router.route (Some Http.Method.GET) "/spin" spinning,
          ]
        announce (Http.Server.serve (options 300) app)
        Effect.never ()
      }
    }
  with
  | Http.ServerError.ServeError message -> App.fail message

closing_server : Float -> Float -> Unit ->{State, Host.Console, Async; AppError} Unit
let closing_server grace pause () =
  try
    provide Http.Server.layer_services {
      scope s {
        let gate : Deferred.Deferred none Unit = Deferred.make ()
        let app =
          Http.Router.router Http.Router.config [
            Http.Router.route (Some Http.Method.GET) "/slow" (slow pause),
            Http.Router.route (Some Http.Method.POST) "/close" (done gate),
          ]
        announce (Http.Server.serve (options grace) app)
        Deferred.await_ gate
      }
      Platform.stdout_line "closed"
      Effect.never ()
    }
  with
  | Http.ServerError.ServeError message -> App.fail message

drain_server : Unit ->{State, Host.Console, Async; AppError} Unit
let drain_server = closing_server 3000 300

expire_server : Unit ->{State, Host.Console, Async; AppError} Unit
let expire_server = closing_server 200 5000

"#;

fn program() -> Program {
    lower(
        &[("/App/Main.fl", SERVERS)],
        &[
            "App.Main.pure_server",
            "App.Main.drain_server",
            "App.Main.expire_server",
        ],
    )
}

/// Reads one reply on its own thread, so slow cases run side by side.
fn later(
    f: impl FnOnce() -> (Option<u16>, Duration) + Send + 'static,
) -> thread::JoinHandle<(Option<u16>, Duration)> {
    thread::spawn(f)
}

#[test]
fn head_body_inactivity_and_connection_limits_answer_as_documented() {
    let _serial = serial();
    let server = Server::start(program(), "App.Main.pure_server");
    let address = server.address();

    // 128 live connections, then one more.
    let mut live = Vec::new();
    for i in 0..128 {
        let mut conn = connect(address);
        send(&mut conn, &request("POST", "/upload", "", &format!("{i}")));
        assert_eq!(
            read_reply(&mut conn, false).expect("a reply").body,
            format!("{i}")
        );
        live.push(conn);
    }
    let over = exchange(address, &request("POST", "/upload", "", "over"));
    assert_eq!(over.status, 503, "the 129th connection");
    drop(live);
    // Their workers see them close before the next connections count.
    thread::sleep(Duration::from_millis(300));

    let partial_head = later(move || {
        let start = Instant::now();
        let mut conn = connect(address);
        send(&mut conn, "POST /upload HTTP/1.1\r\nhost: test\r\n");
        (
            read_reply(&mut conn, false).map(|r| r.status),
            start.elapsed(),
        )
    });
    let idle = later(move || {
        let start = Instant::now();
        let mut conn = connect(address);
        (closed(&mut conn).then_some(0), start.elapsed())
    });
    let stalled_body = later(move || {
        let start = Instant::now();
        let mut conn = connect(address);
        send(
            &mut conn,
            "POST /upload HTTP/1.1\r\ncontent-length: 50\r\n\r\nx",
        );
        (
            read_reply(&mut conn, false).map(|r| r.status),
            start.elapsed(),
        )
    });
    let slow_body = later(move || {
        let start = Instant::now();
        let mut conn = connect(address);
        send(
            &mut conn,
            "POST /upload HTTP/1.1\r\ncontent-length: 50\r\n\r\n",
        );
        // A byte a second keeps the body active, yet it takes too long;
        // the reply is read once it is there, before the socket closes.
        conn.get_ref()
            .set_read_timeout(Some(Duration::from_secs(1)))
            .expect("a read timeout");
        for _ in 0..14 {
            if conn.fill_buf().is_ok_and(|buf| !buf.is_empty())
                || conn.get_mut().write_all(b"x").is_err()
            {
                break;
            }
        }
        let took = start.elapsed();
        (read_reply(&mut conn, false).map(|r| r.status), took)
    });

    let (status, took) = partial_head.join().expect("partial head");
    assert_eq!(status, Some(408), "a head unfinished after {took:?}");
    assert!(
        took >= Duration::from_secs(2) && took < Duration::from_secs(5),
        "{took:?}"
    );
    let (status, took) = idle.join().expect("idle");
    assert_eq!(status, Some(0), "an idle connection closes without a reply");
    assert!(
        took >= Duration::from_secs(2) && took < Duration::from_secs(5),
        "{took:?}"
    );
    let (status, took) = stalled_body.join().expect("stalled body");
    assert_eq!(status, Some(408), "a body inactive after {took:?}");
    assert!(
        took >= Duration::from_secs(2) && took < Duration::from_secs(5),
        "{took:?}"
    );
    let (status, took) = slow_body.join().expect("slow body");
    assert_eq!(status, Some(408), "a body unfinished after {took:?}");
    assert!(
        took >= Duration::from_secs(10) && took < Duration::from_secs(13),
        "{took:?}"
    );

    server.interrupt();
    assert_no_threads();
}

#[test]
fn closing_drains_the_requests_the_owner_runs_within_the_grace_period() {
    let _serial = serial();
    let server = Server::start(program(), "App.Main.drain_server");
    let address = server.address();
    let mut running = connect(address);
    send(&mut running, &request("GET", "/slow", "", ""));
    thread::sleep(Duration::from_millis(50));
    let close = exchange(address, &request("POST", "/close", "", ""));
    assert_eq!(close.body, "closing");
    let reply = read_reply(&mut running, false).expect("the running request finishes");
    assert_eq!((reply.status, reply.body.as_str()), (200, "slow"));
    assert_eq!(
        reply.header("connection"),
        Some("close"),
        "closing ends keep-alive"
    );
    assert_eq!(server.line(), "closed");
    assert_refused(address);
    assert_no_threads();
    server.interrupt();
}

#[test]
fn closing_cancels_owner_requests_at_the_grace_deadline() {
    let _serial = serial();
    let server = Server::start(program(), "App.Main.expire_server");
    let address = server.address();
    let mut running = connect(address);
    send(&mut running, &request("GET", "/slow", "", ""));
    thread::sleep(Duration::from_millis(50));
    let start = Instant::now();
    exchange(address, &request("POST", "/close", "", ""));
    assert_eq!(server.line(), "closed");
    assert!(
        start.elapsed() < Duration::from_secs(3),
        "{:?}",
        start.elapsed()
    );
    assert!(closed(&mut running), "the cancelled request gets no reply");
    assert_no_threads();
    server.interrupt();
}

#[test]
fn a_worker_callback_past_the_grace_deadline_is_cancelled_and_unwound() {
    let _serial = serial();
    let before = http_counters();
    let server = Server::start(program(), "App.Main.pure_server");
    let address = server.address();
    let upload = exchange(address, &request("POST", "/upload", "", "certified"));
    assert_eq!(upload.body, "certified");
    assert_eq!(http_counters().worker_requests - before.worker_requests, 1);

    let mut spinning = connect(address);
    send(&mut spinning, &request("GET", "/spin", "", ""));
    thread::sleep(Duration::from_millis(200));
    // The other workers and connections keep serving meanwhile.
    let again = exchange(address, &request("POST", "/upload", "", "still"));
    assert_eq!(again.body, "still");

    let start = Instant::now();
    server.interrupt();
    assert!(
        start.elapsed() < Duration::from_secs(3),
        "{:?}",
        start.elapsed()
    );
    assert!(
        closed(&mut spinning),
        "the cancelled callback gets no reply"
    );
    assert_refused(address);
    assert_no_threads();
}
