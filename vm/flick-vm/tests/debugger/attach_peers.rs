//! What a client or a stranger at the attach endpoint may cost the program:
//! nothing for long, whatever it sends or leaves unread.

use std::collections::VecDeque;
use std::io::Write as _;
use std::net::{SocketAddr, TcpStream};
use std::path::PathBuf;
use std::sync::atomic::Ordering;
use std::thread;
use std::time::{Duration, Instant};

use flick_core::repl::PrintLimits;
use flick_vm::attach::AttachConfig;
use flick_vm::sandbox::{CapabilitySet, ResourceLimits, SandboxConfig};
use flick_vm::session::ExecutionTier;
use serde_json::{Value, json};

use super::attach_client::{Client, DESK, SPIN, free, run};
use super::debugger_support::{TIERS, compile};

/// Less than a peer has to say its token.
const PROMPT: Duration = Duration::from_secs(4);
/// Enough to give up a client that takes no reply, on a busy computer too.
const PATIENT: Duration = Duration::from_secs(60);

/// A new client, once the place is free; fails when that takes too long.
fn let_in(at: &(SocketAddr, PathBuf), within: Duration) -> Client {
    let since = Instant::now();
    loop {
        match Client::enter(at) {
            Ok(client) => return client,
            Err(why) => assert!(since.elapsed() < within, "{why}"),
        }
        thread::sleep(Duration::from_millis(20));
    }
}

#[test]
fn a_client_that_reads_no_replies_loses_its_place_and_the_program_runs_on() {
    let compiled = compile(SPIN);
    let same = |config: AttachConfig| config;
    run(
        &compiled,
        ExecutionTier::Engine,
        same,
        |mut client, ready, host| {
            ready.send(()).expect("start");
            client.call("debug/claim", &json!({})).expect("control");
            // A refusal repeats the name of the file: more than the
            // connection holds.
            let file = "x".repeat(200_000);
            let line = json!({ "Break": { "Line": { "file": file, "line": 1 } } });
            for _ in 0..100 {
                client.send("debug/command", &json!({ "command": line }));
            }
            let mut other = let_in(&host.at, PATIENT);
            let state = other.call("debug/state", &json!({})).expect("the state");
            assert_eq!(state["state"], "Running");
            host.interrupt.store(true, Ordering::Release);
            drop(client);
        },
    );
}

#[test]
fn a_peer_without_the_token_keeps_nobody_out() {
    let compiled = compile(SPIN);
    let same = |config: AttachConfig| config;
    run(
        &compiled,
        ExecutionTier::Engine,
        same,
        |client, ready, host| {
            ready.send(()).expect("start");
            let silent = TcpStream::connect(host.at.0).expect("connect");
            let mut slow = TcpStream::connect(host.at.0).expect("connect");
            slow.write_all(b"C").expect("a part of a header");
            drop(client);
            let _owner = let_in(&host.at, PROMPT);
            host.interrupt.store(true, Ordering::Release);
            drop((silent, slow));
        },
    );
}

#[test]
fn peers_that_say_nothing_give_their_places_to_a_client() {
    let compiled = compile(SPIN);
    let same = |config: AttachConfig| config;
    run(
        &compiled,
        ExecutionTier::Engine,
        same,
        |client, ready, host| {
            ready.send(()).expect("start");
            drop(client);
            let connect = |_| TcpStream::connect(host.at.0).expect("connect");
            let silent: Vec<TcpStream> = (0..24).map(connect).collect();
            let _owner = let_in(&host.at, PROMPT);
            host.interrupt.store(true, Ordering::Release);
            drop(silent);
        },
    );
}

/// A controller that always has `ahead` questions out, and takes its time over
/// each answer: what it reads last.
fn flood(ahead: usize, over_each: Duration) -> String {
    let compiled = compile(DESK);
    let limit = Duration::from_millis(300);
    let (_, lost) = run(
        &compiled,
        ExecutionTier::Engine,
        |config| config.with_pause_limit(limit),
        |mut client, ready, _| {
            client.claim_steps();
            ready.send(()).expect("start");
            client.stopped().expect("a stop");
            let mut asked: VecDeque<_> = VecDeque::new();
            let since = Instant::now();
            loop {
                while asked.len() < ahead {
                    asked.push_back(client.send("debug/state", &json!({})));
                }
                thread::sleep(over_each);
                let next = asked.pop_front().expect("a question");
                if let Err(why) = client.answer(next) {
                    break why.clone();
                }
                assert!(since.elapsed() < 2 * PROMPT, "the pause has no end");
            }
        },
    );
    lost
}

#[test]
fn a_flood_of_questions_does_not_hold_the_program_up() {
    // more than the program answers at once
    let lost = flood(100, Duration::ZERO);
    assert!(lost.contains("while the program was paused"), "{lost}");
}

/// The server ends with questions unread and answers on their way.
#[test]
fn a_client_that_falls_behind_learns_why_its_control_ended() {
    let lost = flood(400, Duration::from_millis(1));
    assert!(lost.contains("while the program was paused"), "{lost}");
}

#[test]
fn a_request_sent_a_byte_at_a_time_does_not_delay_the_end() {
    let compiled = compile(SPIN);
    let same = |config: AttachConfig| config;
    let (_, waited) = run(
        &compiled,
        ExecutionTier::Engine,
        same,
        |mut client, ready, host| {
            ready.send(()).expect("start");
            let writer = &mut client.writer;
            writer
                .write_all(b"Content-Length: 100000\r\n\r\n{")
                .expect("a part of a request");
            thread::sleep(Duration::from_millis(100));
            host.interrupt.store(true, Ordering::Release);
            let since = Instant::now();
            while client.writer.write_all(b" ").is_ok() && since.elapsed() < 2 * PROMPT {
                thread::sleep(Duration::from_millis(50));
            }
            since.elapsed()
        },
    );
    assert!(waited < PROMPT, "{waited:?}");
}

#[test]
fn a_program_asked_to_end_does_not_wait_for_a_phrase() {
    let source = SPIN.replace(
        "main : Unit",
        "endless : Int\nlet endless = spin (-1) 0\n\nmain : Unit",
    );
    let compiled = compile(&source.replace("(main)", "(main, endless)"));
    let unlimited = SandboxConfig {
        capabilities: CapabilitySet::pure(),
        limits: ResourceLimits::unlimited().with_fuel(u64::MAX / 2),
    };
    for tier in TIERS {
        let limits = unlimited.clone();
        let (ran, waited) = run(
            &compiled,
            tier,
            |config| config.with_sandbox(limits),
            |mut client, ready, host| {
                ready.send(()).expect("start");
                client.call("debug/claim", &json!({})).expect("control");
                client.command(&json!("Pause")).expect("a pause");
                client.stopped().expect("a stop");
                let show = json!({ "module": "Main", "name": "endless", "limits": PrintLimits::default() });
                let asked = client.send("showValue", &show);
                thread::sleep(Duration::from_millis(100));
                host.interrupt.store(true, Ordering::Release);
                let since = Instant::now();
                let shown = client.answer(asked);
                assert_ne!(shown.map(|shown| shown["found"].clone()), Ok(json!(false)));
                while client.stopped().is_ok() {}
                since.elapsed()
            },
        );
        assert!(ran.status.is_err(), "{tier:?}: {:?}", ran.status);
        assert!(waited < PROMPT, "{tier:?}: {waited:?}");
    }
}

#[test]
fn a_pause_lasts_while_its_controller_is_at_work() {
    let compiled = compile(DESK);
    let expected = free(&compiled, ExecutionTier::Engine);
    let limit = Duration::from_millis(600);
    let (ran, ()) = run(
        &compiled,
        ExecutionTier::Engine,
        |config| config.with_pause_limit(limit),
        |mut client, ready, _| {
            client.claim_steps();
            ready.send(()).expect("start");
            client.stopped().expect("a stop");
            let since = Instant::now();
            while since.elapsed() < 2 * limit {
                client.call("listGlobals", &json!({})).expect("an answer");
                thread::sleep(Duration::from_millis(50));
            }
            let state = client.call("debug/state", &json!({})).expect("control");
            assert!(state["state"]["Paused"].is_object(), "{state}");
            client.stops();
        },
    );
    assert_eq!(ran.stdout, expected);
}

/// Every turn spends its time in `work`, below `rounds`.
const ROUNDS: &str = "module Main exposing (main)

work : Int -> Int -> Int
let rec work left total =
  if left == 0 then total
  else work (left - 1) (total + 1)

rounds : Int -> Int
let rec rounds seen =
  let more = work 200000 0
  if seen < 0 then more
  else rounds (seen + 1)

main : Unit -> Unit
let main () =
  let _ = rounds 0
  ()
";

#[test]
fn a_pause_shows_its_values_and_may_finish_the_function() {
    let compiled = compile(ROUNDS);
    for tier in TIERS {
        run(
            &compiled,
            tier,
            |config| config,
            |mut client, ready, host| {
                ready.send(()).expect("start");
                client.call("debug/claim", &json!({})).expect("control");
                let paused = loop {
                    client.command(&json!("Pause")).expect("a pause");
                    let report = client.stopped().expect("a stop");
                    if report.starts_with("stopped in Main.work") && !report.contains("fl:4") {
                        break report;
                    }
                    // at a call of it, between two calls, or before the first
                    assert!(report.starts_with("stopped in Main."), "{report}");
                    (client.command(&json!({ "Resume": "Continue" }))).expect("goes on");
                };
                assert!(paused.contains("src/Main.fl:"), "{tier:?}: {paused}");
                let locals = client.command(&json!("Locals")).expect("the values");
                let locals = locals["output"].as_str().expect("values").to_owned();
                assert!(locals.contains("total = "), "{tier:?}: {locals}\n{paused}");
                (client.command(&json!({ "Resume": "Finish" }))).expect("goes on");
                let finished = client.stopped().expect("a stop");
                assert!(
                    finished.starts_with("stopped in Main.rounds"),
                    "{tier:?}: {finished}"
                );
                host.interrupt.store(true, Ordering::Release);
            },
        );
    }
}

const TABLE: &str = "module Main exposing (main, table)

import Host
import List
import Platform

build : Int -> List String -> List String
let rec build n acc =
  if n == 0 then acc
  else build (n - 1) (List.concat [[show n], acc])

table : List String
let table = build 5 []

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line (show table)
";

#[test]
fn a_value_shown_while_it_is_made_is_kept_once() {
    let compiled = compile(TABLE);
    for tier in TIERS {
        let expected = free(&compiled, tier);
        let (ran, shown) = run(
            &compiled,
            tier,
            |config| config,
            |mut client, ready, _| {
                client.send("debug/claim", &json!({}));
                let build = json!({ "Break": { "Function": "Main.build" } });
                client.send("debug/command", &json!({ "command": build }));
                client.call("auth", &json!({})).expect("queued");
                ready.send(()).expect("start");
                client.stopped().expect("a stop");
                let show =
                    json!({ "module": "Main", "name": "table", "limits": PrintLimits::default() });
                let shown: Value = client.call("showValue", &show).expect("an answer");
                client.command(&json!({ "Delete": 1 })).expect("deleted");
                client.stops();
                shown
            },
        );
        assert_eq!(ran.stdout, expected, "{tier:?}");
        assert_eq!(ran.status, Ok(()), "{tier:?}");
        assert_eq!(shown["error"], Value::Null, "{tier:?}: {shown}");
    }
}
