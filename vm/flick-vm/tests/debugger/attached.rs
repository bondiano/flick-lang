//! A client that controls `main` over the attach protocol: what it stops on,
//! and that the program never waits for a client that is not there.

use std::io::BufReader;
use std::net::{SocketAddr, TcpStream};
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, mpsc};
use std::time::Duration;
use std::{fs, thread};

use flick_core::ir::memory::Name;
use flick_core::repl::framing::{read_json_frame, write_json_frame};
use flick_vm::attach::{
    AttachConfig, AttachDiagnosticEvent, AttachDiagnosticSink, AttachServer, AttachSource,
};
use flick_vm::session::{ExecutionTier, VmSession};
use serde_json::{Value, json};

use super::debugger_support::{Compiled, TIERS, compile, session};

/// A desk whose commands are carried out in the order of the decisions, and
/// whose first commit fails and is asked for again.
const DESK: &str = r#"module Main exposing (main)

import Duration
import Effect
import Fiber
import Host
import List
import Machine exposing (plugin machine)
import Platform

type error Refused = Refused Int

machine Desk {
  data { bytes : Int }
  limits { queue = 2; microsteps = 3 }
  initial Open { bytes = 0 }
  terminal Closed
  event Close | Save | Add Int
  internal Saved Int
  command Flush | Keep Int
  reason Busy

  state Open {
    initial Clean
    state Clean
    state Dirty {
      entry emit Flush
    }
    on Clean + Add n when n > 0 -> Dirty { bytes = data.bytes + n }
    on Dirty + Add n -> reenter Dirty { bytes = data.bytes + n }
    on Dirty + Close -> reject Busy
  }
  on Open + Save -> stay raise Saved data.bytes
  on Open + Saved n -> reenter Open emit Keep n
  on Open + Close -> Closed
  otherwise reject
}

carried : Int -> Command ->{Host.Console; Refused} Unit
let carried attempt command = match command with
  | Flush -> Platform.stdout_line "flush"
  | Keep n -> if attempt == 0 then Fail.fail (Refused n) else Platform.stdout_line ("keep " ++ show n)

committed : Int -> List Command ->{Host.Console} Unit
let rec committed attempt commands =
  try List.each (carried attempt) commands with
  | Refused n ->
    let () = Platform.stdout_line ("again " ++ show n)
    committed (attempt + 1) commands

after : Event -> State ->{Host.Console} State
let after event state = match step state event with
  | Machine.Accepted next commands ->
    let () = committed 0 commands
    next
  | Machine.Rejected _ ->
    let () = Platform.stdout_line "refused"
    state

rings : Unit ->{Async} Unit
let rings () =
  match Duration.millis 1 with
  | Ok short -> Effect.sleep short
  | Err _ -> ()

main : Unit ->{Host.Console, Async} Unit
let main () = scope owner {
  let waiting = Fiber.spawn owner (fun _ -> ()) (task { rings () })
  let state = initial |> after (Add 0) |> after (Add 3) |> after (Add 4) |> after Close
  let state = state |> after Save |> after Close |> after Save
  Fiber.join waiting
  Platform.stdout_line (show (observe state).bytes)
}
"#;

/// The first line of each stop of `main` at a step.
const STEPS: [&str; 16] = [
    "event Add 0",
    "refused GuardFailed",
    "event Add 3",
    "accepted Open Dirty { bytes = 3 }",
    "event Add 4",
    "accepted Open Dirty { bytes = 7 }",
    "event Close",
    "refused Denied Busy",
    "event Save",
    "accepted Open Dirty { bytes = 7 }",
    "internal event Saved 7",
    "accepted Open Clean { bytes = 7 }",
    "event Close",
    "accepted Closed { bytes = 7 }",
    "event Save",
    "refused Terminal",
];

const SPIN: &str = "module Main exposing (main)

spin : Int -> Int -> Int
let rec spin n total =
  if n == 0 then total
  else spin (n - 1) (total + 1)

main : Unit -> Unit
let main () =
  let _ = spin (-1) 0
  ()
";

#[derive(Default)]
struct Events(Mutex<Vec<String>>);

impl AttachDiagnosticSink for Events {
    fn on_event(&self, event: &AttachDiagnosticEvent) {
        self.0.lock().expect("the events").push(event.to_string());
    }
}

struct Client {
    reader: BufReader<TcpStream>,
    writer: TcpStream,
    next: u64,
}

type Answer = Result<Value, String>;

impl Client {
    fn connect(at: &(SocketAddr, PathBuf)) -> Self {
        let token = fs::read_to_string(&at.1).expect("the token");
        let writer = TcpStream::connect(at.0).expect("connect");
        let reader = BufReader::new(writer.try_clone().expect("the other end"));
        let mut client = Self {
            reader,
            writer,
            next: 0,
        };
        client
            .call("auth", &json!({ "token": token.trim() }))
            .expect("a client with the token");
        client
    }

    fn send(&mut self, method: &str, params: &Value) -> u64 {
        self.next += 1;
        let frame = json!({ "id": self.next, "method": method, "params": params });
        // What a server that is gone does not take has no answer either.
        let _ = write_json_frame(&mut self.writer, &frame);
        self.next
    }

    fn answer(&mut self, id: u64) -> Answer {
        loop {
            // A server that ends may leave a request unread, which resets
            // the connection.
            let frame: Value =
                (read_json_frame(&mut self.reader).ok().flatten()).ok_or("the server is gone")?;
            if frame["id"] == id {
                return match frame.get("error") {
                    Some(error) => Err(error["message"].as_str().expect("why").to_owned()),
                    None => Ok(frame["result"].clone()),
                };
            }
        }
    }

    fn call(&mut self, method: &str, params: &Value) -> Answer {
        let id = self.send(method, params);
        self.answer(id)
    }

    /// Asks for control and a stop at each step before `main` runs: the
    /// connection itself answers `auth`, after it has queued both.
    fn claim_steps(&mut self) {
        self.send("debug/claim", &json!({}));
        let machine = json!({ "Machine": { "module": "Main", "refused": false } });
        self.send("debug/command", &json!({ "command": { "Break": machine } }));
        self.call("auth", &json!({})).expect("queued");
    }

    fn command(&mut self, command: &Value) -> Answer {
        self.call("debug/command", &json!({ "command": command }))
    }

    /// The report of the next stop, or why there is none.
    fn stopped(&mut self) -> Result<String, String> {
        loop {
            let answer = self.call("debug/state", &json!({}))?;
            if let Some(report) = answer["state"]["Paused"]["report"].as_str() {
                return Ok(report.to_owned());
            }
            thread::sleep(Duration::from_millis(1));
        }
    }

    /// Every stop until the program ends.
    fn stops(&mut self) -> Vec<String> {
        let mut stops = Vec::new();
        while let Ok(report) = self.stopped() {
            stops.push(report);
            self.command(&json!({ "Resume": "Continue" }))
                .expect("the program goes on");
        }
        stops
    }
}

struct Ran {
    stdout: String,
    status: Result<(), String>,
    events: Vec<String>,
}

/// Runs `main` of `source` with `client`, which `main` waits for: it starts
/// once the client says so.
fn run<T: Send>(
    compiled: &Compiled,
    tier: ExecutionTier,
    config: impl FnOnce(AttachConfig) -> AttachConfig,
    client: impl FnOnce(Client, mpsc::Sender<()>, Handles) -> T + Send,
) -> (Ran, T) {
    let events = Arc::new(Events::default());
    let sources = vec![AttachSource {
        module: "Main".to_owned(),
        file: compiled.file,
        path: "src/Main.fl".to_owned(),
        starts: compiled.line_starts.clone(),
    }];
    let settings = AttachConfig::tcp("127.0.0.1:0", None)
        .with_diagnostics(Arc::<Events>::clone(&events))
        .with_sources(sources);
    let server = AttachServer::bind(config(settings)).expect("bind");
    let (addr, token) = server.endpoint().tcp_info().expect("a TCP endpoint");
    let at = (addr, token.to_path_buf());
    let handles = Handles {
        at: at.clone(),
        control: server.control_switch(),
        interrupt: Arc::new(AtomicBool::new(false)),
    };
    let interrupt = Arc::clone(&handles.interrupt);
    let (ready, begin) = mpsc::channel();
    thread::scope(|scope| {
        let client = scope.spawn(move || client(Client::connect(&at), ready, handles));
        begin.recv().expect("the client is ready");
        let mut session: VmSession = session(compiled, tier);
        let main = Name::new("Main", "main");
        let live = Name::new("Host", "live");
        let root = (compiled
            .program
            .globals
            .iter()
            .any(|global| global.name == live))
        .then_some(&live);
        let outcome =
            session.run_main_with_attach(&main, root, &server, None, None, Some(interrupt));
        let (stdout, _, status) = session.finish_main_outcome(outcome);
        drop(server);
        let told = client.join().expect("the client");
        let events = events.0.lock().expect("the events").clone();
        let ran = Ran {
            stdout,
            status,
            events,
        };
        (ran, told)
    })
}

/// What the host of the program holds.
struct Handles {
    at: (SocketAddr, PathBuf),
    control: Arc<AtomicBool>,
    interrupt: Arc<AtomicBool>,
}

/// The output of `main` without a controller.
fn free(compiled: &Compiled, tier: ExecutionTier) -> String {
    let same = |config| config;
    let (ran, ()) = run(compiled, tier, same, |_, ready, _| {
        ready.send(()).expect("start");
    });
    assert_eq!(ran.status, Ok(()));
    ran.stdout
}

#[test]
fn a_controlled_run_decides_and_prints_what_a_free_one_does() {
    let compiled = compile(DESK);
    for tier in TIERS {
        let expected = free(&compiled, tier);
        assert!(expected.contains("again 7\nkeep 7\n"), "{expected}");
        let (ran, stops) = run(
            &compiled,
            tier,
            |config| config,
            |mut client, ready, _| {
                client.claim_steps();
                ready.send(()).expect("start");
                client.stops()
            },
        );
        assert_eq!(ran.stdout, expected, "{tier:?}");
        assert_eq!(ran.status, Ok(()));
        let told: Vec<&str> = (stops.iter())
            .map(|stop| {
                let lines = || stop.lines().map(str::trim);
                let decided =
                    |line: &&str| line.starts_with("accepted") || line.starts_with("refused");
                (lines().find(decided))
                    .or(lines().nth(1))
                    .unwrap_or_default()
            })
            .collect();
        assert_eq!(told, STEPS, "{tier:?}");
        assert!(stops[0].contains("(src/Main.fl:13)"), "{}", stops[0]);
        assert!(
            stops[3].ends_with("by the rule at src/Main.fl:29"),
            "{}",
            stops[3]
        );
        let ended = "[flick-attach] control ended: the program ended";
        assert!(
            ran.events.iter().any(|event| event == ended),
            "{:?}",
            ran.events
        );
    }
}

#[test]
fn a_program_runs_on_when_its_controller_leaves_at_a_stop() {
    let compiled = compile(DESK);
    for tier in TIERS {
        let expected = free(&compiled, tier);
        let (ran, ()) = run(
            &compiled,
            tier,
            |config| config,
            |mut client, ready, _| {
                client.claim_steps();
                ready.send(()).expect("start");
                for _ in 0..3 {
                    client.stopped().expect("a stop");
                    (client.command(&json!({ "Resume": "Continue" }))).expect("goes on");
                }
                client.stopped().expect("a stop");
            },
        );
        assert_eq!(ran.stdout, expected, "{tier:?}");
        let ended = "[flick-attach] control ended: its client left";
        assert!(
            ran.events.iter().any(|event| event == ended),
            "{:?}",
            ran.events
        );
    }
}

#[test]
fn a_program_that_withdraws_control_runs_on_and_gives_none() {
    let compiled = compile(SPIN);
    for tier in TIERS {
        let (ran, told) = run(
            &compiled,
            tier,
            |config| config,
            |mut client, ready, host| {
                ready.send(()).expect("start");
                let claimed = client.call("debug/claim", &json!({})).expect("control");
                assert_eq!(claimed["lines"], true);
                assert_eq!(claimed["machines"], json!([]));
                client.command(&json!("Pause")).expect("a pause");
                let paused = client.stopped().expect("a stop");
                host.control.store(false, Ordering::Release);
                let lost = client.stopped();
                let command = client.command(&json!("Breaks"));
                let claim = client.call("debug/claim", &json!({}));
                let state = client.call("debug/state", &json!({}));
                host.interrupt.store(true, Ordering::Release);
                (paused, lost, command, claim, state)
            },
        );
        let (paused, lost, command, claim, state) = told;
        assert!(paused.starts_with("stopped in "), "{paused}");
        let withdrawn = "the control of the program ended: the program withdrew it";
        assert_eq!(lost, Err(withdrawn.to_owned()));
        assert_eq!(command, Err("claim control first".to_owned()));
        assert_eq!(
            claim,
            Err("this program lets no client control it".to_owned())
        );
        assert_eq!(state.expect("the state")["state"], "Running");
        assert!(ran.status.is_err(), "it was interrupted: {:?}", ran.status);
    }
}

#[test]
fn a_pause_without_a_command_ends_after_the_limit() {
    let compiled = compile(DESK);
    let expected = free(&compiled, ExecutionTier::Engine);
    let short = |config: AttachConfig| config.with_pause_limit(Duration::from_millis(400));
    let (ran, ()) = run(
        &compiled,
        ExecutionTier::Engine,
        short,
        |mut client, ready, _| {
            client.claim_steps();
            ready.send(()).expect("start");
            client.stopped().expect("a stop");
            while client.stopped().is_ok() {}
        },
    );
    assert_eq!(ran.stdout, expected);
    let ended = "[flick-attach] control ended: no command came for";
    assert!(
        ran.events.iter().any(|event| event.starts_with(ended)),
        "{:?}",
        ran.events
    );
}

#[test]
fn a_program_asked_to_end_does_not_wait_for_its_controller() {
    let compiled = compile(DESK);
    for tier in TIERS {
        let (ran, ()) = run(
            &compiled,
            tier,
            |config| config,
            |mut client, ready, host| {
                client.claim_steps();
                ready.send(()).expect("start");
                client.stopped().expect("a stop");
                host.interrupt.store(true, Ordering::Release);
                // The connection stays open until the program has ended.
                while client.stopped().is_ok() {}
            },
        );
        assert!(ran.status.is_err(), "{tier:?}: {:?}", ran.status);
        let ended = "[flick-attach] control ended: the program was asked to end";
        assert!(
            ran.events.iter().any(|event| event == ended),
            "{:?}",
            ran.events
        );
    }
}

#[test]
fn only_the_client_that_claimed_control_has_it() {
    let compiled = compile(SPIN);
    let refused = |config: AttachConfig| config.with_control(false);
    let (_, ()) = run(
        &compiled,
        ExecutionTier::Engine,
        refused,
        |mut client, ready, host| {
            ready.send(()).expect("start");
            let claim = client.call("debug/claim", &json!({}));
            assert_eq!(
                claim,
                Err("this program lets no client control it".to_owned())
            );
            let pause = client.command(&json!("Pause"));
            assert_eq!(pause, Err("claim control first".to_owned()));
            host.control.store(true, Ordering::Release);
            client.call("debug/claim", &json!({})).expect("control");
            let mut other = TcpStream::connect(host.at.0).expect("connect");
            let frame: Value = read_json_frame(&mut BufReader::new(&mut other))
                .expect("read the refusal")
                .expect("a refusal");
            assert_eq!(frame["error"]["message"], "attach session already active");
            let release = client.call("debug/release", &json!({})).expect("release");
            assert_eq!(release["state"], "Running");
            host.interrupt.store(true, Ordering::Release);
        },
    );
}

#[test]
fn a_paused_program_steps_shows_its_values_and_answers_requests() {
    let compiled = compile(SPIN);
    for tier in TIERS {
        run(
            &compiled,
            tier,
            |config| config,
            |mut client, ready, host| {
                ready.send(()).expect("start");
                client.call("debug/claim", &json!({})).expect("control");
                let line =
                    |line: u32| json!({ "Break": { "Line": { "file": "Main.fl", "line": line } } });
                let set = client.command(&line(5)).expect("a line");
                assert_eq!(set["output"], "breakpoint 1 at Main.fl:5");
                let other = json!({ "Break": { "Line": { "file": "Other.fl", "line": 1 } } });
                let unknown = client.command(&other);
                assert_eq!(
                    unknown,
                    Err("no module of the program was read from `Other.fl`".to_owned())
                );
                let first = client.stopped().expect("a stop");
                assert!(
                    first.starts_with("stopped at breakpoint 1 in Main.spin"),
                    "{first}"
                );
                let locals = client.command(&json!("Locals")).expect("the values");
                let locals = locals["output"].as_str().expect("values").to_owned();
                assert!(locals.contains("total = "), "{locals}");
                client.command(&json!({ "Delete": 1 })).expect("deleted");
                client
                    .command(&json!({ "Resume": "Next" }))
                    .expect("a step");
                let next = client.stopped().expect("a stop");
                assert!(next.contains("src/Main.fl:6"), "{next}");
                let globals = client.call("listGlobals", &json!({})).expect("an answer");
                assert!(globals["globals"].is_array());
                let abort = client.command(&json!("Abort"));
                assert!(abort.is_err_and(|why| why.contains("`:continue`")));
                client
                    .command(&json!({ "Resume": "Continue" }))
                    .expect("goes on");
                let step = client.command(&json!({ "Resume": "Step" }));
                assert_eq!(step, Err("the program is not paused".to_owned()));
                host.interrupt.store(true, Ordering::Release);
            },
        );
    }
}
