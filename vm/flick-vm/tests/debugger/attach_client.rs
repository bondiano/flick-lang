//! A client of the attach protocol and the programs that it controls.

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

use super::debugger_support::{Compiled, session};

/// A desk whose commands are carried out in the order of the decisions, and
/// whose first commit fails and is asked for again.
pub(super) const DESK: &str = r#"module Main exposing (main)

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

pub(super) const SPIN: &str = "module Main exposing (main)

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

pub(super) struct Client {
    pub(super) reader: BufReader<TcpStream>,
    pub(super) writer: TcpStream,
    next: u64,
}

pub(super) type Answer = Result<Value, String>;

impl Client {
    fn connect(at: &(SocketAddr, PathBuf)) -> Self {
        Self::enter(at).expect("a client with the token")
    }

    /// Connects with the token, which fails while there is another client.
    pub(super) fn enter(at: &(SocketAddr, PathBuf)) -> Result<Self, String> {
        let token = fs::read_to_string(&at.1).expect("the token");
        let writer = TcpStream::connect(at.0).expect("connect");
        let reader = BufReader::new(writer.try_clone().expect("the other end"));
        let mut client = Self {
            reader,
            writer,
            next: 0,
        };
        client.call("auth", &json!({ "token": token.trim() }))?;
        Ok(client)
    }

    pub(super) fn send(&mut self, method: &str, params: &Value) -> u64 {
        self.next += 1;
        let frame = json!({ "id": self.next, "method": method, "params": params });
        // What a server that is gone does not take has no answer either.
        let _ = write_json_frame(&mut self.writer, &frame);
        self.next
    }

    pub(super) fn answer(&mut self, id: u64) -> Answer {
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

    pub(super) fn call(&mut self, method: &str, params: &Value) -> Answer {
        let id = self.send(method, params);
        self.answer(id)
    }

    /// Asks for control and a stop at each step before `main` runs: the
    /// connection itself answers `auth`, after it has queued both.
    pub(super) fn claim_steps(&mut self) {
        self.send("debug/claim", &json!({}));
        let machine = json!({ "Machine": { "module": "Main", "refused": false } });
        self.send("debug/command", &json!({ "command": { "Break": machine } }));
        self.call("auth", &json!({})).expect("queued");
    }

    pub(super) fn command(&mut self, command: &Value) -> Answer {
        self.call("debug/command", &json!({ "command": command }))
    }

    /// The report of the next stop, or why there is none.
    pub(super) fn stopped(&mut self) -> Result<String, String> {
        loop {
            let answer = self.call("debug/state", &json!({}))?;
            if let Some(report) = answer["state"]["Paused"]["report"].as_str() {
                return Ok(report.to_owned());
            }
            thread::sleep(Duration::from_millis(1));
        }
    }

    /// Every stop until the program ends.
    pub(super) fn stops(&mut self) -> Vec<String> {
        let mut stops = Vec::new();
        while let Ok(report) = self.stopped() {
            stops.push(report);
            self.command(&json!({ "Resume": "Continue" }))
                .expect("the program goes on");
        }
        stops
    }
}

pub(super) struct Ran {
    pub(super) stdout: String,
    pub(super) status: Result<(), String>,
    pub(super) events: Vec<String>,
}

/// Runs `main` of `source` with `client`, which `main` waits for: it starts
/// once the client says so.
pub(super) fn run<T: Send>(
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
        digest: "0a".to_owned(),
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
        let ends = EndsWithClient(Arc::clone(&interrupt));
        let client = scope.spawn(move || {
            let _ends = ends;
            client(Client::connect(&at), ready, handles)
        });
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

/// Ends a program without an end of its own when its client fails.
struct EndsWithClient(Arc<AtomicBool>);

impl Drop for EndsWithClient {
    fn drop(&mut self) {
        if thread::panicking() {
            self.0.store(true, Ordering::Release);
        }
    }
}

/// What the host of the program holds.
pub(super) struct Handles {
    pub(super) at: (SocketAddr, PathBuf),
    pub(super) control: Arc<AtomicBool>,
    pub(super) interrupt: Arc<AtomicBool>,
}

/// The output of `main` without a controller.
pub(super) fn free(compiled: &Compiled, tier: ExecutionTier) -> String {
    let same = |config| config;
    let (ran, ()) = run(compiled, tier, same, |_, ready, _| {
        ready.send(()).expect("start");
    });
    assert_eq!(ran.status, Ok(()));
    ran.stdout
}
