//! `flick repl --attach` stops a running service, looks at it, changes it at
//! the stop and lets it run on.

use std::fs;
use std::path::Path;
use std::process::{Command, Output};
use std::time::Duration;

use super::harness::{RunningServer, stderr_str, stdout_str};
use crate::common::{APP, project};

const LAMP: &str = r#"module App.Main exposing (main)

import Duration
import Effect
import Host
import Machine exposing (plugin machine)
import Platform

machine Lamp {
  data { turns : Int }
  initial Off { turns = 0 }
  event Toggle

  state Off {
    on Toggle -> On { turns = data.turns + 1 }
  }
  state On {
    on Toggle -> Off { turns = data.turns + 1 }
  }
  otherwise reject
}

label : Int -> String
let label turns = "old " ++ show turns

rest : Unit ->{Async} Unit
let rest () = match Duration.millis 5 with
  | Ok short -> Effect.sleep short
  | Err _ -> ()

run : State ->{Host.Console, Async} Unit
let rec run state =
  let next = match step state Toggle with
    | Machine.Accepted next _ -> next
    | Machine.Rejected _ -> state
  let told = label (observe next).turns
  Platform.stdout_line told
  rest ()
  if told == "stop" then () else run next

main : Unit ->{Host.Console, Async} Unit
let main () =
  Platform.stdout_line "READY"
  run initial
"#;

const WAIT: Duration = Duration::from_secs(180);

/// Runs `phrases` in a REPL attached to `at`.
fn repl(dir: &Path, at: &str, token: &Path, phrases: &[&str]) -> Output {
    let mut repl = Command::new(env!("CARGO_BIN_EXE_flick"));
    repl.args(["--offline", "repl", "--attach", at, "--attach-token-file"])
        .arg(token)
        .current_dir(dir)
        .env("NO_COLOR", "1");
    for phrase in phrases {
        repl.args(["--eval", phrase]);
    }
    repl.output().expect("run the REPL")
}

/// Runs `phrases` in a REPL attached to `at` and returns what it printed.
fn attached(dir: &Path, at: &str, token: &Path, phrases: &[&str]) -> String {
    let out = repl(dir, at, token, phrases);
    let shown = stdout_str(&out);
    assert!(out.status.success(), "{shown}\n{}", stderr_str(&out));
    shown
}

#[test]
fn a_running_service_is_stopped_at_its_machine_changed_there_and_runs_on() {
    let version = env!("CARGO_PKG_VERSION");
    let packages = "[dependencies]\n";
    let manifest = APP.replace(packages, &format!("{packages}machine = \"{version}\"\n"));
    let dir = project(
        "repl_attach_control",
        &[("flick.toml", &*manifest), ("src/App/Main.fl", LAMP)],
    );
    let xdg = dir.join("xdg");
    fs::create_dir_all(&xdg).expect("the runtime directory");
    let token = dir.join("attach.token");
    let args = [
        "--offline",
        "run",
        "--target",
        "vm",
        "--attach",
        "tcp://127.0.0.1:0",
        "--attach-token-file",
        token.to_str().expect("a UTF-8 path"),
    ];
    let mut service = RunningServer::spawn(&dir, &xdg, &args);
    let listening = service.wait_for_stderr_substr("[flick-attach] listening on tcp://", WAIT);
    let at = (listening.split("listening on ").nth(1))
        .and_then(|rest| rest.split(' ').next())
        .expect("the address")
        .to_owned();
    service.wait_for_stdout_prefix("old ", WAIT);

    let steps = [
        ":break machine App.Main",
        ":continue",
        ":stack",
        ":continue",
        ":delete 1",
        ":redef let label turns = \"new \" ++ show (turns + 0)",
        ":break label",
        ":continue",
        ":locals",
    ];
    let shown = attached(&dir, &at, &token, &steps);
    let expected = [
        "this REPL now controls the program: a stop pauses all of it, and it runs on by itself \
         after 300 s without a command",
        "breakpoint 1 on steps of machine App.Main",
        "stopped at breakpoint 1 before a step of App.Main",
        "  event Toggle",
        ">#0 App.Main.step",
        " #1 App.Main.run",
        "stopped at breakpoint 1 after a step of App.Main",
        "  accepted O",
        "  by the rule at ",
        "deleted breakpoint 1",
        "redefined label : Int -> String",
        "breakpoint 2 at App.Main.label",
        "stopped at breakpoint 2 in App.Main.label",
        "turns = ",
    ];
    let mut rest = shown.lines();
    for line in expected {
        assert!(
            rest.any(|told| told.starts_with(line)),
            "no `{line}` in its place:\n{shown}"
        );
    }

    // The REPL has left at the stop, and the service does not wait for it.
    service.wait_for_stdout_prefix("new ", WAIT);

    // A command that fails says what it did before that, and none waits for a
    // stop longer than the limit.
    let failed = [
        (":step", "the program is not paused"),
        (
            ":continue",
            "no stop came in 300ms; the program runs on; `:pause` stops it",
        ),
    ];
    for (command, why) in failed {
        let out = repl(&dir, &at, &token, &[":set timeout 300ms", command]);
        let (shown, told) = (stdout_str(&out), stderr_str(&out));
        assert!(!out.status.success(), "{shown}\n{told}");
        assert!(shown.contains("this REPL now controls"), "{shown}\n{told}");
        assert!(told.contains(why), "{shown}\n{told}");
    }

    let last = [
        ":pause",
        ":redef let label turns = if turns < 0 then \"\" else \"stop\"",
        ":continue",
    ];
    let shown = attached(&dir, &at, &token, &last);
    assert!(shown.contains("\nstopped "), "{shown}");
    assert!(
        shown.trim_end().ends_with("the program has ended"),
        "{shown}"
    );
    let status = service.child.wait().expect("the service");
    assert!(status.success(), "{}", service.stderr_snapshot());
}
