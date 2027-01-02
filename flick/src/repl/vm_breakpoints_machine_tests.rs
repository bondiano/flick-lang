//! `:break machine` in the terminal REPL, over a project with a `machine`
//! block.

use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::{env, fs, process};

use flick_core::repl::PrintOptions;

use super::debug_command::parse;
use super::engine::{EngineResponse, ReloadMode, ReloadOutcome, ReplEngine};
use super::vm_engine::VmReplEngine;
use super::vm_project::ProjectContext;

const DOOR: &str = "module Shop.Door exposing (Event(..), initial, step, pushed, walk)

import Console
import Host
import List
import Machine exposing (plugin machine)

machine Door {
  data { turns : Int }
  initial Shut { turns = 0 }
  state Shut | Ajar
  event Push | Pull Int
  command Creak | Slam Int
  reason Stuck
  on Shut + Push -> Ajar { turns = data.turns + 1 } emit Creak emit Slam data.turns
  on Shut + Pull n when n > 1 -> reject Stuck
  otherwise reject
}

after : Event -> State ->{Host.Console} State
let after event state = match step state event with
  | Machine.Accepted next commands ->
    Console.log (show (List.length commands))
    next
  | Machine.Rejected _ ->
    Console.log \"refused\"
    state

pushed : Unit -> Machine.Decision State Command Reason
let pushed () = step initial Push

walk : Unit ->{Host.Console} Int
let walk () =
  let state = initial |> after (Pull 2) |> after Push |> after Push
  (observe state).turns
";

fn command(engine: &mut VmReplEngine, input: &str) -> EngineResponse {
    let interrupt = Arc::new(AtomicBool::new(false));
    if !input.starts_with(':') {
        return engine.eval(input, interrupt);
    }
    let (cmd, rest) = input.split_once(' ').unwrap_or((input, ""));
    let command = parse(cmd, rest).expect("a debugger command");
    engine.debugger(command.expect("a valid command"), interrupt)
}

/// What a phrase or a command prints: its output, then its result.
fn ok(engine: &mut VmReplEngine, input: &str) -> String {
    match command(engine, input) {
        EngineResponse::Output { stdout, result } => stdout + &result.unwrap_or_default(),
        other => panic!("`{input}` failed: {other:?}"),
    }
}

fn refused(engine: &mut VmReplEngine, input: &str) -> String {
    match command(engine, input) {
        EngineResponse::Error { message, .. } => message,
        other => panic!("`{input}` is refused: {other:?}"),
    }
}

/// A project whose module `Shop.Door` is `source`, and a REPL that loaded it.
fn project(name: &str, source: &str) -> (PathBuf, VmReplEngine) {
    let dir = env::temp_dir().join(format!("flick-repl-{name}-{}", process::id()));
    fs::create_dir_all(dir.join("src/Shop")).expect("a temp dir");
    let manifest = "schema-version = 1\n\n[project]\nkind = \"lib\"\n\n[dependencies]\nstd = \"0.5.0\"\nmachine = \"0.5.0\"\n";
    fs::write(dir.join("flick.toml"), manifest).expect("write flick.toml");
    write(&dir, source);
    let project = ProjectContext {
        start_dir: dir.clone(),
        ..ProjectContext::default()
    };
    let engine = VmReplEngine::with_project(PrintOptions::plain(), project);
    (dir, engine)
}

fn write(dir: &Path, source: &str) {
    fs::write(dir.join("src/Shop/Door.fl"), source).expect("write Door.fl");
}

#[test]
fn a_machine_breakpoint_tells_a_step_and_its_decision() {
    let (dir, mut engine) = project("machine", DOOR);
    ok(&mut engine, "import Shop.Door as Door");
    let plain = ok(&mut engine, "Door.walk ()");
    assert_eq!(plain, "refused\n2\nrefused\n1 : Int");
    assert_eq!(
        refused(&mut engine, ":break machine Shop"),
        "no code in `Shop` decides the steps of a machine"
    );
    assert_eq!(
        ok(&mut engine, ":break machine Door"),
        "breakpoint 1 on steps of machine Shop.Door"
    );
    assert_eq!(
        ok(&mut engine, "Door.step Door.initial Door.Push"),
        "stopped at breakpoint 1 before a step of Shop.Door (src/Shop/Door.fl:8)
  event Push
  state Shut { turns = 0 }"
    );
    assert_eq!(engine.debug_location().as_deref(), Some("Shop.Door.step:8"));
    assert_eq!(
        ok(&mut engine, ":next"),
        "stopped at breakpoint 1 after a step of Shop.Door (src/Shop/Door.fl:8)
  event Push
  state Shut { turns = 0 }
  accepted Ajar { turns = 1 }
  commands Creak, Slam 0
  by the rule at src/Shop/Door.fl:15"
    );
    let value = ok(&mut engine, ":continue");
    assert!(value.starts_with("Accepted "), "{value}");

    // a call that names its event, which a release build would leave no step of
    let pushed = ok(&mut engine, "Door.pushed ()");
    assert!(pushed.starts_with("stopped at breakpoint 1"), "{pushed}");
    ok(&mut engine, ":continue");
    ok(&mut engine, ":continue");

    ok(&mut engine, ":delete 1");
    assert_eq!(
        ok(&mut engine, ":break machine Shop.Door refused"),
        "breakpoint 2 on refusals of machine Shop.Door"
    );
    assert_eq!(
        ok(&mut engine, "Door.walk ()"),
        "stopped at breakpoint 2 after a step of Shop.Door (src/Shop/Door.fl:8)
  event Pull 2
  state Shut { turns = 0 }
  refused Denied Stuck
  by the rule at src/Shop/Door.fl:16"
    );
    assert_eq!(
        ok(&mut engine, ":continue"),
        "refused\n2\nstopped at breakpoint 2 after a step of Shop.Door (src/Shop/Door.fl:8)
  event Push
  state Ajar { turns = 1 }
  refused Unhandled"
    );
    assert_eq!(
        ok(&mut engine, ":continue"),
        "refused\n1 : Int",
        "with what it printed before, the output of the plain run"
    );
    engine.shutdown().expect("no leaked VM roots");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn a_machine_breakpoint_survives_a_reload_or_is_reported_dropped() {
    let (dir, mut engine) = project("machine-reload", DOOR);
    ok(&mut engine, "import Shop.Door as Door");
    ok(&mut engine, ":break machine Shop.Door refused");
    let reload = |engine: &mut VmReplEngine| match engine.reload(ReloadMode::HotSwap) {
        ReloadOutcome::NeedsConfirmation { .. } => engine.reload(ReloadMode::ForceFull),
        other => other,
    };

    write(
        &dir,
        &DOOR.replace("n > 1 -> reject Stuck", "n > 2 -> reject Stuck"),
    );
    let outcome = reload(&mut engine);
    assert!(
        matches!(outcome, ReloadOutcome::HotSwapped { .. }),
        "{outcome:?}"
    );
    let stop = ok(&mut engine, "Door.walk ()");
    assert!(stop.contains("\n  refused GuardFailed\n"), "{stop}");
    command(&mut engine, ":abort");

    write(
        &dir,
        "module Shop.Door exposing (step)\n\nstep : Int -> Int -> Int\nlet step state input = state + input\n",
    );
    let outcome = reload(&mut engine);
    let ReloadOutcome::FullReloaded { notices, .. } = &outcome else {
        panic!("a full reload: {outcome:?}");
    };
    let dropped = "dropped breakpoint 1 on refusals of machine Shop.Door: no code in `Shop.Door` decides the steps of a machine";
    assert!(notices.iter().any(|n| n == dropped), "{notices:?}");
    assert_eq!(ok(&mut engine, ":breaks"), "no breakpoints");
    engine.shutdown().expect("no leaked VM roots");
    let _ = fs::remove_dir_all(&dir);
}

/// A module whose value keeps the code of the machine it was made from, as
/// one that shows the machine to a page does.
const USE: &str = "module Shop.Use exposing (machine, pull)

import Machine
import Shop.Door as Door

machine : Machine.Model Door.State Door.Event Door.Command Door.Reason Door.View
let machine = Machine.map_view identity Door.model

pull : Int -> Bool
let pull n = match Door.step Door.initial (Door.Pull n) with
  | Machine.Accepted _ _ -> true
  | Machine.Rejected _ -> false
";

#[test]
fn a_machine_breakpoint_follows_a_reload_while_a_value_holds_old_code() {
    let exposed = "State, Command, Reason, View, initial, model, step";
    let door = DOOR.replace("initial, step", exposed);
    let (dir, mut engine) = project("machine-held", &door);
    fs::write(dir.join("src/Shop/Use.fl"), USE).expect("write Use.fl");
    ok(&mut engine, "import Shop.Use as Use");
    ok(&mut engine, "import Shop.Door as Door");
    ok(&mut engine, "let held = Door.step");
    ok(&mut engine, ":break machine Shop.Door refused");
    // The reason at the one stop of the phrase, and what the phrase gives.
    let refusal = |engine: &mut VmReplEngine, phrase: &str| {
        let stop = ok(engine, phrase);
        let reason = stop
            .lines()
            .find_map(|line| line.strip_prefix("  refused "));
        (reason.unwrap_or(&stop).to_owned(), ok(engine, ":continue"))
    };
    let refused = |reason: &str| (reason.to_owned(), "false : Bool".to_owned());
    assert_eq!(refusal(&mut engine, "Use.pull 2"), refused("Denied Stuck"));

    write(&dir, &door.replace("when n > 1 ->", "when n > 2 ->"));
    let outcome = engine.reload(ReloadMode::HotSwap);
    assert!(
        matches!(outcome, ReloadOutcome::HotSwapped { .. }),
        "{outcome:?}"
    );
    assert_eq!(refusal(&mut engine, "Use.pull 2"), refused("GuardFailed"));
    let (reason, _) = refusal(&mut engine, "held Door.initial (Door.Pull 2)");
    assert_eq!(reason, "Denied Stuck", "the code it holds");
    ok(&mut engine, ":delete 1");
    ok(&mut engine, ":break machine Shop.Door refused");
    assert_eq!(refusal(&mut engine, "Use.pull 2"), refused("GuardFailed"));
    engine.shutdown().expect("no leaked VM roots");
    let _ = fs::remove_dir_all(&dir);
}
