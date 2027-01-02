//! That a machine with states inside others and internal events may stand for
//! what the release optimizer makes of it: the rule of the innermost state first,
//! work on leaving and entering, and the events that wait, in their order.

use flick_core::logic::rewrite::Basis;

use super::Built;

/// The states of a page, and every event of it with the code that may not stand
/// for its step.
const EDITOR: &str = "module App.Upload exposing (..)

import Machine exposing (plugin machine)

machine Editor {
  limits { queue = 2; microsteps = 3 }
  initial Open
  terminal Closed
  event Close { force : Bool } | Refresh
  internal Save | Notify
  command Stop | Flush | Start | Saved | Notified

  state Open {
    initial Dirty
    state Dirty {
      entry emit Start
      exit emit Stop
    }
    on Dirty + Close { force } when force -> Closed
    on Dirty + Refresh -> reenter Dirty emit Flush
  }
  on Open + Close { force = _ } -> stay raise Save raise Notify
  on Open + Save -> stay emit Saved
  on Open + Notify -> stay emit Notified
  otherwise reject
}

type alias Answer = Machine.Decision State Command Reason

asked : State -> Event -> Answer
let asked state event = step state event

refreshed : State -> Answer
let refreshed state = step state Refresh

closed : State -> Bool -> Answer
let closed state force = step state (Close { force })

/// The state around has its say first.
outer_first : State -> Bool -> Answer
let outer_first state force = match step state (Close { force = false }) with
  | Machine.Accepted next commands -> Machine.Accepted next commands
  | _ -> step state (Close { force })

no_exit : State -> Answer
let no_exit state = match step state Refresh with
  | Machine.Accepted next [Stop, ...commands] -> Machine.Accepted next commands
  | other -> other

last_first : State -> Bool -> Answer
let last_first state force = match step state (Close { force }) with
  | Machine.Accepted next [Saved, Notified] -> Machine.Accepted next [Notified, Saved]
  | other -> other

/// The commands so far are sent before the last event has settled.
early : State -> Bool -> Answer
let early state force = match step state (Close { force }) with
  | Machine.Accepted next [Saved, ..._] -> Machine.Accepted next [Saved]
  | other -> other

no_refusal : State -> Answer
let no_refusal state = match step state Refresh with
  | Machine.Rejected _ -> Machine.Accepted state []
  | other -> other
";

#[test]
fn a_chart_is_checked_where_it_comes_to_rest() {
    let editor = Built::new(EDITOR);
    for (function, runs) in [("asked", 6), ("refreshed", 2), ("closed", 4), ("step", 6)] {
        let optimized = editor.optimized(function);
        let claims = editor.ask(function, &optimized);
        let claims = claims.unwrap_or_else(|why| panic!("{function}: {why}"));
        assert_eq!(claims[0].basis, Basis::Steps(runs), "{function}");
    }
    let said = [
        ("closed", "outer_first"),
        ("refreshed", "no_exit"),
        ("closed", "last_first"),
        ("closed", "early"),
        ("refreshed", "no_refusal"),
    ]
    .map(|(function, candidate)| format!("{candidate}: {}", editor.stands(function, candidate)));
    insta::assert_snapshot!(said.join("\n"));
}

/// Two events wait and three rules run, which is what the limits let. With one
/// less of either the same input has another answer, and the code that settles
/// may not stand for it.
#[test]
fn a_limit_is_a_part_of_the_answer() {
    for (limits, fault) in [
        ("queue = 1; microsteps = 3", "QueueFull"),
        ("queue = 2; microsteps = 2", "StepsExceeded"),
    ] {
        let text = EDITOR.replace("queue = 2; microsteps = 3", limits);
        // such a machine has only the step that may end in a fault
        let end = text.find("type alias Answer").expect("the block");
        let text = format!(
            "{}type alias Answer = Result Machine.Fault (Machine.Decision State Command Reason)

closed : State -> Answer
let closed state = try_step state (Close {{ force = false }})

settles : State -> Answer
let settles state = match try_step state (Close {{ force = false }}) with
  | Err _ -> Ok (Machine.Accepted state [Saved, Notified])
  | other -> other
",
            &text[..end]
        );
        let built = Built::new(&text);
        let claims = built
            .ask("closed", &built.optimized("closed"))
            .expect("the same");
        assert_eq!(claims[0].basis, Basis::Steps(2), "{limits}");
        let why = built.stands("closed", "settles");
        assert!(
            why.contains(&format!("the part gives Err {fault}, and the new one Ok")),
            "{why}"
        );
    }
}

/// The same innermost state with as many events waiting, which differ only in
/// what they carry.
const KEEPER: &str = "module App.Upload exposing (..)

import Machine exposing (plugin machine)

machine Keeper {
  limits { queue = 2; microsteps = 3 }
  data { last : Bool }
  initial Run { last = false }
  event Put Bool
  internal Keep Bool
  command Told Bool
  state Run {
    initial Down
    state Down
    on Down + Keep value when value -> stay { last = value } emit Told value
  }
  on Run + Put value -> stay raise Keep value raise Keep (not value)
  on Run + Keep value -> stay { last = value }
  otherwise reject
}

kept : State -> Bool -> Machine.Decision State Command Reason
let kept state value = step state (Put value)

/// What waits has the other value.
exchanged : State -> Bool -> Machine.Decision State Command Reason
let exchanged state value = step state (Put (not value))
";

#[test]
fn what_an_event_that_waits_carries_is_a_part_of_the_run() {
    let keeper = Built::new(KEEPER);
    let claims = keeper
        .ask("kept", &keeper.optimized("kept"))
        .expect("the same");
    assert_eq!(claims[0].basis, Basis::Steps(4));
    insta::assert_snapshot!(keeper.stands("kept", "exchanged"));
}
