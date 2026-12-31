//! What a search makes of the types it cannot list, and of machines that are
//! too large for it. A machine written by hand may have events that no block
//! gives.

use super::searched;

/// A machine that keeps what a constructor of the payload says of itself.
fn painted(types: &str, payload: &str) -> String {
    format!(
        "module App.Upload exposing (..)

import Machine exposing (plugin machine)

{types}

machine Paint {{
  data {{ red : Bool }}
  initial Blank {{ red = false }}
  state Blank
  event Put {{ held : {payload} }}
  on Blank + Put {{ held }} -> stay {{ red = is_red held }}
  otherwise reject
}}
"
    )
}

const NEVER_RED: &str = "spec Rules for Upload {
  invariant \"never red\" on state = not state.red
}
";

fn never_red(machine: &str) -> String {
    let found = searched(machine, NEVER_RED);
    found.lines().next().unwrap_or_default().to_owned()
}

#[test]
fn a_type_whose_constructors_choose_its_arguments_is_not_listed() {
    // `Held Red` is a value of `Held (Option Color)`, and `Held None` is not
    let held = "type Color = Red | Green
type Held a =
  | Held a : Held (Option a)

is_red : Held (Option Color) -> Bool
let is_red = fun
  | Held Red -> true
  | Held Green -> false";
    let zone = "type Standard = Standard
type Daylight = Daylight
type Zone a =
  | Est : Zone Standard
  | Edt : Zone Daylight

is_red : Zone a -> Bool
let is_red = fun
  | Est -> false
  | Edt -> true";
    for (types, payload) in [(held, "Held (Option Color)"), (zone, "Zone Standard")] {
        let found = never_red(&painted(types, payload));
        assert!(
            found.contains("inconclusive") && found.contains("Put.held"),
            "{payload}: {found}"
        );
    }
}

#[test]
fn a_type_that_grows_inside_itself_is_not_listed() {
    for order in [
        "Nest (Nested (Option a)) | Flat a",
        "Flat a | Nest (Nested (Option a))",
    ] {
        let types = format!(
            "type Nested a = {order}

is_red : Nested Bool -> Bool
let is_red = fun
  | Flat red -> red
  | Nest _ -> false"
        );
        let found = never_red(&painted(&types, "Nested Bool"));
        assert!(found.contains("inconclusive"), "{order}: {found}");
    }
}

#[test]
fn inputs_that_cannot_be_listed_leave_a_search_open() {
    let hand = "module App.Upload exposing (..)

import Machine exposing (Decision(..))

type Phase = Idle | Broken
type State = Make Phase
type Event =
  | Go : Event
  | Note a : Event

step : State -> Event -> Decision State Never Never
let step _ _ = Accepted (Make Broken) []

let model = Machine.make { initial = Make Idle; step; observe = fun (Make phase) -> { phase } }
let machine = Machine.checked { model; publish = true }
";
    let rules = r#"
is_idle : Upload.Phase -> Bool
let is_idle phase = match phase with
  | Upload.Idle -> true
  | Upload.Broken -> false

spec Rules for Upload {
  invariant "never broken" on state = is_idle state.phase
  invariant "any" on state = true
}
"#;
    insta::assert_snapshot!(searched(hand, rules));
}

#[test]
fn an_input_that_cannot_come_hides_nothing() {
    let halted = "module App.Upload exposing (..)

import Machine exposing (plugin machine)

machine Halted {
  data { on : Bool }
  initial Kept { on = false }
  state Kept
  event Turn | Halt { why : Never } | Stop Never
  on Kept + Turn -> stay { on = not data.on }
  otherwise reject
}
";
    let rules = "spec Rules for Upload {
  invariant \"any\" on state = true
}
";
    insta::assert_snapshot!(searched(halted, rules));
}

#[test]
fn a_search_says_that_the_values_are_too_many() {
    let pair = "module App.Upload exposing (..)

import Machine exposing (plugin machine)

machine Pair {
  data { sum : Int }
  initial Kept { sum = 0 }
  state Kept
  event Put { a : Int; b : Int }
  on Kept + Put { a; b } -> stay { sum = a + b }
  otherwise reject
}
";
    let many: Vec<_> = (0..33).map(|n| n.to_string()).collect();
    let many = many.join(", ");
    let rules = format!(
        "spec Rules for Upload {{
  invariant \"small\" on state = state.sum < 99
  explore bounded {{
    event_domain Put.a = [{many}]
    event_domain Put.b = [{many}]
  }}
}}
"
    );
    insta::assert_snapshot!(searched(pair, &rules));
}

/// The states of these machines grow with each step.
#[test]
fn a_search_stops_at_states_that_are_too_large() {
    let (text, twice) = ("\"a\"", "data.log ++ data.log");
    let more_room = "  explore bounded { max_states 100000 }\n";
    for (ty, first, more, limits) in [
        ("String", text, twice, ""),
        ("Log", "Empty", "Entry 1 data.log", ""),
        ("String", text, twice, more_room),
    ] {
        let growing = format!(
            "module App.Upload exposing (..)

import Machine exposing (plugin machine)

type Log = Empty | Entry Int Log

machine Growing {{
  data {{ log : {ty} }}
  initial Kept {{ log = {first} }}
  state Kept
  event Add
  on Kept + Add -> stay {{ log = {more} }}
  otherwise reject
}}
"
        );
        let rules =
            format!("spec Rules for Upload {{\n  invariant \"any\" on state = true\n{limits}}}\n");
        let found = searched(&growing, &rules);
        insta::assert_snapshot!(found);
    }
}

#[test]
fn code_that_one_state_does_not_know_hides_no_fault_of_another() {
    let counter = "module App.Upload exposing (..)

import Machine exposing (plugin machine)

machine Counter {
  data { n : Int }
  initial Counting { n = 0 }
  state Counting
  event Go
  on Counting + Go when data.n < 2 -> stay { n = data.n + 1 }
  otherwise reject
}
";
    let rules = r#"spec Rules for Upload {
  invariant "none" on state =
    if state.n == 0 then Int.bit_xor state.n 0 == 0 else state.n < 1
  invariant "unknown at first" on state =
    if state.n == 0 then Int.bit_xor state.n 0 == 0 else state.n < 9
}
"#;
    insta::assert_snapshot!(searched(counter, rules));
}
