//! Small machines, each made of a number.

use std::fmt::Write as _;

use super::Case;

/// Takes the next choice out of `n`.
fn one<'a>(rest: &mut u32, of: &[&'a str]) -> &'a str {
    // the step of a well known generator, whose higher bits are the better ones
    *rest = rest.wrapping_mul(1_103_515_245).wrapping_add(12_345);
    of[(*rest >> 16) as usize % of.len()]
}

/// Three phases with a number in each, and a step for some of their events,
/// under a condition or without. The rest is refused.
pub fn machine(seed: u32) -> Case {
    let mut rest = seed;
    let mut arms = String::new();
    for phase in ["Low", "High", "Stuck"] {
        for event in ["Go", "Add { by }", "Ask"] {
            let pick = &mut rest;
            let guard = one(
                pick,
                &["", "", " when n > 0", " when n == 1", " when n < 2"],
            );
            let by = if event == "Add { by }" { "by" } else { "1" };
            let sum = one(pick, &["n + ", "n - ", "0 + ", "n * 2 - "]);
            let to = one(pick, &["Low", "High", "High", "Stuck"]);
            let told = one(
                pick,
                &["[]", "[Told n]", "[Told 0, Told n]", "[Told (n + 1)]"],
            );
            let taken = match one(pick, &["move", "move", "move", "stay", "refuse"]) {
                "move" => format!("Accepted (Make {to} (near ({sum}{by}))) {told}"),
                "stay" => format!("Accepted (Make {phase} n) {told}"),
                _ => "Rejected (Denied (No n))".to_owned(),
            };
            writeln!(arms, "  | (Make {phase} n, {event}){guard} -> {taken}").expect("a string");
        }
    }
    let machine = format!(
        "module App.Upload exposing (..)

import Machine exposing (Decision(..), Refusal(..))

type Phase = Low | High | Stuck
type State = Make Phase Int
type Event = Go | Add {{ by : Int }} | Ask
type Command = Told Int
type Reason = No Int

near : Int -> Int
let near n = if n > 2 then 0 else if n < 0 then 2 else n

step : State -> Event -> Decision State Command Reason
let step state event = match (state, event) with
{arms}  | (Make _ _, _) -> Rejected Unhandled

let model = Machine.make {{ initial = Make Low 1; step; observe = fun (Make phase n) -> {{ phase; n }} }}
let machine = Machine.checked {{ model; publish = true }}
"
    );
    let rules = "spec Rules for Upload {
  invariant \"not two\" on state = state.n != 2
  invariant \"small steps\" on before, event, after, commands =
    after.n <= before.n + 1 || commands == []
  temporal \"gets high\" = eventually state.phase == Upload.High
  temporal \"comes back\" = state.phase == Upload.High leads_to state.phase == Upload.Low
  fairness weak Go
  explore bounded { event_domain Add.by = [1, 2] }
}
";
    Case::new(
        &format!("machine {seed}"),
        &[("Upload", machine)],
        rules.to_owned(),
    )
}
