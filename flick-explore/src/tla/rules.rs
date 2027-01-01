//! The steps of a module as the rules of the program: what it makes of each
//! input, in terms of a state that TLC has found.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use flick_spec::{Channel, Reader, Term};

use super::value::computed;
use super::{Steps, Stops};
use crate::explored::Explored;

/// An `Int` has 32 bits, as a number of TLC, which stops at a larger one.
const WHOLE: &str = "\\* The sum of two `Int`, which wraps around.
Plus(a, b) ==
  IF b > 0 /\\ a > 2147483647 - b THEN (a - 2147483647 - 1) + (b - 2147483647 - 1)
  ELSE IF b < 0 /\\ a < (-2147483647 - 1) - b THEN (a + 2147483647 + 1) + (b + 2147483647 + 1)
  ELSE a + b

Minus(a, b) == IF b = -2147483647 - 1 THEN Plus(a, b) ELSE Plus(a, -b)
";

pub fn steps(
    model: Explored<'_>,
    reader: &mut Reader<'_>,
    inputs: &[(Channel, Term)],
    names: &dyn Fn(&Term) -> String,
    depth: Option<usize>,
    view: &Term,
) -> Steps {
    let mut given =
        format!("{WHOLE}\n\\* What the program makes of each input in the state `s`.\n");
    let mut stops = Vec::new();
    let mut add = |reader: &Reader<'_>, name: &str, term: &Term, input: Option<usize>| {
        let (text, whys) = computed(reader, term, "s", model.initial());
        writeln!(given, "{name}(s) ==\n  {text}\n").expect("a string");
        if !whys.is_empty() {
            stops.push(Stops { input, whys });
        }
    };
    let mut cases = Vec::new();
    // the way to read the code for one input of an action serves the others
    let mut ways = BTreeMap::new();
    for (i, (channel, input)) in (1..).zip(inputs) {
        let from = ways.entry(names(input)).or_default();
        let rule = model.rule_for(reader, from, *channel, input);
        add(reader, &format!("Decide_{i}"), &rule, Some(i));
        cases.push(format!("i = {i} -> Decide_{i}(s)"));
    }
    add(reader, "Shows", view, None);
    add(reader, "First", model.initial(), None);
    if cases.is_empty() {
        cases.push("FALSE -> <<>>".to_owned());
    }
    let cases = cases.join("\n  [] ");
    writeln!(given, "Decide(i, s) == CASE {cases}").expect("a string");
    let near = depth.map_or_else(String::new, |depth| {
        format!("\n  /\\ TLCGet(\"level\") <= {depth}")
    });
    let kept = |name, first: &str, next: &str| (name, first.to_owned(), next.to_owned());
    Steps {
        given,
        take: format!(
            "\\E i \\in inputs : LET made == Decide(i, state) IN{near}\n  /\\ made[1] = \"Accepted\""
        ),
        kept: vec![
            kept("state", "First(<<>>)", "made[2]"),
            kept("shown", "Shows(state)", "Shows(state')"),
            // to ask for something is a step, also where the state stays
            kept(
                "turn",
                "0",
                "IF made[2] = state /\\ made[3] # <<>> THEN 1 - turn ELSE turn",
            ),
        ],
        last: "<<shown, i, made[3]>>",
        stops,
    }
}

/// That a step leads on from each state where something has to happen, with
/// what that asks of a state.
pub fn goes_on(
    reader: &Reader<'_>,
    done: &Term,
    first: &Term,
    depth: Option<usize>,
    inputs: usize,
) -> (String, String, Vec<String>) {
    let (text, whys) = computed(reader, done, "s", first);
    // nothing was tried in a state at `max_depth`
    let far = depth.map_or_else(String::new, |depth| {
        format!("TLCGet(\"level\") > {depth} \\/ ")
    });
    (
        format!("Done(s) ==\n  {text}\n\n"),
        format!(
            "Done(state) \\/ {far}\\E i \\in 1..{inputs} :\n  LET made == Decide(i, state) IN made[1] = \"Accepted\" /\\ made[2] # state"
        ),
        whys,
    )
}
