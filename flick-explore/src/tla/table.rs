//! The steps of a module as a table: each state that the search reached with
//! the steps from it.

use flick_spec::{Reader, Term};

use super::Steps;
use super::value::expression;
use crate::search::{Move, Reached, Search, Stop};

/// More steps than these make a module that TLC reads for minutes.
const MOST: usize = 100_000;

/// How far the last states are from the start, when more may come after them.
/// An error says why a table would not have all that the limits allow.
pub fn depth(found: &Search) -> Result<Option<usize>, String> {
    let steps = found.reached.steps.len();
    match found.stop {
        Stop::Finished | Stop::Depth if steps > MOST => {
            Err(format!("{steps} steps, and TLC gets {MOST} at most"))
        }
        Stop::Finished => Ok(None),
        Stop::Depth => Ok(Some(found.reached.depth)),
        Stop::States => Err("more states than `max_states`".into()),
        Stop::Size => Err("states that are too large to keep them all".into()),
        Stop::Settled | Stop::Unstarted => {
            Err("a limit of `explore` that no search can have".into())
        }
    }
}

pub fn steps(reader: &Reader<'_>, reached: &Reached) -> Result<Steps, String> {
    let mut out = vec![Vec::new(); reached.states.len()];
    for step in &reached.steps {
        let commands = expression(reader, &Term::List(step.commands.clone()), "")?;
        out[step.from].push(format!(
            "<<{}, {}, {commands}>>",
            step.input + 1,
            step.to + 1
        ));
    }
    let out = out.iter().map(|steps| format!("<<{}>>", steps.join(", ")));
    let values = |all: &[Term]| -> Result<String, String> {
        let all: Vec<String> = (all.iter())
            .map(|value| expression(reader, value, ""))
            .collect::<Result<_, _>>()?;
        Ok(all.join(",\n  "))
    };
    // what the program does not show is no part of a message
    let whole = values(&reached.whole)
        .map_err(|_| "its state has a value that TLC cannot have".to_owned())?;
    let kept = |name, first: &str, next: &str| (name, first.to_owned(), next.to_owned());
    let mut all = vec![
        kept("at", "1", "Out[at][n][2]"),
        kept("state", "State[1]", "State[at']"),
        kept("shown", "Shown[1]", "Shown[at']"),
    ];
    let still = |step: &Move| step.from == step.to && !step.commands.is_empty();
    if reached.steps.iter().any(still) {
        // to ask for something is a step, also where the state stays
        let turn = "IF at' = at /\\ Out[at][n][3] # <<>> THEN 1 - turn ELSE turn";
        all.push(kept("turn", "0", turn));
    }
    Ok(Steps {
        given: format!(
            "\\* The steps from each state: the input, the next state and the commands.
Out == <<
  {}
>>

State == <<
  {}
>>

\\* What the program shows of each state.
Shown == <<
  {}
>>
",
            out.collect::<Vec<_>>().join(",\n  "),
            whole,
            values(&reached.states)?,
        ),
        take: "\\E n \\in 1..Len(Out[at]) :\n  /\\ Out[at][n][1] \\in inputs".to_owned(),
        kept: all,
        last: "<<at, n>>",
        stops: Vec::new(),
    })
}
