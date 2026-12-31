//! Refusals of a machine whose events may not settle. A program has them from
//! `try_step`, and from `model` with one more constructor around.

use super::{end, event, refused, run, text, turn, verdicts_of};

const LOOP: &str = "module App.Upload exposing (..)

import Machine exposing (plugin machine)

machine Loop {
  limits { queue = 1; microsteps = 2 }
  initial On
  state On {
    initial Low
    state Low
  }
  event Push | Stop | Ask
  internal Tick
  reason Busy
  on Low + Push -> stay raise Tick
  on Low + Tick -> stay raise Tick
  on Low + Stop -> reject Busy
  otherwise reject
}
";

#[test]
fn a_refusal_is_read_as_try_step_and_as_model_give_it() {
    let one = |input: &str, why: &str| {
        let lines = [
            run()[0].clone(),
            turn(1, &event(input), &refused(why)),
            end(1, 1),
        ];
        (why.to_owned(), text(&lines))
    };
    let files = [
        one("Push", "StepsExceeded"),
        one("Push", "Denied (Unsettled StepsExceeded)"),
        one("Stop", "Denied Busy"),
        one("Stop", "Denied (Because Busy)"),
        one("Ask", "Unhandled"),
        // and what the machine does not say
        one("Push", "QueueFull"),
        one("Stop", "StepsExceeded"),
        one("Stop", "Denied (Unsettled StepsExceeded)"),
        one("Ask", "Denied Busy"),
        one("Stop", "Banana Busy"),
        one("Stop", "Banana (Because Busy)"),
    ];
    let files = files.each_ref().map(|(why, file)| (&**why, file.clone()));
    insta::assert_snapshot!(verdicts_of(LOOP, &files));
}
