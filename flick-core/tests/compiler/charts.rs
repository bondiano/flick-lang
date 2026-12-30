//! Machines with states inside states and internal events: what the checking
//! tools read of them, against the same machine written flat by hand.

use std::fmt::Write as _;

use flick_core::project::Descriptions;
use flick_core::source::SourceMap;
use flick_explore::{Explored, search};

use crate::machines::compiled;
use crate::searches::findings;
use crate::specs::{read, scenarios};

/// The `Editor` of `tests/run/machine/editor.fl`, as a module.
fn editor() -> String {
    let fixture = include_str!("../../../tests/run/machine/editor.fl");
    let from = fixture.find("machine Editor {").expect("the block");
    let to = from + fixture[from..].find("\n}\n").expect("its end") + 3;
    format!(
        "module App.Upload exposing (..)

import Machine exposing (plugin machine)

{}",
        &fixture[from..to]
    )
}

const RULES: &str = r#"
spec EditorRules for Upload {
  scenario "a soft close saves, then notifies" {
    start
    expect commands [Start]
    expect phase Open.Dirty
    send Close { force = false }
    expect commands [Saved, Notified]
    send Refresh
    expect commands [Stop, Flush, Start]
    send Close { force = true }
    expect commands [Stop]
    expect phase Closed
    send Refresh expect rejected Terminal
  }
  invariant "nothing is asked for twice" on before, event, after, commands =
    match commands with
    | [Upload.Saved, Upload.Saved, ..._] -> false
    | _ -> true
}
"#;

#[test]
fn a_chart_is_read_with_the_rules_inside_its_decisions() {
    insta::assert_snapshot!(read(&editor(), RULES, |machine, reader, spec, sources| {
        let mut out = String::new();
        writeln!(out, "{:?} {:?}", machine.phases, machine.initial_phase()).expect("text");
        write!(out, "{}", scenarios(machine, reader, spec, sources)).expect("text");
        write!(out, "{}", findings(machine, reader, spec, sources)).expect("text");
        out
    }));
}
