//! `flick spec` on a machine with states inside others and internal events.

use std::fs;

use super::spec_command::{LIB, PACKAGES};
use super::spec_policy::{described, spec};
use super::spec_trace::{check, digest};
use crate::common::project;

const EDITOR: &str = "module App.Editor exposing (..)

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
";

const RULES: &str = "module App.Rules exposing (Rules)

import App.Editor as Editor
import Machine.Spec exposing (plugin spec)

spec Rules for Editor {
  scenario \"a refresh starts the work again\" {
    start
    expect commands [Start]
    send Refresh
    expect commands [Stop, Flush, Start]
    expect phase Open.Dirty
    send Close { force = false }
    expect phase Closed
  }

  invariant \"never closed\" on state = state.phase != Editor.Closed
}
";

#[test]
fn spec_shows_each_rule_that_one_event_takes() {
    let manifest = format!("{LIB}{PACKAGES}");
    let files = [
        ("flick.toml", &*manifest),
        ("src/App/Editor.fl", EDITOR),
        ("src/App/Rules.fl", RULES),
    ];
    let dir = project("spec_chart", &files);
    insta::assert_snapshot!(spec(&dir, &["test"], 1)[0]);
    insta::assert_snapshot!(spec(&dir, &["verify"], 1)[0]);

    // `Notify` raises itself
    let editor = dir.join("src/App/Editor.fl");
    let endless = EDITOR.replace("stay emit Notified", "stay raise Notify");
    fs::write(&editor, endless).expect("write");
    insta::assert_snapshot!(spec(&dir, &["verify"], 1)[0]);
    let [found, _] = spec(&dir, &["verify", "--json"], 1);
    described(&found);
    fs::write(dir.join("found.json"), &found).expect("write");
    let [same, _] = spec(&dir, &["replay", "found.json"], 1);
    insta::assert_snapshot!(same);
    // and with the machine as it was
    fs::write(&editor, EDITOR).expect("write");
    let [other, _] = spec(&dir, &["replay", "found.json"], 1);
    insta::assert_snapshot!(other);
}

/// Each rule that has its say on the event is shown where the block has it.
#[test]
fn a_recorded_fault_is_compared_with_the_rules_of_the_block() {
    let manifest = format!("{LIB}{PACKAGES}");
    let editor = EDITOR.replace("microsteps = 3", "microsteps = 2");
    let files = [("flick.toml", &*manifest), ("src/App/Editor.fl", &*editor)];
    let dir = project("spec_chart_trace", &files);
    let digest = digest(&dir, "App.Editor");
    let run = |why: &str| {
        format!(
            r#"{{"format":"flick-machine-trace","version":1,"machine":{{"name":"App.Editor","digest":"{digest}"}},"adapter":{{"name":"by hand","version":"1"}}}}
{{"_tag":"Turn","_0":{{"turn":1,"input":{{"_tag":"Event","_0":{{"_tag":"Shown","_0":"Close {{ force = false }}"}}}},"decided":{{"_tag":"Refused","_0":{{"_tag":"Shown","_0":"{why}"}}}}}}}}
{{"_tag":"End","_0":{{"turns":1,"lines":1}}}}
"#
        )
    };
    let same = check(&dir, &run("StepsExceeded"), &[], 0);
    assert!(same.contains("conforms  run.trace"), "{same}");
    insta::assert_snapshot!(check(&dir, &run("QueueFull"), &[], 1));
}
