//! What an editor shows of a `spec` block. `^` marks the place it asks about.

use flick_core::plugin::testing;
use flick_plugin::Block;

use super::{complete, highlight, hover};

const RULES: &str = "module Main exposing (..)

import App.Door as Door
import Machine.Spec exposing (plugin spec)

spec Rules for Door {
  scenario \"another\" {
    start
    expect commands [Ring as other]
  }

  SCENARIO

  invariant \"counts\" on state = state.opened >= 0 && commands state
  explore bounded {
    LIMIT
    max_depth 8
  }
}
";

/// The block with `text` for `place`, and the offset of its `^`.
fn block(place: &str, text: &str) -> (Block, u32) {
    let source = (RULES.replace(place, text))
        .replace("SCENARIO", "")
        .replace("LIMIT", "");
    let at = source.find('^').expect("a place");
    let source = source.replacen('^', "", 1);
    let block = testing::blocks(&source).remove(0);
    let start = source.find(&*block.text).expect("the block in its module");
    (block, u32::try_from(at - start).expect("an offset"))
}

fn offered(place: &str, text: &str) -> String {
    let (block, at) = block(place, text);
    let mut labels: Vec<String> = (complete(&block, at, false).into_iter())
        .map(|c| c.label)
        .collect();
    labels.sort();
    labels.join(" ")
}

#[test]
fn a_line_is_offered_the_words_that_fit() {
    for (line, expected) in [
        ("^", "complete expect send start"),
        ("se^", "complete expect send start"),
        ("send ^", ""),
        ("send Push ^", "expect"),
        ("send Hit { force = 1 } ^", "expect"),
        ("complete other ^", ""),
        ("complete other Heard ^", "expect"),
        ("send Push expect ^", "rejected"),
        ("send Push expect rej^", "rejected"),
        (
            "send Push expect rejected ^",
            "Denied GuardFailed Terminal Unhandled",
        ),
        ("send Push expect rejected (^", "Denied"),
        ("expect ^", "commands phase"),
        ("expect commands [Ring ^", "as"),
        ("expect commands [Ring as first ^", ""),
        ("expect commands [Ring as first, ^", ""),
        ("expect commands [Ring as first, Log (1 + 2) ^", "as"),
        // the names of this scenario alone
        (
            "expect commands [Ring as first, Log 2 as second]\n    complete ^",
            "first second",
        ),
        ("expect commands [Ring as first]\n    complete first ^", ""),
        (
            "expect commands [Ring as first]\n    complete first Heard expect ^",
            "rejected",
        ),
        // the user's own code is the compiler's to complete
        ("expect state.opened == ^", ""),
        ("expect state.opened ==\n      ^", ""),
        ("send Hit { force = ^", ""),
    ] {
        let scenario = format!("scenario \"one\" {{\n    start\n    {line}\n  }}");
        assert_eq!(offered("SCENARIO", &scenario), expected, "{line}");
    }
}

#[test]
fn a_block_is_offered_its_clauses() {
    for (place, text, expected) in [
        (
            "SCENARIO",
            "^",
            "explore fairness invariant model scenario temporal",
        ),
        (
            "SCENARIO",
            "inv^",
            "explore fairness invariant model scenario temporal",
        ),
        // a system is named before anything else
        (
            "for Door {",
            "for Door {\n  ^",
            "adapter explore fairness invariant model scenario temporal",
        ),
        ("for Door {", "for Door {\n  adapter ^", ""),
        ("SCENARIO", "model ^", ""),
        ("SCENARIO", "invariant \"one\" ^", "on"),
        ("SCENARIO", "explore ^", "bounded"),
        ("SCENARIO", "temporal \"one\" ^", ""),
        (
            "SCENARIO",
            "temporal \"one\" = ^",
            "always eventually phase",
        ),
        ("SCENARIO", "temporal \"one\" = always ^", "phase"),
        ("SCENARIO", "temporal \"one\" = phase ^", ""),
        ("SCENARIO", "temporal \"one\" = phase Open ^", "leads_to or"),
        ("SCENARIO", "temporal \"one\" = always phase Open ^", "or"),
        // the user's own code, and what may follow it
        ("SCENARIO", "temporal \"one\" = state.opened > ^", ""),
        (
            "SCENARIO",
            "temporal \"one\" = state.opened > 1 ^",
            "leads_to or",
        ),
        (
            "SCENARIO",
            "temporal \"one\" = phase Open leads_to\n    ^",
            "phase",
        ),
        (
            "SCENARIO",
            "temporal \"one\" = phase Open leads_to phase Closed ^",
            "or",
        ),
        (
            "SCENARIO",
            "temporal \"one\" = phase Open leads_to (^",
            "phase",
        ),
        (
            "SCENARIO",
            "temporal \"one\" = phase Open leads_to (phase Closed ^",
            "or",
        ),
        ("SCENARIO", "fairness ^", "strong weak"),
        ("SCENARIO", "fairness weak ^", ""),
        ("SCENARIO", "scenario ^", ""),
        ("LIMIT", "^", "event_domain max_depth max_states"),
        ("LIMIT", "max_states ^", ""),
        ("Rules for Door {", "Rules ^", "for"),
    ] {
        assert_eq!(offered(place, text), expected, "{text}");
    }
}

#[test]
fn a_word_is_explained() {
    let shown = |text: &str| {
        let (block, at) = block("SCENARIO", text);
        hover(&block, at).map_or_else(String::new, |h| h.markdown)
    };
    insta::assert_snapshot!(shown("^scenario \"one\" { start }"));
    insta::assert_snapshot!(shown(
        "scenario \"one\" {\n    send Push expect ^rejected\n  }"
    ));
    // a word of the user's code
    assert_eq!(shown("invariant \"one\" on ^on = on.phase"), "");
    assert_eq!(
        shown("scenario \"one\" {\n    expect state.^phase == Open\n  }"),
        ""
    );
}

#[test]
fn the_words_of_the_block_are_keywords() {
    let scenario = "scenario \"one\" {
    start
    send Push expect rejected (Denied Stuck)
    expect commands [Ring as first, Log (as 1)]
    complete first Heard expect rejected Unhandled
    expect state.phase == commands
    expect phase Closed^
  }
  temporal \"two\" = state.opened > 1 leads_to (phase Closed or not state.always)
  temporal \"three\" = eventually phase Open
  fairness strong Push";
    let (block, _) = block("SCENARIO", scenario);
    let words: Vec<&str> = (highlight(&block).iter())
        .map(|h| block.text_of(h.span))
        .collect();
    assert_eq!(
        words.join(" "),
        "for scenario start expect commands as scenario start send expect rejected Denied expect commands as complete expect rejected Unhandled expect expect phase temporal leads_to phase or temporal eventually phase fairness strong invariant on explore bounded max_depth"
    );
}
