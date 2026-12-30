//! What an editor shows of a `machine` block. `^` marks the place it asks
//! about.

use flick_core::plugin::testing;
use flick_plugin::Block;

use super::{complete, highlight, hover};

const DOOR: &str = "module Main exposing (..)

import Machine exposing (plugin machine)

machine Door {
  data { opened : Int; by : Option String }
  initial Closed { opened = 0; by = None }
  state Closed | Open Int
  terminal Broken String
  /// Someone at the door.
  event Push | Hit { force : Int }
  command Ring | Log Int
  completion Ring = Heard | Missed String
  reason Stuck

  on Closed + Push when data.opened < 3 -> Open 1 { opened = data.opened + 1 } emit Ring
  on Open _ + Push -> reject Stuck
  on Closed + Hit { force } -> Broken \"hard\"
  on Closed + Heard -> stay
  RULE
  otherwise reject
}
";

/// A machine with states inside others.
const EDITOR: &str = "module Main exposing (..)

import Machine exposing (plugin machine)

machine Editor {
  limits { queue = 2; microsteps = 3 }
  initial Open
  terminal Closed
  event Close { force : Bool } | Refresh
  internal Save | Notify
  command Stop | Flush | Start

  state Idle | Open {
    initial Dirty
    /// Work that is not saved.
    state Dirty {
      entry emit Start raise Save
      exit emit Stop
    }
    state Clean
    on Dirty + Refresh -> reenter Dirty emit Flush
    on Close _ -> Closed
    RULE
  }
  on Open + Save -> stay raise Notify
  otherwise reject
}
";

/// The block with `rule` in it and the place of its `^`. A rule that starts
/// with `Open:` is for the braces of that state.
fn block(rule: &str) -> (Block, u32) {
    let source = match rule.strip_prefix("Open:") {
        Some(rule) => EDITOR.replace("RULE", rule),
        None => DOOR.replace("RULE", rule),
    };
    let at = source.find('^').expect("a place");
    let source = source.replacen('^', "", 1);
    let block = testing::blocks(&source).remove(0);
    let start = source.find(&*block.text).expect("the block in its module");
    (block, u32::try_from(at - start).expect("an offset"))
}

/// The labels offered at `^`; `.` before it asks for members.
fn offered(rule: &str) -> String {
    let member = rule.contains(".^");
    let (block, at) = block(&rule.replace(".^", "^"));
    let mut found = complete(&block, at, member);
    found.sort_by(|a, b| a.label.cmp(&b.label));
    let labels: Vec<String> = found.into_iter().map(|c| c.label).collect();
    labels.join(" ")
}

#[test]
fn a_rule_is_offered_the_names_that_fit() {
    for (rule, expected) in [
        ("on ^", "Closed Open"),
        ("on Clo^", "Closed Open"),
        ("on Closed + ^", "Heard Hit Missed Push"),
        ("on Closed + Pu^", "Heard Hit Missed Push"),
        ("on Closed + Push -> ^", "Broken Closed Open reject stay"),
        ("on Closed + Push -> stay emit ^", "Log Ring"),
        ("on Closed + Push -> stay emit Ring emit L^", "Log Ring"),
        ("on Closed + Push -> reject S^", "Stuck"),
        ("on Closed + Push when data.^", "by opened"),
        // the user's own code is the compiler's to complete
        ("on Closed + Push when data.opened + ^", ""),
        ("on Closed + Push when (1 + ^", ""),
        ("on Closed + Push -> Open (^", ""),
        // clauses, and only those a machine may have again
        ("^", "completion internal limits on publish"),
        ("pub^", "completion internal limits on publish"),
        ("publish ^", "model"),
        ("completion ^", "Log Ring"),
        // in the braces of a state
        ("Open:^", "entry exit on state"),
        ("Open:on ^", "Clean Close Dirty Notify Refresh Save"),
        ("Open:on Dirty + ^", "Close Notify Refresh Save"),
        (
            "Open:on Refresh -> ^",
            "Clean Closed Dirty Idle Open reenter reject stay",
        ),
        ("Open:on Refresh -> reenter ^", "Clean Dirty Idle Open"),
        ("Open:on Refresh -> stay emit Stop raise ^", "Notify Save"),
        ("Open:entry ^", "emit raise"),
        ("Open:entry emit ^", "Flush Start Stop"),
        (
            "Open:state More {\n      ^\n    }",
            "entry exit initial on state",
        ),
        (
            "Open:state More {\n      state Deep\n      initial ^\n    }",
            "Deep",
        ),
    ] {
        assert_eq!(offered(rule), expected, "{rule}");
    }
}

/// What an editor shows at `^`, or nothing.
fn shown(rule: &str) -> String {
    let (block, at) = block(rule);
    hover(&block, at).map_or_else(String::new, |h| h.markdown)
}

#[test]
fn a_name_shows_its_declaration_and_where_it_leads() {
    insta::assert_snapshot!(shown("on ^Closed + Missed _ -> stay"));
    insta::assert_snapshot!(shown("on Open _ + ^Hit _ -> stay"));
    insta::assert_snapshot!(shown("on Closed + ^Missed _ -> stay"));
    insta::assert_snapshot!(shown("^on Closed + Missed _ -> stay"));
    insta::assert_snapshot!(shown("on Closed + Missed _ ^when true -> stay"));
    // of the user's code, or of another module
    assert_eq!(
        shown("on Closed + Missed _ when ^data.opened > 1 -> stay"),
        ""
    );
    assert_eq!(shown("on Closed + Missed _ when f Gate.^Open -> stay"), "");
}

#[test]
fn a_state_inside_another_shows_where_its_events_go() {
    insta::assert_snapshot!(shown("Open:on ^Dirty + Save -> stay"));
    insta::assert_snapshot!(shown("Open:on Dirty + ^Close _ -> stay"));
    insta::assert_snapshot!(shown("Open:on Dirty + Save -> stay ^raise Notify"));
    insta::assert_snapshot!(shown("Open:^on Dirty + Save -> stay"));
}

fn keywords(rule: &str) -> String {
    let (block, _) = block(rule);
    let words = highlight(&block).into_iter();
    let words: Vec<&str> = words.map(|h| block.text_of(h.span)).collect();
    words.join(" ")
}

#[test]
fn the_words_of_the_block_are_keywords() {
    assert_eq!(
        keywords("on Open n + Hit _ when n > 1 -> stay emit Ring emit Log (when 1)^"),
        "data initial state terminal event command completion reason on when emit on reject on on stay on when stay emit emit otherwise reject"
    );
    assert_eq!(
        keywords("Open:on Dirty + Save when true -> stay raise Notify^"),
        "limits initial terminal event internal command state initial state entry emit raise exit emit state on reenter emit on on when stay raise on stay raise otherwise reject"
    );
}
