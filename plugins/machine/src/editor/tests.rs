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

/// The block with `rule` in it and the place of its `^`.
fn block(rule: &str) -> (Block, u32) {
    let source = DOOR.replace("RULE", rule);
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
        ("^", "completion on publish"),
        ("pub^", "completion on publish"),
        ("publish ^", "model"),
        ("completion ^", "Log Ring"),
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
fn the_words_of_the_block_are_keywords() {
    let (block, _) = block("on Open n + Hit _ when n > 1 -> stay emit Ring emit Log (when 1)^");
    let words: Vec<&str> = (highlight(&block).iter())
        .map(|h| block.text_of(h.span))
        .collect();
    assert_eq!(
        words.join(" "),
        "data initial state terminal event command completion reason on when emit on reject on on stay on when stay emit emit otherwise reject"
    );
}
