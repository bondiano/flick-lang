//! What a `machine` block gives, and what it refuses.

use std::sync::Arc;

use flick_core::fmt;
use flick_core::plugin::{Expander, Native, testing};
use flick_core::source::SourceMap;
use flick_plugin_machine::MachinePlugin;

const HEADER: &str = "module Main exposing (..)\n\nimport Machine exposing (plugin machine)\n\n";

fn expand(body: &str) -> Result<String, Vec<String>> {
    let source = format!("{HEADER}machine Door {{\n{body}\n}}\n");
    testing::expand(&MachinePlugin, &source).remove(0)
}

fn errors(body: &str) -> String {
    expand(body).expect_err("a refused machine").join("\n")
}

/// A machine with the clause `more` after its declarations.
fn door(more: &str) -> String {
    format!(
        "  data {{ opened : Int }}\n  initial Closed {{ opened = 0 }}\n  state Closed | Open\n  terminal Broken String\n  event Push | Hit Int\n{more}\n  otherwise reject"
    )
}

#[test]
fn a_machine_is_its_types_and_one_match_over_the_state_and_the_input() {
    let code = expand(&door(
        "  on Closed + Push -> Open { opened = data.opened + 1 }\n  on Open + Hit force when force > 3 -> Broken \"hard\" { opened = 0 }",
    ));
    insta::assert_snapshot!(code.expect("a machine"));
}

#[test]
fn a_machine_whose_rules_read_no_data_binds_none() {
    let code = expand(
        "  initial Off\n  state Off | On\n  event Toggle\n  on Off + Toggle -> On\n  on On + Toggle -> Off\n  otherwise reject",
    )
    .expect("a machine");
    // every pair has its rule, so no arm is left for what has none
    assert!(!code.contains("Unhandled"), "{code}");
    assert!(code.contains("type alias Command = Never"), "{code}");
    assert!(!code.contains("complete"), "{code}");
}

#[test]
fn the_terminal_states_may_be_declared_before_the_others() {
    let code = expand(
        "  initial Off\n  terminal Broken\n  state Off\n  event Hit\n  on Off + Hit -> Broken\n  otherwise reject",
    )
    .expect("a machine");
    assert!(code.contains("type Phase = Off | Broken"), "{code}");
}

#[test]
fn requests_of_one_name_are_told_apart() {
    let code = expand(
        "  initial Foo\n  state Foo | FooBar\n  event BarBaz | Baz\n  on Foo + BarBaz -> FooBar\n  on FooBar + Baz -> Foo\n  on Foo + Baz -> stay\n  otherwise reject",
    )
    .expect("a machine");
    for name in ["foo__bar_baz =", "foo_bar__baz =", "foo_baz ="] {
        assert!(code.contains(name), "`{name}` in {code}");
    }
}

#[test]
fn a_string_with_code_in_it_is_one_value() {
    let code = expand(&door(
        "  on Closed + Hit force -> Broken \"by \\{show force} N\" { opened = 0 }\n  on Open + Hit force when \"\\{show force} -> x\" != \"\" -> stay",
    ))
    .expect("a machine");
    assert!(code.contains(r#"Broken "by \{show force} N""#), "{code}");
    assert!(code.contains(r#""\{show force} -> x" != """#), "{code}");
}

#[test]
fn a_rule_is_refused_where_it_is_wrong() {
    insta::assert_snapshot!(errors(&door(
        "  on Closed + Push -> Open\n  on Closed + Push when data.opened > 1 -> Closed\n  on Broken _ + Push -> Closed"
    )));
    insta::assert_snapshot!(errors(&door("  on Closed + Pull -> Open")));
    insta::assert_snapshot!(errors(&door("  on Closed + Push -> Ajar")));
    insta::assert_snapshot!(errors(&door("  on Closed + Push -> Open { closed = 1 }")));
    insta::assert_snapshot!(errors(&door("  on Closed + Push -> stay emit")));
    insta::assert_snapshot!(errors(&door("  on Closed + Push -> reject")));
    insta::assert_snapshot!(errors(&door("  on Closed + Push Open")));
    insta::assert_snapshot!(errors(&door("  completion Push = Done")));
}

#[test]
fn a_clause_is_refused_where_it_is_wrong() {
    insta::assert_snapshot!(errors("  state Off\n  event Toggle\n  otherwise reject"));
    insta::assert_snapshot!(errors("  initial Off\n  state Off\n  event Toggle"));
    insta::assert_snapshot!(errors("  initial Off\n  state Off\n  otherwise reject"));
    insta::assert_snapshot!(errors(&door("  state Ajar")));
    insta::assert_snapshot!(errors(&door("  states Ajar")));
    insta::assert_snapshot!(errors(
        "  data { phase : Int; at : Int }\n  initial Off\n  state Off\n  event Toggle\n  otherwise reject"
    ));
    insta::assert_snapshot!(errors(
        "  data { at : Int; by : Int }\n  initial Off { at = 1 }\n  state Off\n  event Toggle\n  otherwise reject"
    ));
    insta::assert_snapshot!(errors(&door("  publish graph")));
    insta::assert_snapshot!(errors(
        "  data {}\n  initial Off\n  state Off\n  event Toggle\n  otherwise reject"
    ));
}

fn formatted(source: &str) -> String {
    let mut sources = SourceMap::default();
    let file = sources.add("Main.fl", source);
    let plugin = |head: &str| {
        (head == "machine")
            .then(|| -> Arc<dyn Expander> { Arc::new(Native::new("machine", MachinePlugin)) })
    };
    fmt::format_with(source, file, &plugin).expect("a formatted module")
}

#[test]
fn a_clause_takes_a_line_and_keeps_the_breaks_it_was_written_with() {
    let source = format!(
        "{HEADER}machine Door {{\n  data {{opened:Int; closed:Int}}\n  initial   Closed {{opened=0;closed=0}}\n\n\n  state Closed|Open\n  /// Never leaves.\n  terminal Broken String\n  event Push\n    | Hit Int\n  on Closed+Push\n  ->Open {{opened=data.opened+1}}\n  on Open + Hit force when force>3 -> Broken \"hard\"\n  on Open + Push -> stay {{\n    opened=1\n  closed=2\n  }}\n  otherwise   reject\n  publish   model\n}}\n"
    );
    let once = formatted(&source);
    insta::assert_snapshot!(once);
    assert_eq!(formatted(&once), once);
}

/// An `else` or an arm at the indent of a clause would begin a new one.
#[test]
fn code_that_breaks_stays_inside_its_clause() {
    let long = "data.opened + 1000000 + data.opened + 1000000 + data.opened + 1000000";
    let more = format!(
        "  on Closed + Push -> Open {{ opened = if data.opened > 1 then {long} else 2 }}\n  on Open + Push -> stay {{ opened = match data.opened with | 1 -> {long} | _ -> 2 }}"
    );
    let source = format!("{HEADER}machine Door {{\n{}\n}}\n", door(&more));
    let once = formatted(&source);
    insta::assert_snapshot!(once);
    assert_eq!(formatted(&once), once);
    let body = |source: &str| {
        let (_, body) = source.split_once("machine Door {\n").expect("a block");
        body.trim_end().trim_end_matches('}').to_owned()
    };
    expand(&body(&once)).expect("the same machine");
}

/// The value after the `if` would go on below at the indent of its branches,
/// where the reading of a clause ends.
#[test]
fn a_block_that_would_not_read_back_stays_as_written() {
    let long = "data.opened + 1000000 + data.opened + 1000000 + data.opened + 1000000";
    let more = format!(
        "  on Closed + Push when if data.opened > 1 then {long} > 1 else {long} > 2 -> Open {{ opened = {long} + {long} }}"
    );
    let source = format!("{HEADER}machine Door {{\n{}\n}}\n", door(&more));
    assert_eq!(formatted(&source), source);
}

/// The editor of the profile: work on entering and leaving a state, a rule
/// that falls through to the state around, and two internal events.
const EDITOR: &str = "  limits { queue = 2; microsteps = 3 }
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
  otherwise reject";

#[test]
fn states_inside_others_are_paths_and_a_function_of_rules_for_each_depth() {
    insta::assert_snapshot!(expand(EDITOR).expect("a machine"));
}

/// A machine whose state `Open` holds what `inside` says.
fn open(inside: &str, more: &str) -> String {
    format!(
        "  initial Open\n  terminal Closed\n  event Push | Pull\n  state Open {{\n{inside}\n  }} | Idle\n{more}\n  otherwise reject"
    )
}

#[test]
fn a_state_with_others_inside_is_refused_where_it_is_wrong() {
    const TWO: &str = "    initial Low\n    state Low | High";
    let refused = [
        open("    state Low | High", ""),
        open("    initial Low", ""),
        open("    initial Idle\n    state Low | High", ""),
        open("    initial Low\n    state Low | Idle", ""),
        open(TWO, "").replace("Open", "Event"),
        open(TWO, "").replace("initial Open", "initial Low"),
        open("    initial Low\n    state Low\n    terminal High", ""),
        open("    initial Low\n    state Low\n    command Beep", ""),
        open("    initial Low\n    state Low\n    initial High", ""),
        open("    initial Low\n    state Low | High\n    entry High", ""),
        open(TWO, "  on Low + Push -> Open"),
        open(TWO, "  on Open + Push -> Open"),
        open(
            "    initial Low\n    state Low {\n      entry emit Beep\n    } | High",
            "  command Beep\n  on Low + Push -> Low",
        ),
        open(TWO, "  on Idle + Push -> reenter High"),
        open(&format!("{TWO}\n    on Idle + Push -> High"), ""),
        open(TWO, "  on Open x + Push -> Idle"),
        open(TWO, "  on Open + Push -> Idle\n  on Open + Push -> stay"),
        door("  entry emit Beep"),
        open(TWO, "").replace("Open", "Never"),
    ];
    for body in refused {
        insta::assert_snapshot!(errors(&body));
    }
}

#[test]
fn what_other_notations_have_is_refused_by_name() {
    for inside in [
        "    history Low\n    state Low",
        "    parallel\n    state Low",
        "    always Low\n    state Low",
        "    after 5\n    state Low",
        "    invoke Load\n    state Low",
        "    onDone Low\n    state Low",
        "    initial Low\n    state Low | High\n    on Low -> High",
    ] {
        insta::assert_snapshot!(errors(&open(inside, "")));
    }
}

/// The editor with other limits or other rules for its internal events.
fn editor(from: &str, to: &str) -> String {
    let changed = EDITOR.replacen(from, to, 1);
    assert_ne!(changed, EDITOR, "`{from}` is in the machine");
    changed
}

#[test]
fn a_machine_has_step_only_when_every_input_surely_settles() {
    let sure = expand(EDITOR).expect("a machine");
    assert!(
        sure.contains("\nstep : ") && !sure.contains("try_step"),
        "{sure}"
    );
    for (from, to) in [
        // two events wait
        ("queue = 2", "queue = 1"),
        // the rule of the input and one for each event
        ("microsteps = 3", "microsteps = 2"),
        // an event the state refuses
        ("  on Open + Notify -> stay emit Notified\n", ""),
        ("on Open + Save ->", "on Open + Save when true ->"),
        ("on Open + Save -> stay", "on Open + Save -> Closed"),
        // one that raises itself
        (
            "on Open + Notify -> stay",
            "on Open + Notify -> stay raise Notify",
        ),
        // work on leaving a state raises as a rule does
        ("exit emit Stop", "exit raise Save raise Save raise Save"),
    ] {
        let code = expand(&editor(from, to)).expect("a machine");
        assert!(code.contains("\ntry_step : "), "{to}: {code}");
        assert!(!code.contains("\nstep : "), "{to}: {code}");
        assert!(code.contains("Machine.Stopped Reason"), "{to}: {code}");
    }
}

#[test]
fn the_bounds_of_internal_events_are_refused_where_they_are_wrong() {
    for (from, to) in [
        ("  limits { queue = 2; microsteps = 3 }\n", ""),
        ("queue = 2; ", ""),
        ("queue = 2", "queue = 0"),
        ("queue = 2", "size = 2"),
        ("raise Save", "raise Refresh"),
        // nothing would ever start
        ("entry emit Start", "entry raise Save raise Save raise Save"),
    ] {
        insta::assert_snapshot!(errors(&editor(from, to)));
    }
    let started = editor("entry emit Start", "entry raise Notify");
    for (from, to) in [
        ("stay emit Notified", "stay raise Notify"),
        ("  on Open + Notify -> stay emit Notified\n", ""),
    ] {
        insta::assert_snapshot!(errors(&started.replace(from, to)));
    }
    insta::assert_snapshot!(errors(&door("  limits { queue = 1; microsteps = 1 }")));
}

#[test]
fn the_states_inside_one_keep_their_layout() {
    let source = format!(
        "{HEADER}machine Editor {{\n{}\n}}\n",
        EDITOR
            .replace(
                "      entry emit Start\n      exit emit Stop\n",
                "      entry   emit Start\n        raise Save\n\n      exit emit Stop\n"
            )
            .replace("    state Dirty {", "    state   Clean|Dirty {")
    );
    let once = formatted(&source);
    insta::assert_snapshot!(once);
    assert_eq!(formatted(&once), once);
}
