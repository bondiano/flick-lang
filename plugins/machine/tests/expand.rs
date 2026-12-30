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
