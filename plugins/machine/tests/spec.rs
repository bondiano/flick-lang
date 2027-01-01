//! What a `spec` block gives, and what it refuses.

use std::sync::Arc;

use flick_core::fmt;
use flick_core::plugin::{Expander, Native, testing};
use flick_core::source::SourceMap;
use flick_plugin_machine::MachinePlugin;

const HEADER: &str = "module Main exposing (..)\n\nimport App.Door as Door\nimport Machine.Spec exposing (plugin spec)\n\n";

fn expand(body: &str) -> Result<String, Vec<String>> {
    let source = format!("{HEADER}spec Rules for Door {{\n{body}\n}}\n");
    testing::expand(&MachinePlugin, &source).remove(0)
}

fn errors(body: &str) -> String {
    expand(body).expect_err("a refused spec").join("\n")
}

/// A scenario of these steps after `start`.
fn steps(lines: &str) -> String {
    format!("  scenario \"one\" {{\n    start\n{lines}\n  }}")
}

#[test]
fn a_spec_is_one_value_over_the_model_of_its_machine() {
    let code = expand(
        "  scenario \"one\" {
    start
    send Push
    send Hit 3 expect rejected GuardFailed
    send Door.Hit 4 expect rejected
    expect commands [Ring 2 as bell, Call { by = \"\" }]
    complete bell Rung expect rejected (Denied Broken)
    expect phase Open
    expect state.opened == 1 && not state.locked
    expect true
  }
  invariant \"few\" on state = state.opened < 3
  invariant \"grows\" on before, event, after = after.opened >= before.opened
  invariant \"quiet\" on _, Event given, _, commands = given == Door.Push || commands == []
  explore bounded {
    max_depth 12
    event_domain Hit.force = [1, 2]
  }",
    );
    insta::assert_snapshot!(code.expect("a spec"));
}

#[test]
fn a_spec_without_clauses_searches_without_limits() {
    let code = expand("").expect("a spec");
    insta::assert_snapshot!(code);
}

/// Events and commands are of the module of the system, states of that of the
/// machine.
#[test]
fn a_spec_of_a_system_names_what_the_system_does() {
    let body = "  adapter House.empty
  scenario \"one\" {
    start
    send Knock 2
    expect commands [Heard 2]
    expect phase Open
  }
  explore bounded { event_domain Knock.times = [1] }";
    insta::assert_snapshot!(expand(body).expect("a spec"));
    // one of the module of the spec itself
    let own = expand("  adapter empty\n  scenario \"one\" {\n    start\n    send Wait\n  }");
    insta::assert_snapshot!(own.expect("a spec"));
    let source = format!(
        "{HEADER}spec Rules for Door {{\n  adapter   House.empty\n\n  explore bounded {{}}\n}}\n"
    );
    insta::assert_snapshot!(formatted(&source).trim_start_matches(HEADER));
}

/// The phases are those of the machine, and the actions of the system.
#[test]
fn what_holds_of_runs_is_a_condition_of_the_spec() {
    let body = "  temporal \"shut\" = phase Open leads_to (phase Closed or state.opened > 1 or (phase Broken or true))
  temporal \"end\" = eventually (state.opened > (1 + 2))
  temporal \"few\" = always state.opened < 9
  fairness weak Knock _
  fairness strong House.Knock 2";
    insta::assert_snapshot!(expand(body).expect("a spec"));
    let inside = format!("  adapter House.empty\n{body}");
    let code = expand(&inside).expect("a spec");
    let said = code.lines().filter(|line| line.contains("Event"));
    insta::assert_snapshot!(said.collect::<Vec<_>>().join("\n"));
}

#[test]
fn what_is_no_formula_is_refused_where_it_is_wrong() {
    let said = [
        "temporal shut = always true",
        "temporal \"one\" always true",
        "temporal \"one\" =",
        "temporal \"one\" = state.opened > 1",
        "temporal \"one\" = always",
        "temporal \"one\" = always eventually phase Open",
        "temporal \"one\" = phase Open leads_to phase Closed leads_to phase Open",
        "temporal \"one\" = always phase Open leads_to phase Closed",
        "temporal \"one\" = phase Open leads_to (eventually phase Closed)",
        "temporal \"one\" = phase Open leads_to",
        "temporal \"one\" = phase Open && true leads_to phase Closed",
        "temporal \"one\" = eventually (phase Open or )",
        "temporal \"one\" = always true\n  invariant \"one\" on state = true",
        "fairness Push",
        "fairness weak",
        "fairness weak push",
        "fairness strong House.Push +",
    ]
    .map(|body| format!("{body}\n  {}", errors(&format!("  {body}"))));
    insta::assert_snapshot!(said.join("\n"));
}

#[test]
fn a_formula_keeps_the_breaks_it_was_written_with() {
    let source = format!(
        "{HEADER}spec Rules for Door {{
  temporal   \"one\"  =  (phase   Open)   leads_to   phase Closed   or   (state.opened>1)
  /// both
  temporal \"two\" =
     phase Open  leads_to
        ( phase Closed or phase Open )

  temporal \"three\" = always  (phase Open or (phase Closed or true))
  fairness   weak   Knock   _
  fairness strong House.Knock   2
}}
"
    );
    insta::assert_snapshot!(formatted(&source).trim_start_matches(HEADER));
}

#[test]
fn an_adapter_is_refused_where_it_is_wrong() {
    insta::assert_snapshot!(errors("  adapter"));
    insta::assert_snapshot!(errors("  adapter House"));
    insta::assert_snapshot!(errors("  adapter House.make 2"));
    insta::assert_snapshot!(errors("  adapter House.empty\n  adapter House.full"));
    insta::assert_snapshot!(errors(
        "  adapter House.empty\n  scenario \"one\" {\n    start\n    expect commands [Heard 2 as knock]\n    complete knock Rung\n  }"
    ));
}

/// The system takes the models in one record, and what a model calls
/// `deliver` is said of the action with the choices of that service.
#[test]
fn a_system_gets_the_models_of_the_services_it_calls() {
    let body = "  adapter House.empty
  model Wire = Channel.bounded { capacity = 2 }
  model Host.HttpClient = two
  invariant \"few\" on state = state.opened < 3
  fairness weak Wire.deliver
  fairness strong Host.HttpClient.answer";
    insta::assert_snapshot!(expand(body).expect("a spec"));
    let source = format!(
        "{HEADER}spec Rules for Door {{\n  adapter House.empty\n  model   Wire=Channel.bounded {{\n    capacity=2\n    attempts = 3\n  }}\n  model Bell =\n    Bells.one\n  fairness   weak   Wire.deliver\n}}\n"
    );
    let once = formatted(&source);
    insta::assert_snapshot!(once.trim_start_matches(HEADER));
    assert_eq!(formatted(&once), once);
}

#[test]
fn a_model_is_refused_where_it_is_wrong() {
    let after = |lines: &str| errors(&format!("  adapter House.empty\n{lines}"));
    insta::assert_snapshot!(errors("  model Wire = one"));
    insta::assert_snapshot!(after("  model"));
    insta::assert_snapshot!(after("  model wire = one"));
    insta::assert_snapshot!(after("  model Wire ="));
    insta::assert_snapshot!(after("  model Host.Clock = one\n  model Clock = two"));
    insta::assert_snapshot!(after("  model Wire = one\n  fairness weak Clock.advance"));
    insta::assert_snapshot!(after("  model Wire = one\n  fairness weak Wire.deliver 2"));
}

#[test]
fn a_step_is_refused_where_it_is_wrong() {
    insta::assert_snapshot!(errors("  scenario \"one\" {\n    send Push\n  }"));
    insta::assert_snapshot!(errors("  scenario \"one\" {}"));
    insta::assert_snapshot!(errors(&steps("    start")));
    insta::assert_snapshot!(errors(&steps("    ask Push")));
    insta::assert_snapshot!(errors(&steps("    send")));
    insta::assert_snapshot!(errors(&steps("    send Push expect Open")));
    insta::assert_snapshot!(errors(&steps("    send Push expect rejected Broken")));
    insta::assert_snapshot!(errors(&steps("    expect rejected")));
    insta::assert_snapshot!(errors(&steps("    complete bell Rung")));
    insta::assert_snapshot!(errors(&steps("    expect commands Ring")));
    insta::assert_snapshot!(errors(&steps("    expect commands [Ring as a, Ring as a]")));
    insta::assert_snapshot!(errors(&steps("    expect phase")));
}

#[test]
fn a_clause_is_refused_where_it_is_wrong() {
    insta::assert_snapshot!(errors("  scenarios \"one\" {}"));
    insta::assert_snapshot!(errors("  scenario one {}"));
    insta::assert_snapshot!(errors("  invariant \"a\" = true"));
    insta::assert_snapshot!(errors("  invariant \"a\" on before, event = true"));
    insta::assert_snapshot!(errors("  invariant \"a\" on state"));
    insta::assert_snapshot!(errors(
        "  invariant \"a\" on state = true\n  invariant \"a\" on state = true"
    ));
    insta::assert_snapshot!(errors("  explore everything"));
    insta::assert_snapshot!(errors("  explore bounded {\n    depth 3\n  }"));
    insta::assert_snapshot!(errors(
        "  explore bounded {\n    event_domain Hit = [1]\n  }"
    ));
    insta::assert_snapshot!(errors(
        "  explore bounded {\n    max_depth 1\n    max_depth 2\n  }"
    ));
}

#[test]
fn a_spec_names_its_machine() {
    let source = format!("{HEADER}spec Rules {{\n}}\n");
    let refused = testing::expand(&MachinePlugin, &source).remove(0);
    insta::assert_snapshot!(refused.expect_err("a refused spec").join("\n"));
}

fn formatted(source: &str) -> String {
    let mut sources = SourceMap::default();
    let file = sources.add("Main.fl", source);
    let plugin = |head: &str| {
        (head == "spec")
            .then(|| -> Arc<dyn Expander> { Arc::new(Native::new("machine", MachinePlugin)) })
    };
    fmt::format_with(source, file, &plugin).expect("a formatted module")
}

#[test]
fn a_step_takes_a_line_and_keeps_the_blank_line_before_it() {
    let source = format!(
        "{HEADER}spec Rules   for Door {{\n  /// A door that is hit.\n  scenario   \"one\" {{ start\n    send   Hit   3 expect   rejected   GuardFailed\n\n\n    send Push expect rejected (Denied   Broken)\n    expect commands [Ring 2 as bell,Call]\n    complete bell   Rung\n    expect phase   Open\n    expect state.opened==1\n  }}\n\n  invariant \"few\" on state=state.opened<3\n  invariant \"grows\" on before,event,after =\n      after.opened>=before.opened\n  explore   bounded {{ max_depth   12\n    event_domain Hit.force=[1,2]\n  }}\n}}\n"
    );
    let once = formatted(&source);
    insta::assert_snapshot!(once);
    assert_eq!(formatted(&once), once);
}
