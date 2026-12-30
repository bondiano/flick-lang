//! What must happen in the end: runs that wait for ever, by what the spec
//! takes as fair.

use flick_explore::{Claim, Evidence, Explored, Record, Report, Subject, Tool, search};
use serde_json::{Value, json};

use crate::specs::{read_with, upload};
use crate::systems::{checked, client};

/// What the clauses come to, on one line.
fn found(modules: &[(&str, String)], adapter: &str, clauses: &str) -> String {
    let (module, _) = adapter.split_once('.').expect("a module");
    let rules = format!(
        "import App.{module} as {module}\n\nspec Rules for Upload {{\n  adapter {adapter}\n{clauses}\n}}\n"
    );
    let found = checked(modules, &rules);
    let first = found.lines().next().expect("a property");
    first.to_owned()
}

/// The four answers are those of TLC 1.8.0 for the module that
/// `systems::Slice` is a transcription of, with `Resolved` as the property
/// and `WF_vars` of these actions.
#[test]
fn a_client_in_doubt_waits_for_ever_unless_an_answer_is_made_and_arrives() {
    let resolution = "  temporal \"resolution\" =
    phase Uncertain leads_to (phase Sealed or phase Published)";
    for (fair, expected) in [
        (vec![], "resolution: [Publish, Cancel] then [] for ever; "),
        (
            vec!["Deliver"],
            "resolution: [Publish, Cancel] then [] for ever; Deliver NotAfter(2)",
        ),
        (
            vec!["Create"],
            "resolution: [Publish, Cancel, Create] then [] for ever; Create NotAfter(3)",
        ),
        (vec!["Create", "Deliver"], "resolution: VerifiedFinite"),
    ] {
        let fair = fair.iter().map(|a| format!("\n  fairness weak {a}"));
        let clauses = resolution.to_owned() + &fair.collect::<String>();
        let said = found(&client(), "Client.volatile", &clauses);
        assert_eq!(said, expected);
    }
}

fn turns(clauses: &str) -> String {
    let turns = include_str!("systems/Turns.fl").to_owned();
    found(
        &[("Upload", upload()), ("Turns", turns)],
        "Turns.turns",
        clauses,
    )
}

#[test]
fn an_action_is_put_off_only_as_far_as_it_is_fair() {
    let sent = "  temporal \"sent\" = eventually state.first";
    let mut said = Vec::new();
    for fair in [
        "",
        "weak Send Turns.First",
        // the gate is open again and again, and never all the time
        "weak Flip, weak Send Turns.First",
        "weak Flip, strong Send Turns.First",
        // any letter will do, and the other one goes each time
        "weak Flip, strong Send _",
        "weak Flip, strong Turns.Send _",
        // a report changes nothing, and it is one each time
        "weak Report",
        "strong Report",
        // nobody can tell whether it happened
        "weak Rest",
        "strong Rest",
    ] {
        let clauses = fair.split(", ").filter(|fair| !fair.is_empty());
        let clauses = clauses.map(|fair| format!("\n  fairness {fair}"));
        let found = turns(&(sent.to_owned() + &clauses.collect::<String>()));
        said.push(format!("{fair}\n  {found}"));
    }
    insta::assert_snapshot!(said.join("\n"));
}

#[test]
fn a_formula_says_what_it_is_of() {
    let fair = "\n  fairness weak Flip\n  fairness strong Send Turns.First";
    let mut said = Vec::new();
    for formula in [
        "always phase Writing",
        "always (phase Sealed or not state.first)",
        // at the start, and at some time after each such state
        "eventually phase Writing",
        "state.open leads_to not state.open",
        "state.open leads_to (state.first or state.second && not state.open)",
        "state.first leads_to not state.first",
        // nothing comes there, so nothing follows
        "phase Published leads_to phase Sealed",
    ] {
        let found = turns(&format!("  temporal \"one\" = {formula}{fair}"));
        said.push(format!("{formula}\n  {found}"));
    }
    insta::assert_snapshot!(said.join("\n"));
}

/// A search that did not see every run proves nothing, and what it found is
/// so all the same.
#[test]
fn a_limit_of_the_search_is_no_promise_of_the_machine() {
    let opened = "  temporal \"opened\" = eventually state.open\n  fairness weak Flip";
    let sent = "  temporal \"sent\" = eventually state.first\n  fairness strong Send Turns.First";
    let mut said = Vec::new();
    for (clauses, limit) in [
        (opened, "max_depth 1"),
        (opened, "max_states 2"),
        (sent, "max_depth 1"),
        (
            "  temporal \"sent\" = eventually state.first",
            "max_depth 0",
        ),
        (
            "  temporal \"end\" = phase Published leads_to state.open",
            "max_depth 1",
        ),
    ] {
        let found = turns(&format!("{clauses}\n  explore bounded {{ {limit} }}"));
        said.push(format!("{limit}: {found}"));
    }
    // an action with values that were not tried
    let dim = include_str!("systems/Turns.fl")
        .replace("  | Flip\n", "  | Flip\n  | Dim { by : Int }\n")
        .replace(
            "  | Report ->",
            "  | Dim { by } when by == 7 -> Accepted { ...world; first = true } []\n  | Report ->",
        );
    let modules = [("Upload", upload()), ("Turns", dim)];
    for (fair, values) in [
        ("Dim _", ""),
        ("Dim _", "Dim.by = [1]"),
        ("Dim _", "Dim.by = [1, 7]"),
        ("Dim { by = 8 }", "Dim.by = [1, 7]"),
        ("Report", "Dim.by = [1]"),
    ] {
        let domain = if values.is_empty() {
            String::new()
        } else {
            format!("  explore bounded {{ event_domain {values} }}\n")
        };
        let clauses = format!(
            "  temporal \"sent\" = eventually state.first\n  fairness weak {fair}\n{domain}"
        );
        let found = found(&modules, "Turns.turns", &clauses);
        said.push(format!("{fair} of {values}: {found}"));
    }
    // and one with too many of them
    let many = include_str!("systems/Turns.fl")
        .replace(
            "  | Flip\n",
            "  | Flip\n  | Many (Five, Five, Five, Five, Five)\n",
        )
        .replace(
            "type Letter =",
            "type Five = One | Two | Three | Four | Five\n\ntype Letter =",
        );
    let modules = [("Upload", upload()), ("Turns", many)];
    let clauses = "  temporal \"sent\" = eventually state.first\n  fairness weak Many _";
    said.push(format!(
        "Many _: {}",
        found(&modules, "Turns.turns", clauses)
    ));
    insta::assert_snapshot!(said.join("\n"));
}

/// Without a system the outcomes of commands come at any time, and only an
/// event can be fair.
#[test]
fn a_machine_alone_has_runs_too() {
    let rules = "spec Rules for Upload {
  temporal \"published\" = phase Sealed leads_to (phase Publishing or phase Aborted)
  temporal \"resolved\" = phase Uncertain leads_to (phase Sealed or phase Published)
  fairness weak Publish
  explore bounded { event_domain Append.count = [1, 2] }
}
";
    insta::assert_snapshot!(checked(&[("Upload", upload())], rules));
}

const STARVED: &str = "import App.Turns as Turns

spec Rules for Upload {
  adapter Turns.turns
  temporal \"sent\" = eventually state.first
  temporal \"both\" = eventually (state.first && state.second)
  fairness weak Flip
  fairness weak Send Turns.First
}
";

/// The records of the rules, and what `ask` finds of the one of \"sent\"
/// after `change` of its file.
fn replayed(rules: &str, change: impl Fn(&mut Value)) -> (Vec<Record>, Result<bool, String>) {
    replayed_with(include_str!("systems/Turns.fl"), rules, change)
}

fn replayed_with(
    turns: &str,
    rules: &str,
    change: impl Fn(&mut Value),
) -> (Vec<Record>, Result<bool, String>) {
    let modules = [("Upload", &*upload()), ("Turns", turns)];
    read_with(&modules, rules, |machine, reader, spec, _| {
        let model = Explored::of(machine, spec);
        let found = search(model, reader, spec);
        let subject = |name: &str| Subject {
            module: "App".into(),
            name: name.into(),
            digest: Some(name.into()),
        };
        let subjects = (subject("Upload"), Some(subject("turns")));
        let records = spec
            .properties
            .iter()
            .enumerate()
            .map(|(i, property)| Record {
                claim: Claim::new(
                    subjects.clone(),
                    (&subject("Rules"), spec),
                    property,
                    reader,
                ),
                evidence: Evidence::new(model, reader, spec, &found, i),
                at: None,
            });
        let records: Vec<_> = records.collect();
        let tool = Tool {
            name: "test".into(),
            version: "1".into(),
        };
        let mut file = serde_json::to_value(Report::new(tool, records.clone())).expect("JSON");
        change(&mut file["records"][0]["evidence"]);
        let replays = Report::read(&file.to_string()).map(|report| {
            let evidence = &report.records[0].evidence;
            evidence.replays(model, reader, spec, &spec.properties[0]) == Some(true)
        });
        (records, replays)
    })
}

#[test]
fn a_replay_shows_a_run_that_is_not_true() {
    let kept = replayed(STARVED, |_| {});
    assert_eq!(kept.1, Ok(true));
    let Evidence::Lasso { steps, again, .. } = &kept.0[0].evidence else {
        panic!("{:?}", kept.0[0].evidence);
    };
    assert_eq!((steps.len(), *again), (2, Some(1)));
    let replay = |change: &dyn Fn(&mut Value)| replayed(STARVED, change).1;
    // the step that leads back is the only one that shuts the gate
    let open = replay(&|run| {
        run["steps"].as_array_mut().expect("steps").pop();
        run["again"] = Value::Null;
    });
    assert_eq!(open, Ok(false));
    let short = replay(&|run| {
        run["steps"].as_array_mut().expect("steps").pop();
    });
    let why = "the record of `sent` has steps that do not lead back to what they repeat";
    assert_eq!(short, Err(why.into()));
    for again in [json!(0), json!(2), json!(3)] {
        assert_eq!(replay(&|run| run["again"] = again.clone()), Err(why.into()));
    }
    // it stays at the start, where `Flip` can always be taken
    let still = replay(&|run| {
        run["steps"] = json!([]);
        run["again"] = Value::Null;
    });
    assert_eq!(still, Ok(false));
    let other = |run: &mut Value| run["steps"][1]["transition"] = json!("Report");
    assert_eq!(replay(&other), Ok(false));
    let taken = |run: &mut Value| run["fairness"][0]["how"] = json!("never");
    assert_eq!(replay(&taken), Ok(false));
}

#[test]
fn a_change_of_what_is_fair_makes_a_claim_of_runs_stale() {
    let changed = |rules: &str| {
        let [old, new] = [STARVED, rules].map(|rules| replayed(rules, |_| {}).0);
        let changed = old
            .iter()
            .zip(&new)
            .map(|(old, new)| old.claim.changed(&new.claim));
        changed.collect::<Vec<_>>()
    };
    let change = |from: &str, to: &str| {
        assert!(STARVED.contains(from), "{from}");
        changed(&STARVED.replace(from, to))
    };
    // the last is that nothing is a deadlock, and it is of no run
    let [same, fair] = [None, Some("the fairness")];
    assert_eq!(change("spec Rules", "// a comment\nspec Rules"), [same; 3]);
    assert_eq!(change("weak Flip", "strong Flip"), [fair, fair, same]);
    assert_eq!(change("Turns.First", "_"), [fair, fair, same]);
    assert_eq!(change("  fairness weak Flip\n", ""), [fair, fair, same]);
    let property = Some("the property");
    assert_eq!(
        change("&& state.second", "|| state.second"),
        [same, property, same]
    );
    // no term says when a list has this shape, and it is the same clause still
    let turns = include_str!("systems/Turns.fl")
        .replace("  | Flip\n", "  | Flip\n  | Post (List Letter)\n");
    let rules = STARVED.replace("Send Turns.First", "Post [Turns.First]");
    let [old, new] = [(); 2].map(|()| replayed_with(&turns, &rules, |_| {}).0);
    assert_eq!(old[0].claim.changed(&new[0].claim), same);
}
