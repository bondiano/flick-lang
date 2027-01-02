//! The file that a check of a spec leaves: what makes it stale, what a reader
//! refuses, and that a replay shows a claim that is not true.

use flick_core::project::Descriptions;
use flick_core::source::SourceMap;
use flick_explore::{
    Claim, Evidence, Explored, Record, Report, Spec, Subject, Tool, search, spec as read_spec,
};
use flick_spec::{Machine, Reader};
use serde_json::{Value, json};

use crate::machines::compiled;
use crate::specs::upload;

const RULES: &str = r#"module App.Rules exposing (..)

import App.Upload as Upload
import Machine.Spec exposing (plugin spec)

within : Int -> Int -> Bool
let within most n = n >= 0 && n <= most

spec Rules for Upload {
  invariant "byte budget" on state = within 4 state.bytes
  invariant "no bytes" on state = state.bytes == 0
  invariant "bytes never go down" on before, event, after = after.bytes >= before.bytes
  invariant "all bytes are committed" on before, event, after, commands = match commands with
    | [Upload.Audit, Upload.Commit bytes] -> bytes == after.bytes
    | _ -> true
  explore bounded {
    max_depth 12
    event_domain Append.count = [1, 2]
  }
}
"#;

/// The records of `App.Rules`, and what `ask` finds with the machine, the
/// spec and the claims.
fn checked<T>(
    machine: &str,
    rules: &str,
    ask: impl FnOnce(&Machine, &mut Reader<'_>, &Spec, Report) -> T,
) -> T {
    let mut sources = SourceMap::default();
    let compilation = compiled(&[("Upload", machine), ("Rules", rules)], &mut sources);
    let code = Descriptions::new(&compilation.modules);
    let (machines, specs) = (code.machines(), code.specs());
    let subject = |name: &str, digest: &Option<String>| Subject {
        module: format!("App.{name}"),
        name: name.to_owned(),
        digest: digest.clone(),
    };
    let of = subject("Rules", &specs[0].digest);
    let about = subject("Upload", &machines[0].digest);
    let machine = machines[0].machine.as_ref().expect("a description");
    let mut reader = code.reader();
    let value = &specs[0].value;
    let spec = read_spec(&mut reader, machine, &value.code, &value.name).expect("a spec");
    let found = search(Explored::Machine(machine), &mut reader, &spec);
    let records = (spec.properties.iter().enumerate())
        .map(|(i, property)| Record {
            claim: Claim::new((about.clone(), None), (&of, &spec), property, &mut reader),
            evidence: Evidence::new(Explored::Machine(machine), &mut reader, &spec, &found, i),
            at: None,
        })
        .collect();
    let tool = Tool {
        name: "test".into(),
        version: "1".into(),
    };
    ask(machine, &mut reader, &spec, Report::new(tool, records))
}

fn report(machine: &str, rules: &str) -> Report {
    checked(machine, rules, |_, _, _, report| report)
}

fn json_of(report: &Report) -> Value {
    serde_json::to_value(report).expect("JSON")
}

#[test]
fn two_runs_leave_the_same_file() {
    let first = report(&upload(), RULES);
    let text = serde_json::to_string(&first).expect("JSON");
    assert_eq!(Report::read(&text), Ok(first.clone()));
    assert_eq!(report(&upload(), RULES), first);
    let kinds: Vec<Value> = (json_of(&first)["records"]
        .as_array()
        .expect("records")
        .iter())
    .map(|record| record["evidence"]["kind"].clone())
    .collect();
    let bounded = "bounded-search";
    assert_eq!(kinds, [bounded, "counterexample", bounded, bounded]);
}

/// What changed of each claim, in the order of the properties.
fn changes(machine: &str, rules: &str) -> [Option<&'static str>; 4] {
    let old = report(&upload(), RULES).records;
    let new = report(machine, rules).records;
    let changed: Vec<_> = (old.iter().zip(&new))
        .map(|(old, new)| old.claim.changed(&new.claim))
        .collect();
    changed.try_into().expect("four properties")
}

#[test]
fn a_claim_is_stale_when_what_it_is_about_changes() {
    let same = [None; 4];
    // the layout, a comment, the names of locals
    let moved = upload().replace("machine Upload {", "\n// a comment\nmachine Upload {");
    assert_eq!(changes(&moved, RULES), same);
    let renamed = RULES
        .replace(
            "within most n = n >= 0 && n <= most",
            "within top n = n >= 0 && n <= top",
        )
        .replace("spec Rules", "\n// a comment\nspec Rules");
    assert_eq!(changes(&upload(), &renamed), same);
    // a helper that a guard of the machine calls
    let helper = upload().replace("count > 0 && count", "count > 1 && count");
    assert_ne!(helper, upload());
    assert_eq!(changes(&helper, RULES), [Some("the machine"); 4]);
    // a helper that one property calls. The last has a pattern of a list,
    // which no term says, so it is stale with any other change of the spec.
    let property = Some("the property");
    let helper = RULES.replace("n >= 0", "n > 0");
    assert_eq!(
        changes(&upload(), &helper),
        [property, None, None, property]
    );
    let other = RULES.replace("after.bytes >= before.bytes", "after.bytes > before.bytes");
    assert_eq!(changes(&upload(), &other), [None, None, property, property]);
}

/// The guard, the types and the names stay. What the class does for a batch is
/// written elsewhere.
#[test]
fn another_instance_makes_a_claim_stale() {
    let guard = "let fits bytes count = count > 0 && count <= 4 - bytes\n";
    let with = |least: &str| {
        let machine = upload().replace(
            guard,
            &format!(
                "let fits bytes count = allowed (Batch count) && count <= 4 - bytes

type Batch = Batch Int

class Allowed a =
  allowed : a -> Bool

instance Allowed Batch =
  let allowed (Batch count) = count > {least}
"
            ),
        );
        assert_ne!(machine, upload());
        report(&machine, RULES).records
    };
    let [old, same, new] = ["0", "0", "1"].map(with);
    for ((old, same), new) in old.iter().zip(&same).zip(&new) {
        assert_eq!(old.claim.changed(&same.claim), None);
        assert_eq!(old.claim.changed(&new.claim), Some("the machine"));
    }
}

#[test]
fn a_reader_refuses_a_file_that_it_cannot_trust_to_mean_what_it_says() {
    let good = json_of(&report(&upload(), RULES));
    let refused = |change: &dyn Fn(&mut Value)| {
        let mut file = good.clone();
        change(&mut file);
        assert_ne!(file, good);
        Report::read(&file.to_string()).expect_err("refused")
    };
    for (why, change) in [
        (
            "version 2",
            &(|f: &mut Value| f["version"] = json!(2)) as &dyn Fn(&mut Value),
        ),
        ("no `flick-evidence` file", &|f| {
            f["format"] = json!("sarif");
        }),
        // a claim of success
        ("unknown field `verified`", &|f| {
            f["records"][0]["verified"] = json!(true);
        }),
        ("unknown variant `proof`", &|f| {
            f["records"][0]["evidence"]["kind"] = json!("proof");
        }),
        // a sample does not become all values by another name
        ("unknown field", &|f| {
            f["records"][0]["evidence"]["kind"] = json!("finite-graph");
        }),
        ("without a bound", &|f| {
            f["records"][0]["evidence"]["sampled"] = json!([]);
        }),
        ("more states than", &|f| {
            f["records"][0]["evidence"]["graph"]["steps"] = json!(3);
        }),
        // steps of a longer way, without the first
        ("do not follow one another", &|f| {
            let steps = f["records"][1]["evidence"]["steps"]
                .as_array_mut()
                .expect("steps");
            let mut second = steps[0].clone();
            second["occurrence"] = json!(2);
            *steps = vec![second];
        }),
        ("a first state apart from its steps", &|f| {
            let first = f["records"][1]["evidence"]["steps"][0]["before"].clone();
            f["records"][1]["evidence"]["start"] = first;
        }),
        ("but no step", &|f| {
            f["records"][2]["evidence"] = json!({ "kind": "counterexample", "steps": [] });
        }),
        ("missing field `semantics`", &|f| {
            f["records"][0]["claim"]
                .as_object_mut()
                .expect("a claim")
                .remove("semantics");
        }),
        ("missing field `evidence`", &|f| {
            f["records"][0]
                .as_object_mut()
                .expect("a record")
                .remove("evidence");
        }),
    ] {
        let said = refused(change);
        assert!(said.contains(why), "{why}: {said}");
    }
    let twice = good
        .to_string()
        .replacen("\"semantics\":1", "\"semantics\":1,\"semantics\":1", 1);
    let said = Report::read(&twice).expect_err("refused");
    assert!(said.contains("duplicate field"), "{said}");
}

/// Whether the counterexample to "no bytes" replays after `change`.
fn replays(change: impl Fn(&mut Value)) -> bool {
    checked(&upload(), RULES, |machine, reader, spec, report| {
        let mut file = json_of(&report);
        change(&mut file["records"][1]["evidence"]["steps"][0]);
        let report = Report::read(&file.to_string()).expect("a report");
        let evidence = &report.records[1].evidence;
        (evidence.replays(
            Explored::Machine(machine),
            reader,
            spec,
            &spec.properties[1],
        ))
        .expect("a counterexample")
    })
}

#[test]
fn a_replay_shows_a_witness_that_is_not_true() {
    assert!(replays(|_| {}));
    let int = |n: i32| json!({ "lit": { "Int": n } });
    let count = |step: &mut Value, value: Value| {
        step["input"]["con"][1][0]["record"][0][1] = value;
    };
    // an input that the machine refuses, and one that is no event
    assert!(!replays(|step| count(step, int(5))));
    assert!(!replays(|step| count(
        step,
        json!({ "lit": { "String": "1" } })
    )));
    assert!(!replays(
        |step| step["input"]["con"][0]["type"] = json!("Completion")
    ));
    // another decision, or another state
    assert!(!replays(|step| step["commands"] = json!([int(1)])));
    assert!(!replays(|step| step["after"]["state"] = json!("00")));
    assert!(!replays(|step| step["transition"] = json!("Sealed+Append")));
    // the steps are true, but the property holds after them
    let other = checked(&upload(), RULES, |machine, reader, spec, report| {
        (report.records[1].evidence).replays(
            Explored::Machine(machine),
            reader,
            spec,
            &spec.properties[0],
        )
    });
    assert_eq!(other, Some(false));
}
