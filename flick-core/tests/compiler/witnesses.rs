//! Runs that TLC 1.8.0 found in modules of these specs, as it wrote them. The
//! machine makes each again, and refuses one that says something else.

use flick_core::project::{Descriptions, KnownSpec};
use flick_core::source::SourceMap;
use flick_explore::tla::Witness;
use flick_explore::{Explored, Finding, How};
use serde_json::{Value, json};

use crate::charts::changed;
use crate::exported::{BELL, RULES};
use crate::machines::compiled;

const LOOP: &str = include_str!("witnesses/loop.json");
const REST: &str = include_str!("witnesses/rest.json");
const INVARIANT: &str = include_str!("witnesses/invariant.json");
const FIRST: &str = include_str!("witnesses/first.json");
const STEP: &str = include_str!("witnesses/step.json");

const BROKEN: &str = "module App.Rules exposing (..)

import App.Upload as Upload
import Machine.Spec exposing (plugin spec)

spec Rules for Upload {
  invariant \"never loud\" on state = state.phase == Upload.Quiet

  invariant \"starts loud\" on state = state.phase == Upload.Loud

  invariant \"says nothing\" on before, event, after, commands = commands == []

  temporal \"it rings\" = eventually state.phase == Upload.Loud
}
";

/// What the runs show of these properties, each by its number in the spec.
fn found(rules: &str, runs: &[(&str, usize)]) -> Vec<Result<Finding, String>> {
    let mut sources = SourceMap::default();
    let compilation = compiled(&[("Upload", BELL), ("Rules", rules)], &mut sources);
    let code = Descriptions::new(&compilation.modules);
    let (machines, specs) = (code.machines(), code.specs());
    let mut reader = code.reader();
    let known = KnownSpec::new(&machines, &mut reader, &specs[0]).expect("a spec");
    let (_, exported, _) = known.exported(&mut reader, &sources).expect("a module");
    let (map, spec) = (&exported.map, &known.spec);
    let model = Explored::of(known.machine, spec);
    let judge = |&(run, property): &(&str, usize)| {
        let run = Witness::read(run, map)?;
        run.finding(model, &mut reader, spec, &spec.properties[property], map)
    };
    runs.iter().map(judge).collect()
}

fn inputs(finding: &Result<Finding, String>) -> Vec<String> {
    let way = match finding {
        Ok(Finding::Counterexample(way)) => way,
        Ok(Finding::Waits(wait)) => &wait.way,
        other => panic!("a run: {other:?}"),
    };
    way.iter().map(ToString::to_string).collect()
}

#[test]
fn the_machine_makes_the_runs_of_tlc_again() {
    let runs = [(INVARIANT, 0), (FIRST, 1), (STEP, 2), (REST, 3)];
    let all = found(BROKEN, &runs);
    let shown: Vec<_> = all.iter().map(inputs).collect();
    assert_eq!(
        shown,
        [
            vec!["Left: Quiet -> Quiet", "Left: Quiet -> Loud"],
            vec![],
            vec!["Report: Quiet -> Quiet, emits [Told 1, Told 1, Rang]"],
            vec!["Set { on = true }: Quiet -> Quiet"],
        ]
    );
    // the last action has its name again where nothing more happens
    let Ok(Finding::Waits(rest)) = &all[3] else {
        panic!("a run that rests");
    };
    assert_eq!(rest.again, 1);

    // two reports in the same state are two steps, and the last step leads back
    let all = found(RULES, &[(LOOP, 1)]);
    let Ok(Finding::Waits(wait)) = &all[0] else {
        panic!("a run without an end: {all:?}");
    };
    let shown: Vec<_> = wait.way.iter().map(|step| step.input.to_string()).collect();
    assert_eq!(
        (shown.join(", "), wait.again, &wait.fair[0].how),
        (
            "Set { on = true }, Report, Set { on = false }, Left, Report, Set { on = false }, Set { on = true }".to_owned(),
            1,
            &How::Taken(4)
        )
    );
}

type Edit<'a> = &'a dyn Fn(&mut Value);

/// The parts of a file in another order are the same run. A run of something
/// else is none, whatever it says of the condition.
#[test]
fn a_run_that_the_machine_does_not_make_is_refused() {
    let edited = |of: &str, edit: &dyn Fn(&mut Value)| {
        let mut file: Value = serde_json::from_str(of).expect("JSON");
        edit(&mut file["counterexample"]);
        file.to_string()
    };
    let turned = edited(INVARIANT, &|run| {
        for name in ["state", "action"] {
            run[name].as_array_mut().expect("a list").reverse();
        }
    });
    assert!(found(BROKEN, &[(&turned, 0)])[0].is_ok());

    let shown = json!({ "phase": ["Loud"] });
    let edits: [(&str, &str, Edit<'_>); 9] = [
        (
            "it has no list `counterexample.action`",
            INVARIANT,
            &|run| {
                run.as_object_mut().expect("fields").remove("action");
            },
        ),
        ("it has state 2 twice", INVARIANT, &|run| {
            run["state"][2][0] = json!(2);
        }),
        ("a step leads from 1 to 3", INVARIANT, &|run| {
            run["action"][0][2] = run["state"][2].clone();
        }),
        ("a step between two states is missing", INVARIANT, &|run| {
            run["action"].as_array_mut().expect("steps").pop();
        }),
        (
            "the step from 1 to 2 is of other states",
            INVARIANT,
            &|run| {
                run["state"][1][1]["shown"] = shown.clone();
            },
        ),
        (
            "in state 2, `state[3]` is 1, and the machine has 0",
            INVARIANT,
            &|run| {
                // `Set` leaves the number at 0 or 1, and this one was for 0
                run["action"][0][1] = json!({ "name": "Do_Set", "context": { "i": 4 } });
            },
        ),
        ("`Do_Ring` is no action of the module", INVARIANT, &|run| {
            run["action"][0][1]["name"] = json!("Do_Ring");
        }),
        ("`Do_Left` has no input 2", INVARIANT, &|run| {
            run["action"][0][1]["context"]["i"] = json!(2);
        }),
        ("two steps lead on from 2", REST, &|run| {
            let end = run["action"][1].clone();
            run["action"].as_array_mut().expect("steps").push(end);
        }),
    ];
    for (why, of, edit) in edits {
        let property = if of == REST { 3 } else { 0 };
        let found = found(BROKEN, &[(&edited(of, edit), property)]);
        assert_eq!(found[0].as_ref().map(|_| ()), Err(&why.to_owned()));
    }
}

#[test]
fn a_run_shows_only_what_the_condition_asks() {
    let fair = changed(BROKEN, "\n}\n", "\n\n  fairness weak Left\n}\n");
    let all = found(&fair, &[(REST, 3), (STEP, 0), (INVARIANT, 3)]);
    let why = all
        .iter()
        .map(|one| one.as_ref().map(|_| ()).expect_err("no such run"));
    assert_eq!(
        why.collect::<Vec<_>>(),
        [
            "it puts off `Left` for ever",
            "the condition holds after its last step",
            "a run of this kind says nothing of the condition",
        ]
    );
}
