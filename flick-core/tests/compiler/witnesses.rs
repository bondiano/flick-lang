//! Runs that TLC 1.8.0 found in modules of these specs, as it wrote them. The
//! machine makes each again, and refuses one that says something else.

use flick_core::project::{Descriptions, KnownSpec};
use flick_core::source::SourceMap;
use flick_explore::tla::{Map, Witness};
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
    found_with(rules, runs, &|_| {})
}

/// The same with another map beside the runs.
fn found_with(
    rules: &str,
    runs: &[(&str, usize)],
    edit: &dyn Fn(&mut Map),
) -> Vec<Result<Finding, String>> {
    let mut sources = SourceMap::default();
    let compilation = compiled(&[("Upload", BELL), ("Rules", rules)], &mut sources);
    let code = Descriptions::new(&compilation.modules);
    let (machines, specs) = (code.machines(), code.specs());
    let mut reader = code.reader();
    let known = KnownSpec::new(&machines, &mut reader, &specs[0]).expect("a spec");
    let (_, exported, found) = known.exported(&mut reader, &sources).expect("a module");
    let (mut map, spec) = (exported.map.clone(), &known.spec);
    edit(&mut map);
    let model = Explored::of(known.machine, spec);
    let judge = |&(run, property): &(&str, usize)| {
        let run = Witness::read(run, &map)?;
        let property = &spec.properties[property];
        run.finding(
            model,
            &mut reader,
            spec,
            property,
            (&exported, Some(&found.reached)),
        )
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

/// Gives a variable another value in state `n`, or none for null, everywhere in
/// the file.
fn write(run: &mut Value, n: usize, name: &str, to: &Value) {
    let steps = run["action"].as_array_mut().expect("steps");
    let ends = steps.iter_mut().flat_map(|step| {
        let [from, _, to] = &mut step.as_array_mut().expect("a step")[..] else {
            panic!("a step");
        };
        [from, to]
    });
    let given = |state: &mut Value| {
        let variables = state[1].as_object_mut().expect("variables");
        match to {
            Value::Null => variables.remove(name),
            to => variables.insert(name.into(), to.clone()),
        };
    };
    ends.filter(|state| state[0] == n).for_each(given);
    given(&mut run["state"][n - 1]);
}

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
    let set =
        |n: usize, name: &'static str, to: Value| move |run: &mut Value| write(run, n, name, &to);
    let edits: [(&str, &str, Edit<'_>); 16] = [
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
            "in state 2, `state[3]` is not what the machine has",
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
        // what a program keeps to itself is in no message
        ("one of its actions has no two states", INVARIANT, &|run| {
            run["action"][0] = json!(["secret"]);
        }),
        // what only counts is of the same run
        (
            "in state 1, `at` is not 1",
            INVARIANT,
            &set(1, "at", Value::Null),
        ),
        (
            "in state 2, `turn` is not 1",
            STEP,
            &set(2, "turn", Value::Null),
        ),
        (
            "in state 2, `at` is not 2",
            INVARIANT,
            &set(2, "at", json!(3)),
        ),
        (
            "in state 2, `last` is not [1,1]",
            INVARIANT,
            &set(2, "last", json!([1, 2])),
        ),
        (
            "in state 2, `turn` is not 1",
            STEP,
            &set(2, "turn", json!(0)),
        ),
        (
            "in state 1, `shown.phase[1]` is \"Loud\", and the machine has \"Quiet\"",
            INVARIANT,
            &set(1, "shown", shown.clone()),
        ),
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

type MapEdit<'a> = &'a dyn Fn(&mut Map);

/// The numbers of a run mean nothing without the map that they are of.
#[test]
fn a_run_of_another_module_is_refused() {
    let edits: [(&str, MapEdit<'_>); 4] = [
        ("its map is no `flick-tla` 1", &|map| map.version = 2),
        ("its map is no `flick-tla` 1", &|map| {
            map.format = "flick-system".into();
        }),
        (
            "it is of another system than the spec is checked on now",
            &|map| map.system = "0".repeat(64),
        ),
        // its actions would take other inputs
        ("it is of another module than the spec has now", &|map| {
            map.inputs.reverse();
        }),
    ];
    for (why, edit) in edits {
        let found = found_with(BROKEN, &[(INVARIANT, 0)], edit);
        assert_eq!(found[0].as_ref().map(|_| ()), Err(&why.to_owned()));
    }
}
