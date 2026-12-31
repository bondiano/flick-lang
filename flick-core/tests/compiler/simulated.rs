//! Runs of a machine that a person leads: what each choice comes to, and the
//! run as a scenario of a spec.

use std::fmt::Write as _;

use flick_core::project::Descriptions;
use flick_core::source::SourceMap;
use flick_explore::Explored;
use flick_explore::form::Inputs;
use flick_explore::simulate::{
    Answer, Choice, Command, Held, LONGEST, Moment, Simulated, Stopped, simulate,
};
use flick_spec::Levels;
use serde_json::{Value, json};

use crate::charts::{changed, editor};
use crate::machines::compiled;
use crate::specs::{results, upload};

/// Runs the choices on the machine of `App.Upload`, where `Token` is a type
/// that hides its constructors.
fn led(machine: &str, choices: &[Value]) -> Simulated {
    let mut sources = SourceMap::default();
    let compilation = compiled(&[("Upload", machine)], &mut sources);
    let code = Descriptions::new(&compilation.modules);
    let found = code.machines().remove(0);
    let machine = found.machine.expect("a description");
    let chart = found.chart.expect("its rules");
    let mut reader = code.reader();
    let levels = Levels::new(&mut reader, (&chart.code, &chart.name)).expect("its levels");
    let choices: Vec<Choice> = choices
        .iter()
        .map(|choice| serde_json::from_value(choice.clone()).expect("a choice"))
        .collect();
    let inputs = Inputs {
        model: Explored::Machine(&machine),
        machine: &machine,
        hides: &|_, ty| ty == "Token",
    };
    simulate(inputs, &mut reader, Some(&levels), &choices).expect("a run")
}

fn send(name: &str, fields: impl Into<Value>) -> Value {
    json!({ "input": { "con": name, "fields": fields.into() } })
}

fn append(count: &str) -> Value {
    send("Append", json!([{ "count": count }]))
}

fn complete(step: usize, place: usize, name: &str) -> Value {
    json!({ "of": { "step": step, "place": place }, "input": { "con": name, "fields": [] } })
}

fn moment(at: &Moment) -> String {
    let fields = at.fields.iter();
    let fields = fields.map(|Held { label, value }| format!(" {label}={value}"));
    format!("{}{}", at.phase, fields.collect::<String>())
}

fn told(run: &Simulated) -> String {
    let mut out = format!("start: {}\n", moment(&run.start));
    for step in &run.steps {
        writeln!(
            out,
            "{}: {:?} {} [{}]",
            step.input,
            step.answer,
            moment(&step.after),
            step.commands.join(", ")
        )
        .expect("text");
        for inner in &step.inside {
            let looked = inner.looked.iter();
            let looked: Vec<_> = looked
                .map(|one| {
                    let rule = one.rule.as_deref().unwrap_or("-");
                    format!("{} {rule} {:?}", one.state, one.answer)
                })
                .collect();
            let parts = inner.parts.iter();
            let parts: Vec<_> = parts
                .map(|part| {
                    let state = part.state.as_deref().unwrap_or("");
                    format!("{:?} {state} [{}]", part.of, part.commands.join(", "))
                })
                .collect();
            writeln!(
                out,
                "  {}: {} | {} | in {}, waiting [{}]",
                inner.input,
                looked.join(", "),
                parts.join(", "),
                moment(&inner.after),
                inner.waiting.join(", ")
            )
            .expect("text");
        }
    }
    for waits in &run.awaited {
        let Command { step, place } = waits.command;
        writeln!(
            out,
            "{step}.{place} {}: {}, settled {:?}",
            waits.text,
            waits.outcomes.join(" "),
            waits.settled
        )
        .expect("text");
    }
    writeln!(out, "stopped: {:?}\n{}", run.stopped, run.scenario).expect("text");
    out
}

/// The scenario that the run gives passes as one of a spec, which imports what
/// a fault and the values inside an input are named by.
fn kept(machine: &str, run: &Simulated) {
    let rules = format!(
        "import App.Upload exposing (..)\nimport Machine\n\nspec UploadRules for Upload {{\n{}}}",
        run.scenario
    );
    let result = results(machine, &rules);
    assert!(result.starts_with("simulated: passed"), "{rules}\n{result}");
}

fn until_published() -> Vec<Value> {
    vec![
        append("2"),
        send("Report", json!([])),
        append("3"),
        send("Seal", json!([])),
        send("Publish", json!([])),
    ]
}

#[test]
fn a_run_tells_a_refusal_from_a_step_that_changes_nothing() {
    let mut choices = until_published();
    choices.extend([send("Cancel", json!([])), send("Cancel", json!([]))]);
    let run = led(&upload(), &choices);
    insta::assert_snapshot!(told(&run));
    kept(&upload(), &run);
}

#[test]
fn an_outcome_is_taken_from_a_command_that_waits_for_one() {
    let mut choices = until_published();
    // the second command of the fifth step is `Commit 2`
    let published = [&choices[..], &[complete(5, 1, "CommitConfirmed")]].concat();
    let published = led(&upload(), &published);
    assert_eq!(published.steps[5].after.phase, "Published");
    kept(&upload(), &published);

    choices.extend([
        send("Cancel", json!([])),
        complete(5, 1, "ResolvedAbsent"),
        complete(5, 1, "ResolvedPublished"),
    ]);
    let resolved = led(&upload(), &choices);
    insta::assert_snapshot!(told(&resolved));
    kept(&upload(), &resolved);
    // the same choices give the same run, and the other run is as it was
    assert_eq!(told(&led(&upload(), &choices)), told(&resolved));

    // an outcome is no event, and nothing waits for that of another command
    for wrong in [
        send("CommitConfirmed", json!([])),
        complete(5, 0, "CommitConfirmed"),
        complete(9, 0, "CommitConfirmed"),
    ] {
        let run = led(&upload(), &[&until_published()[..], &[wrong]].concat());
        assert_eq!(run.steps.len(), 5);
        assert!(run.stopped.is_some());
    }
}

#[test]
fn a_chart_shows_what_is_left_entered_and_raised() {
    let close = |force: bool| send("Close", json!([{ "force": force }]));
    let choices = [
        close(false),
        send("Refresh", json!([])),
        close(true),
        send("Refresh", json!([])),
    ];
    let run = led(&editor(), &choices);
    insta::assert_snapshot!(told(&run));
    kept(&editor(), &run);
}

#[test]
fn a_fault_leaves_the_state_as_it_was() {
    let close = send("Close", json!([{ "force": false }]));
    let halt = |from: &str, to: &str| {
        let machine = changed(&editor(), from, to);
        let run = led(&machine, &[close.clone(), send("Refresh", json!([]))]);
        assert_eq!(run.steps[0].after, run.start);
        assert_eq!(run.steps[0].commands, [""; 0]);
        assert_eq!(run.steps[1].answer, Answer::Accepted);
        kept(&machine, &run);
        (run.steps[0].answer.clone(), run.steps[0].inside.len())
    };
    let queue = halt(
        "raise Save raise Notify",
        "raise Save raise Notify raise Notify",
    );
    assert_eq!(queue.0, Answer::QueueFull { queue: 2 });
    let steps = halt("microsteps = 3", "microsteps = 2");
    assert_eq!(steps, (Answer::StepsExceeded { microsteps: 2 }, 2));
    let circle = halt("-> stay emit Notified", "-> stay raise Notify");
    assert!(matches!(circle.0, Answer::Cycle { .. }), "{circle:?}");
    let refused = halt("  on Open + Notify -> stay emit Notified\n", "");
    let (event, why) = ("Notify".into(), "Unhandled".into());
    // the event that no rule takes is shown with the states that were asked
    assert_eq!(refused, (Answer::EventRefused { event, why }, 3));
}

const PARCEL: &str = "module App.Upload exposing (..)

import Machine exposing (plugin machine)

type Token = Token String
type Size = Small | Box { width : Int8; sides : List UInt8 }

machine Parcel {
  data { sent : Int }
  initial Idle { sent = 0 }
  state Idle
  event Send { size : Size; weight : Float; to : (String, Option Int) } | Sign Token | Ring
  command Note
  on Idle + Send { size = _; weight; to = _ } when weight > 0.5 -> stay { sent = data.sent + 1 }
  on Idle + Ring -> stay
  otherwise reject
}
";

#[test]
fn an_input_is_filled_in_by_the_shape_of_its_type() {
    let parcel = |size: Value, weight: &str, to: Value| json!({ "input": { "con": "Send", "fields": [{ "size": size, "weight": weight, "to": to }] } });
    let small = json!({ "con": "Small" });
    let some = |n: &str| json!(["Ada", { "con": "Some", "fields": [n] }]);
    let wide = |width: &str, sides: &[&str]| json!({ "con": "Box", "fields": [{ "width": width, "sides": sides }] });
    let run = led(
        PARCEL,
        &[
            parcel(small.clone(), "0.25", json!(["", { "con": "None" }])),
            parcel(wide("-128", &["0", "255"]), " 1e3 ", some("-7")),
        ],
    );
    let forms = serde_json::to_string_pretty(&run.forms).expect("JSON");
    insta::assert_snapshot!(forms);
    insta::assert_snapshot!(told(&run));
    kept(PARCEL, &run);

    let mut wrong = String::new();
    for choice in [
        parcel(wide("128", &[]), "1", some("1")),
        parcel(wide("1", &["0", "-1"]), "1", some("1")),
        parcel(wide("1.5", &[]), "1", some("1")),
        parcel(small.clone(), "NaN", some("1")),
        parcel(small.clone(), "", some("1")),
        parcel(small.clone(), "1", some("one")),
        parcel(small.clone(), "1", json!(["Ada"])),
        parcel(json!({ "con": "Large" }), "1", some("1")),
        parcel(Value::Null, "1", some("1")),
        json!({ "input": { "con": "Sign", "fields": [{ "con": "Token", "fields": ["x"] }] } }),
        json!({ "input": { "con": "Send" } }),
        json!({ "input": { "con": "Nothing" } }),
        json!({ "input": 1 }),
    ] {
        let run = led(PARCEL, &[send("Ring", json!([])), choice]);
        assert_eq!(run.steps.len(), 1);
        writeln!(wrong, "{:?}", run.stopped.expect("no input")).expect("text");
    }
    insta::assert_snapshot!(wrong);
}

const GROWING: &str = "module App.Upload exposing (..)

import Machine exposing (plugin machine)

type Token = Token String
type Grow a = One a | More (Grow (a, a))
type Tree = Leaf | Fork Tree Tree

machine Growing {
  data { text : String; token : Token }
  initial Idle { text = \"ab\"; token = Token \"key\" }
  state Idle
  event Put (Grow Bool) | Plant Tree | Double | Sign
  command Signed Token
  on Idle + Put _ -> stay
  on Idle + Plant _ -> stay
  on Idle + Double -> stay { text = data.text ++ data.text }
  on Idle + Sign -> stay emit Signed data.token
  otherwise reject
}
";

#[test]
fn a_type_that_grows_inside_itself_has_an_end() {
    let leaf = json!({ "con": "Leaf" });
    let fork = json!({ "con": "Fork", "fields": [leaf, leaf] });
    let run = led(GROWING, &[send("Plant", vec![fork])]);
    assert_eq!(run.steps.len(), 1);
    // a type that holds itself as it is needs no such end
    let forms = serde_json::to_value(&run.forms).expect("JSON");
    let tree = json!([{ "name": "Leaf" }, { "name": "Fork", "fields": [{ "kind": "choice", "ty": "App.Upload.Tree" }, { "kind": "choice", "ty": "App.Upload.Tree" }] }]);
    assert_eq!(forms["types"]["App.Upload.Tree"], tree);
    let types = forms["types"].as_object().expect("types");
    let grown = types
        .keys()
        .filter(|name| name.starts_with("App.Upload.Grow"));
    assert_eq!(grown.count(), 8);
    let made = types
        .values()
        .flat_map(|made| made.as_array().expect("made"));
    let ends = made.filter(|made| made["name"] == "More" && made["fields"][0]["kind"] == "closed");
    assert_eq!(ends.count(), 1);
}

#[test]
fn a_run_ends_before_it_fills_the_memory() {
    let double = || send("Double", json!([]));
    let run = led(GROWING, &vec![double(); 40]);
    assert!(run.steps.len() < 25, "{}", run.steps.len());
    let stopped = run.stopped.expect("an end");
    assert!(
        matches!(&stopped, Stopped::TooLong | Stopped::Unknown { .. }),
        "{stopped:?}"
    );
    let run = led(GROWING, &vec![send("Sign", json!([])); LONGEST + 1]);
    assert_eq!(run.steps.len(), LONGEST);
    assert_eq!(run.stopped, Some(Stopped::TooLong));
}

#[test]
fn what_a_type_hides_is_shown_nowhere() {
    let run = led(GROWING, &[send("Sign", json!([]))]);
    let text = serde_json::to_string(&run).expect("JSON");
    assert!(!text.contains("key"), "{text}");
    assert_eq!(run.steps[0].commands, ["Signed _"]);
    let token = run.start.fields.iter().find(|held| held.label == "token");
    assert_eq!(token.expect("the field").value, "_");
    // a spec could not write it either
    assert!(!run.scenario.contains("Signed"), "{}", run.scenario);
    kept(GROWING, &run);
}
