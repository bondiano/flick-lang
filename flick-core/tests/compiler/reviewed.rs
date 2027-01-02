//! What a search found and what a program recorded, opened beside the chart:
//! the run of the same inputs now, and where the file says something else.

use std::fmt::Write as _;

use flick_core::project::{self, Descriptions, KnownSpec, Led, Replayed};
use flick_core::source::SourceMap;
use flick_explore::review::Wrong;
use flick_explore::simulate::{Answer, Moment};
use flick_explore::{Evidence, Explored, Record, Report, Tool, search};
use serde_json::{Value, json};

use crate::charts::{DESK, changed};
use crate::machines::{compiled, project_of};
use crate::specs::upload;
use crate::systems::client;
use crate::traces::{end, event, hidden, outcome, refused, run, shown, text, took, turn};

mod foreign;
mod stops;

type Modules<'a> = [(&'a str, &'a str)];

fn rules(text: &str) -> String {
    format!(
        "module App.Rules exposing (..)

import App.Upload as Upload
import Machine.Spec exposing (plugin spec)

{text}"
    )
}

/// The file that `flick spec verify --json` prints.
fn verified(modules: &Modules<'_>) -> String {
    let mut sources = SourceMap::default();
    let compilation = compiled(modules, &mut sources);
    let code = Descriptions::new(&compilation.modules);
    let (machines, specs) = (code.machines(), code.specs());
    let mut reader = code.reader();
    let mut records = Vec::new();
    for of in &specs {
        let known = KnownSpec::new(&machines, &mut reader, of).expect("a spec");
        let model = Explored::of(known.machine, &known.spec);
        let found = search(model, &mut reader, &known.spec);
        for (i, property) in known.spec.properties.iter().enumerate() {
            records.push(Record {
                claim: known.claim(property, &mut reader),
                evidence: Evidence::new(model, &mut reader, &known.spec, &found, i),
                at: None,
            });
        }
    }
    let tool = Tool {
        name: "test".into(),
        version: "1".into(),
    };
    serde_json::to_string(&Report::new(tool, records)).expect("JSON")
}

/// Opens the file beside the chart of `App.Upload`.
fn opened(modules: &Modules<'_>, led: Value) -> Replayed {
    opened_in("App.Upload", modules, led)
}

fn opened_in(viewed: &str, modules: &Modules<'_>, led: Value) -> Replayed {
    let mut sources = SourceMap::default();
    let (host, project, roots) = project_of(modules, &mut sources);
    let analysis = project::analyze(&host, &mut sources, Some(&project), &roots);
    let errors = analysis.diagnostics.iter().map(|d| &*d.message);
    assert_eq!(errors.collect::<Vec<_>>(), [""; 0]);
    let file = analysis.module(viewed).map(|module| module.file);
    let led: Led = serde_json::from_value(led).expect("a request");
    project::replayed(&analysis, &sources, file, &led)
}

fn asked(text: &str, at: impl Into<Option<usize>>, system: Option<&str>) -> Value {
    let at = at.into();
    let system = system.map(|name| json!({ "module": "App.Client", "name": name }));
    json!({ "module": "", "name": "", "choices": [], "system": system, "file": { "text": text, "at": at } })
}

fn moment(at: &Moment) -> String {
    let fields = at.fields.iter();
    let fields = fields.map(|one| format!(" {}={}", one.label, one.value));
    format!("{}{}", at.phase, fields.collect::<String>())
}

fn word(answer: &Answer) -> String {
    match answer {
        Answer::Accepted => "accepted".into(),
        other => format!("{other:?}"),
    }
}

fn parts(wrong: &Wrong) -> String {
    let answer = wrong.answer.then(|| "answer".to_owned());
    let commands = wrong
        .commands
        .iter()
        .map(|place| format!("command {place}"));
    let all = answer.into_iter().chain(wrong.fields.iter().cloned());
    all.chain(commands).collect::<Vec<_>>().join(", ")
}

/// Each step as the file has it, and under it what the machine does where
/// that is something else.
fn told(replayed: &Replayed) -> String {
    let Some(review) = &replayed.review else {
        return format!("refused: {}\n", replayed.refused.as_deref().unwrap_or("?"));
    };
    let mut out = format!("{} [{:?}]", review.titles[review.at], review.standing);
    if let Some(system) = &review.system {
        write!(out, " on {}", system.name).expect("text");
    }
    if let Some(system) = &review.claimed {
        write!(out, " and not on {}", system.name).expect("text");
    }
    let facts = &review.facts;
    writeln!(out, "\n  {}", facts.kind).expect("text");
    if let Some(it) = &facts.difference {
        writeln!(
            out,
            "  line {}: {}: {} | {}",
            it.line, it.what, it.recorded, it.expected
        )
        .expect("text");
    }
    let run = replayed.run.as_ref();
    let steps = run.map_or(&[][..], |run| &run.steps);
    for (i, one) in review.reviewed.recorded.iter().enumerate() {
        let commands = one.commands.iter();
        let commands: Vec<_> = commands
            .map(|text| text.as_deref().unwrap_or("?"))
            .collect();
        let mark = if one.differs { "≠" } else { " " };
        write!(out, "{mark} {i}. {}", one.input.as_deref().unwrap_or("-")).expect("text");
        write!(out, ": {}", one.answer.as_ref().map_or("-".into(), word)).expect("text");
        let after = one.after.as_ref().map_or_else(|| "-".into(), moment);
        write!(out, " {after} [{}]", commands.join(", ")).expect("text");
        for sent in &one.sent {
            write!(out, " {} is {}", sent.place, sent.attempt).expect("text");
        }
        for why in &one.left_out {
            write!(out, " left out: {why}").expect("text");
        }
        out.push('\n');
        match i.checked_sub(1).map(|i| steps.get(i)) {
            Some(None) => out.push_str("     not run\n"),
            Some(Some(step)) if one.differs => {
                let commands = step.commands.join(", ");
                let (answer, after) = (word(&step.answer), moment(&step.after));
                let wrong = parts(&one.wrong);
                writeln!(out, "     now: {answer} {after} [{commands}] ({wrong})").expect("text");
            }
            _ => {}
        }
        for undone in review.reviewed.undone.iter().filter(|one| one.step == i) {
            let said = &undone.said;
            let mark = if said.differs { "≠" } else { " " };
            let input = said.input.as_deref().unwrap_or("?");
            let answer = said.answer.as_ref().map_or("-".into(), word);
            writeln!(out, "{mark}    not kept: {input}: {answer}, {}", undone.why).expect("text");
        }
    }
    if let Some(again) = review.reviewed.again {
        writeln!(out, "  then {again:?}").expect("text");
    }
    out
}

/// The run of `traces`, written against this machine.
fn trace(machine: &str) -> Vec<Value> {
    of(machine, run())
}

/// The lines as a program with this machine writes them.
fn of(machine: &str, lines: Vec<Value>) -> Vec<Value> {
    of_module("App.Upload", &[("Upload", machine)], lines)
}

fn of_module(name: &str, modules: &Modules<'_>, mut lines: Vec<Value>) -> Vec<Value> {
    let mut sources = SourceMap::default();
    let compilation = compiled(modules, &mut sources);
    let mut machines = Descriptions::new(&compilation.modules).machines();
    machines.retain(|found| found.value.module == name);
    let digest = machines.remove(0).digest.expect("a digest");
    lines[0]["machine"] = json!({ "name": name, "digest": digest });
    lines
}

/// The steps that the file says something else of than the machine does.
fn marked(replayed: &Replayed) -> Vec<usize> {
    let review = replayed.review.as_ref().expect("a review");
    let steps = review.reviewed.recorded.iter().enumerate();
    steps
        .filter_map(|(i, one)| one.differs.then_some(i))
        .collect()
}

#[test]
fn a_recorded_run_is_gone_through_up_to_the_first_difference() {
    let machine = upload();
    let lines = trace(&machine);
    let with = |at: usize, line: Value| {
        let mut lines = lines.clone();
        lines[at] = line;
        text(&lines)
    };
    let publishing = |commands: &[&str]| took("Publishing", 2, commands);
    let mut out = String::new();
    for (name, file) in [
        ("as it was", text(&lines)),
        (
            "another payload",
            with(
                4,
                turn(4, &event("Publish"), &publishing(&["Audit", "Commit 3"])),
            ),
        ),
        (
            "another order",
            with(
                4,
                turn(4, &event("Publish"), &publishing(&["Commit 2", "Audit"])),
            ),
        ),
        (
            "an answer to the attempt before",
            with(
                11,
                turn(7, &outcome("a1", "CommitRejected"), &took("Sealed", 2, &[])),
            ),
        ),
        (
            "an event after the end",
            with(14, turn(10, &event("Seal"), &took("Sealed", 2, &[]))),
        ),
    ] {
        writeln!(out, "== {name}").expect("text");
        out.push_str(&told(&opened(
            &[("Upload", &machine)],
            asked(&file, 0, None),
        )));
    }
    insta::assert_snapshot!(out);
}

#[test]
fn a_file_that_does_not_say_all_never_passes_as_one_that_does() {
    let machine = upload();
    let lines = trace(&machine);
    let changed = |change: &dyn Fn(&mut Vec<Value>)| {
        let mut lines = lines.clone();
        change(&mut lines);
        text(&lines)
    };
    let guarded = machine.replace("count <= 4 - bytes", "count <= 5 - bytes");
    assert_ne!(guarded, machine);
    let mut out = String::new();
    for (name, machine, file) in [
        ("another guard", &guarded, text(&lines)),
        (
            "a gap",
            &machine,
            changed(&|lines| lines[3] = json!({ "_tag": "Gap", "_0": "the disk was full" })),
        ),
        (
            "a view and a command left out",
            &machine,
            changed(&|lines| {
                let took = json!({ "_tag": "Took", "_0": { "view": hidden(), "commands": [shown("Audit"), hidden()] } });
                lines[4] = turn(4, &event("Publish"), &took);
            }),
        ),
        (
            "an input left out",
            &machine,
            changed(&|lines| {
                let event = json!({ "_tag": "Event", "_0": hidden() });
                lines[2] = turn(2, &event, &refused("GuardFailed"));
            }),
        ),
        ("no end", &machine, changed(&|lines| drop(lines.pop()))),
        (
            "a line lost",
            &machine,
            changed(&|lines| {
                lines.remove(5);
            }),
        ),
        (
            "no start",
            &machine,
            changed(&|lines| drop(lines.remove(0))),
        ),
        (
            "another version",
            &machine,
            changed(&|lines| lines[0]["version"] = json!(2)),
        ),
        (
            "two runs",
            &machine,
            changed(&|lines| lines.push(end(10, 14))),
        ),
        (
            "no file of ours",
            &machine,
            "{\"format\": \"other\"}".into(),
        ),
    ] {
        writeln!(out, "== {name}").expect("text");
        let replayed = opened(&[("Upload", machine)], asked(&file, 0, None));
        out.push_str(&told(&replayed));
        if let Some(facts) = replayed.review.map(|review| review.facts) {
            let (line, why) = (facts.line, facts.why);
            writeln!(out, "  up to line {line:?} because {why:?}").expect("text");
        }
    }
    insta::assert_snapshot!(out);
}

#[test]
fn a_decision_that_was_not_kept_is_told_at_the_state_it_was_made_in() {
    let machine = upload();
    let lines = trace(&machine);
    let undone = |decided: &Value| {
        json!({ "_tag": "Undone", "_0": {
            "after": 3, "input": event("Publish"), "decided": decided, "why": "another one was first",
        } })
    };
    let mut out = String::new();
    let publishing = took("Publishing", 2, &["Audit", "Commit 2"]);
    for (name, decided) in [
        ("as the machine", publishing),
        ("otherwise", refused("Unhandled")),
    ] {
        let mut lines = lines.clone();
        // the turn that another one took is kept before
        lines.insert(5, undone(&decided));
        *lines.last_mut().expect("an end") = end(10, 15);
        writeln!(out, "== {name}").expect("text");
        out.push_str(&told(&opened(
            &[("Upload", &machine)],
            asked(&text(&lines), 0, None),
        )));
    }
    insta::assert_snapshot!(out);
}

/// The client that takes a late answer for one to its last attempt ends with
/// two attempts open. The other client gets the same five inputs.
#[test]
fn a_counterexample_is_held_beside_the_client_that_is_right() {
    let [(_, upload), (_, client)] = client();
    let rules = rules(
        "spec Faulty for Upload {
  adapter Client.faulty
  invariant \"one outstanding commit\" on state = state.recipient.pending_count <= 1
}

spec Silent for Upload {
  adapter Client.volatile
  temporal \"resolution\" = phase Uncertain leads_to (phase Sealed or phase Published)
  fairness weak Deliver
}
",
    )
    .replace(
        "import App.Upload",
        "import App.Client as Client\nimport App.Upload",
    );
    let modules = [
        ("Upload", &*upload),
        ("Client", &*client),
        ("Rules", &*rules),
    ];
    let file = verified(&modules);
    let mut out = String::new();
    let broken = opened(&modules, asked(&file, 0, None));
    out.push_str(&told(&broken));
    out.push_str(&broken.run.as_ref().expect("a run").scenario);
    let right = opened(&modules, asked(&file, 0, Some("volatile")));
    let review = right.review.as_ref().expect("a review");
    let names = review.systems.iter().map(|one| &*one.name);
    assert_eq!(names.collect::<Vec<_>>(), ["faulty", "volatile"]);
    out.push_str(&told(&right));
    let titles = review.titles.iter();
    let silent = titles
        .clone()
        .position(|title| title == "Silent: resolution");
    let silent = silent.expect("the property of runs");
    let waits = opened(&modules, asked(&file, silent, None));
    out.push_str(&told(&waits));
    // without a picked record it is the first that something breaks
    let mut rest: Value = serde_json::from_str(&file).expect("JSON");
    rest["records"].as_array_mut().expect("records").remove(0);
    let first = opened(&modules, asked(&rest.to_string(), None, None));
    let first = first.review.expect("a review");
    assert!(first.at > 0, "one that holds is before it");
    assert_eq!(first.titles[first.at], "Silent: resolution");
    let fair = &waits.review.as_ref().expect("a review").facts.fair;
    writeln!(out, "  {fair:?}").expect("text");
    insta::assert_snapshot!(out);

    // the run goes on from there by hand
    let on = |system: &str| {
        let publish = json!({ "input": { "con": "Publish" } });
        let system = json!({ "module": "App.Client", "name": system });
        opened(
            &modules,
            json!({ "module": "App.Upload", "name": "State$machine", "choices": [publish], "system": system }),
        )
    };
    let ran = on("volatile").run.expect("a run");
    assert_eq!(ran.steps[0].after.phase, "Publishing");
    let none = on("other").unsupported.expect("a reason");
    assert_eq!(none.what, "a system that no spec is checked on");
}

/// In a search of a machine alone an outcome is of no command, and may come
/// where none waits for it.
#[test]
fn an_outcome_that_no_command_waits_for_is_given_all_the_same() {
    let machine = upload();
    let open = "is_over : Upload.Phase -> Bool
let is_over phase =
  match phase with
  | Upload.Published -> true
  | _ -> false

spec Rules for Upload {
  invariant \"never published\" on state = not (is_over state.phase)
  explore bounded { event_domain Append.count = [1] }
}
";
    let rules = rules(open);
    let modules = [("Upload", &*machine), ("Rules", &*rules)];
    let file = verified(&modules);
    let found = opened(&modules, asked(&file, 0, None));
    let steps = &found.run.as_ref().expect("a run").steps;
    let mut out = told(&found);
    assert!(steps.last().is_some_and(|step| step.of.is_some()), "{out}");

    // the first outcome again, before anything was published
    let mut twice: Value = serde_json::from_str(&file).expect("JSON");
    let steps = &mut twice["records"][0]["evidence"]["steps"];
    let last = steps.as_array().and_then(|all| all.last()).cloned();
    *steps = json!([last.expect("a step")]);
    steps[0]["occurrence"] = json!(1);
    let found = opened(&modules, asked(&twice.to_string(), 0, None));
    let run = found.run.as_ref().expect("a run");
    assert_eq!((run.steps[0].of, &*run.scenario), (None, ""));
    out.push_str(&told(&found));

    // the same file after the rules have changed
    let changed = machine.replace(
        "on Publishing + Cancel -> Uncertain",
        "on Publishing + Cancel -> stay",
    );
    assert_ne!(changed, machine);
    let other = open.replace("| Upload.Published", "| Upload.Sealed");
    let other = self::rules(&other);
    for modules in [
        [("Upload", &*changed), ("Rules", &*rules)],
        [("Upload", &*machine), ("Rules", &*other)],
        [
            ("Upload", &*machine),
            ("Rules", &*rules.replace("spec Rules", "spec Others")),
        ],
    ] {
        let found = opened(&modules, asked(&file, 0, None));
        writeln!(out, "{:?}", found.review.expect("a review").standing).expect("text");
    }
    insta::assert_snapshot!(out);
}

/// An input whose internal events come to no end is the last one of the file.
#[test]
fn a_fault_is_the_last_step() {
    let machine = changed(DESK, "-> stay emit Notified", "-> stay raise Notify");
    let rules = rules("spec Rules for Upload {\n  invariant \"any\" on state = true\n}\n");
    let modules = [("Upload", &*machine), ("Rules", &*rules)];
    let file = verified(&modules);
    let report: Report = serde_json::from_str(&file).expect("a report");
    let unsettled = (report.records.iter())
        .position(|one| matches!(one.evidence, Evidence::Unsettled { .. }))
        .expect("a fault");
    insta::assert_snapshot!(told(&opened(&modules, asked(&file, unsettled, None))));
}

/// A program writes a fault by its name only.
#[test]
fn a_recorded_fault_is_that_of_the_machine() {
    let faults = [
        (
            "-> stay emit Notified",
            "-> stay raise Notify",
            "StepsExceeded",
        ),
        (
            "raise Save raise Notify",
            "raise Save raise Notify raise Notify",
            "QueueFull",
        ),
        ("microsteps = 4", "microsteps = 2", "StepsExceeded"),
        (
            "  on Open + Notify -> stay emit Notified\n",
            "",
            "EventRefused",
        ),
    ];
    for (from, to, why) in faults {
        let machine = changed(DESK, from, to);
        let marks = |why: &str| {
            let lines = vec![
                run().remove(0),
                turn(1, &event("Close { force = false }"), &refused(why)),
                end(1, 1),
            ];
            let mut lines = of(&machine, lines);
            // so only the view compares, and no check does
            lines[0]["machine"]["digest"] = json!("another");
            let found = opened(&[("Upload", &machine)], asked(&text(&lines), 0, None));
            marked(&found)
        };
        assert_eq!(marks(why), [0; 0], "{why}");
        assert_eq!(marks(&format!("Denied (Unsettled {why})")), [0; 0], "{why}");
        assert_eq!(marks("Unhandled"), [1], "{why}");
    }
}
