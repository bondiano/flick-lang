//! What a `spec` block finds of its machine: a decision on known values, and
//! what each scenario comes to.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use flick_core::project::{Compilation, Descriptions};
use flick_core::source::SourceMap;
use flick_explore::{Explored, Spec, Verdict, run, spec};
use flick_ir::Lit;
use flick_spec::{Channel, Con, Decision, Machine, Place, Reader, Term};

use crate::machines::compiled;

/// The `Upload` of `tests/run/machine/upload.fl`, which runs on every backend
/// against an oracle, as a module.
pub fn upload() -> String {
    let fixture = include_str!("../../../tests/run/machine/upload.fl");
    let from = fixture.find("machine Upload {").expect("the block");
    let to = from + fixture[from..].find("\n}\n").expect("its end") + 3;
    format!(
        "module App.Upload exposing (..)

import Machine exposing (plugin machine)

fits : Int -> Int -> Bool
let fits bytes count = count > 0 && count <= 4 - bytes

{}",
        &fixture[from..to]
    )
}

fn machine_of(compilation: &Compilation) -> Machine {
    let mut found = Descriptions::new(&compilation.modules).machines();
    found.remove(0).machine.expect("a description")
}

fn event(ty: &str, name: &str, count: Option<i32>) -> Term {
    let con = Con {
        module: "App.Upload".into(),
        ty: ty.into(),
        name: name.into(),
        at: Place::default(),
    };
    let field = |count| Term::record(vec![("count".into(), Term::Lit(Lit::Int(count)))]);
    Term::Con(con, count.map(field).into_iter().collect())
}

/// The oracle of `upload.fl`.
fn expected(phase: &str, bytes: i32, input: &str, count: Option<i32>) -> String {
    let go = |to: &str, commands: &str| format!("{to} {bytes} [{commands}]");
    match (phase, input) {
        ("Published" | "Aborted", _) => "Terminal".into(),
        (_, "Report") => go(phase, &format!("Progress {bytes}")),
        ("Uncertain", "Cancel") => "Denied Pending".into(),
        ("Publishing", "Cancel" | "OutcomeUnknown") => go("Uncertain", ""),
        (_, "Cancel") => go("Aborted", ""),
        ("Sealed", "Publish") => go("Publishing", &format!("Audit, Commit {bytes}")),
        ("Publishing", "CommitConfirmed") | ("Uncertain", "ResolvedPublished") => {
            go("Published", "")
        }
        ("Publishing", "CommitRejected") | ("Uncertain", "ResolvedAbsent") => go("Sealed", ""),
        ("Writing", "Seal") if bytes > 0 => go("Sealed", ""),
        ("Writing", "Append") if count.is_some_and(|n| n > 0 && n <= 4 - bytes) => {
            format!("Writing {} []", bytes + count.unwrap_or(0))
        }
        ("Writing", "Seal" | "Append") => "GuardFailed".into(),
        _ => "Unhandled".into(),
    }
}

#[test]
fn a_decision_on_values_is_that_of_the_program() {
    let compilation = compiled(&[("Upload", &upload())], &mut SourceMap::default());
    let machine = machine_of(&compilation);
    let counts = [i32::MIN, -1, 0, 1, 2, 3, 4, 5, i32::MAX];
    let appends = counts.map(|count| (Channel::Event, event("Event", "Append", Some(count))));
    let events = ["Report", "Seal", "Publish", "Cancel"];
    let events = events.map(|name| (Channel::Event, event("Event", name, None)));
    let completions =
        (machine.settles.keys()).map(|name| (Channel::Completion, event("Completion", name, None)));
    let inputs: Vec<(Channel, Term)> = (appends.into_iter())
        .chain(events)
        .chain(completions)
        .collect();
    assert_eq!(inputs.len(), 18);

    let mut states = vec![machine.initial.clone()];
    let mut at = 0;
    while let Some(state) = states.get(at).cloned() {
        at += 1;
        let shown = machine.show(&state).expect("a view");
        let Term::Lit(Lit::Int(bytes)) = shown.clone().field("bytes") else {
            panic!("no bytes in {shown}");
        };
        let phase = shown.field("phase").to_string();
        for (channel, input) in &inputs {
            let decision = machine.decide(*channel, &state, input).expect("a decision");
            let found = match decision {
                Decision::Accepted { state, commands } => {
                    let shown = machine.show(&state).expect("a view");
                    let commands = Term::List(commands);
                    if !states.contains(&state) {
                        states.push(state);
                    }
                    let [phase, bytes] = ["phase", "bytes"].map(|f| shown.clone().field(f));
                    format!("{phase} {bytes} {commands}")
                }
                Decision::Rejected(why) => why.to_string(),
            };
            let Term::Con(con, fields) = input else {
                panic!("{input}");
            };
            let count = fields.first().map(|given| given.clone().field("count"));
            let count = count.and_then(|count| match count {
                Term::Lit(Lit::Int(count)) => Some(count),
                _ => None,
            });
            let wanted = expected(&phase, bytes, &con.name, count);
            assert_eq!(found, wanted, "{phase} {bytes} + {input}");
        }
    }
    assert_eq!(states.len(), 26);
}

/// What `ask` finds of the machine of `App.Upload` and the spec of
/// `App.Rules`.
pub fn read<T>(
    machine: &str,
    rules: &str,
    ask: impl FnOnce(&Machine, &mut Reader<'_>, &Spec, &SourceMap) -> T,
) -> T {
    read_with(&[("Upload", machine)], rules, ask)
}

/// The same with more modules of `App` than the one of the machine.
pub fn read_with<T>(
    modules: &[(&str, &str)],
    rules: &str,
    ask: impl FnOnce(&Machine, &mut Reader<'_>, &Spec, &SourceMap) -> T,
) -> T {
    let mut sources = SourceMap::default();
    let rules = format!(
        "module App.Rules exposing (..)

import App.Upload as Upload
import Int
import List
import Machine.Spec exposing (plugin spec)

{rules}"
    );
    let modules = [modules, &[("Rules", &*rules)]].concat();
    let compilation = compiled(&modules, &mut sources);
    let code = Descriptions::new(&compilation.modules);
    let machine = machine_of(&compilation);
    let found = code.specs();
    let [found] = &found[..] else {
        panic!("one spec: {found:?}");
    };
    let mut reader = code.reader();
    let spec = spec(&mut reader, &machine, &found.value.code, &found.value.name).expect("a spec");
    ask(&machine, &mut reader, &spec, &sources)
}

/// The line of the source at a place.
pub fn line(sources: &SourceMap, at: &Place) -> String {
    let span = at.0.expect("a place");
    let source = sources.get(span.file);
    let line = source.line_col(span.start).0 as usize;
    let line = source.text.lines().nth(line).expect("a line");
    line.trim().to_owned()
}

/// Each scenario of the module `App.Rules` with what it came to.
pub fn results(machine: &str, rules: &str) -> String {
    read(machine, rules, scenarios)
}

pub fn scenarios(
    machine: &Machine,
    reader: &mut Reader<'_>,
    spec: &Spec,
    sources: &SourceMap,
) -> String {
    let line = |at: &Place| line(sources, at);
    let mut out = String::new();
    for scenario in &spec.scenarios {
        let ran = run(Explored::of(machine, spec), reader, scenario);
        let text = match &ran.verdict {
            Verdict::Passed => "passed".to_owned(),
            Verdict::Failed { what, at } => format!("{what}\n  at `{}`", line(at)),
            Verdict::Error { what, at } => format!("error: {what}\n  at `{}`", line(at)),
            Verdict::Unsupported(why) => {
                format!("unsupported: {}\n  at `{}`", why.what, line(&why.at))
            }
        };
        writeln!(out, "{}: {text}", scenario.name).expect("text");
        for occurrence in &ran.occurrences {
            writeln!(out, "  {occurrence}").expect("text");
            for rule in &occurrence.inside {
                writeln!(out, "    {rule}").expect("text");
            }
        }
    }
    out
}

const RULES: &str = r#"spec UploadRules for Upload {
  scenario "cannot publish before seal" {
    start
    send Append { count = 2 }
    send Publish expect rejected
    expect phase Writing
  }

  scenario "uncertain publication cannot be retried" {
    start
    send Append { count = 2 }
    send Report
    expect commands [Progress 2]
    send Append { count = 3 } expect rejected GuardFailed
    expect state.bytes == 2
    send Seal
    send Publish
    expect commands [Audit, Commit 2 as first]
    complete first OutcomeUnknown
    send Publish expect rejected Unhandled
    send Cancel expect rejected (Denied Pending)
    expect phase Uncertain
    complete first ResolvedPublished
    expect phase Published
    send Cancel expect rejected Terminal
  }

  scenario "bytes only grow" {
    start
    send Append { count = 2 }
    send Append { count = 1 }
    expect state.bytes == 3
  }
}
"#;

#[test]
fn a_scenario_finds_a_wrong_machine() {
    let right = upload();
    let names = |results: &str| -> BTreeSet<String> {
        let passed = results.lines().filter_map(|l| l.strip_suffix(": passed"));
        passed.map(ToOwned::to_owned).collect()
    };
    let all = names(&results(&right, RULES));
    assert_eq!(all.len(), 3);
    for (rule, instead, broken) in [
        (
            "  on Sealed + Publish -> Publishing",
            "  on Writing + Publish -> Publishing\n  on Sealed + Publish -> Publishing",
            "cannot publish before seal",
        ),
        (
            "  otherwise reject",
            "  on Uncertain + Publish -> Publishing emit Audit emit Commit data.bytes\n  otherwise reject",
            "uncertain publication cannot be retried",
        ),
        (
            "data.bytes + count }",
            "if data.bytes > 0 then data.bytes - count else count }",
            "bytes only grow",
        ),
    ] {
        let wrong = right.replace(rule, instead);
        assert_ne!(wrong, right);
        let found = results(&wrong, RULES);
        let mut rest = all.clone();
        rest.remove(broken);
        assert_eq!(names(&found), rest, "{found}");
        // the same again, word for word
        assert_eq!(results(&wrong, RULES), found);
    }
}

#[test]
fn a_scenario_says_what_was_not_as_expected() {
    let rules = r#"contains_commit : List Upload.Command -> Bool
let contains_commit commands =
  List.any (fun | Upload.Commit _ -> true | _ -> false) commands

spec UploadRules for Upload {
  scenario "taken" {
    start
    send Append { count = 2 } expect rejected
  }
  scenario "refused" {
    start
    send Seal
  }
  scenario "another reason" {
    start
    send Seal expect rejected Unhandled
  }
  scenario "another phase" {
    start
    expect phase Sealed
  }
  scenario "other commands" {
    start
    send Append { count = 1 }
    send Report
    expect commands [Progress 2]
  }
  scenario "no commands after a refusal" {
    start
    send Report
    send Publish expect rejected
    expect commands []
  }
  scenario "a false condition" {
    start
    expect state.bytes > 0
  }
  scenario "an outcome of another command" {
    start
    send Append { count = 1 }
    send Seal
    send Publish
    expect commands [Audit as audit, Commit 1]
    complete audit CommitConfirmed
  }
  scenario "a late outcome" {
    start
    send Append { count = 1 }
    send Seal
    send Publish
    expect commands [Audit, Commit 1 as first]
    complete first CommitRejected
    send Publish
    expect commands [Audit, Commit 1 as second]
    complete first CommitConfirmed expect rejected
    expect phase Publishing
    complete second CommitConfirmed
    complete second CommitConfirmed
  }
  scenario "code no term says" {
    start
    expect Int.bit_and state.bytes 1 == 1
  }
}
"#;
    insta::assert_snapshot!(results(&upload(), rules));
}

/// A machine counts as the program does, and a condition over all whole
/// numbers, so it sees the sum that wrapped around.
#[test]
fn a_condition_sees_a_sum_that_wraps_around() {
    let counter = "module App.Upload exposing (..)

import Machine exposing (plugin machine)

machine Counter {
  data { count : Int }
  initial Counting { count = 2147483646 }
  state Counting
  event Up
  on Counting + Up -> stay { count = data.count + 1 }
  otherwise reject
}
";
    let rules = r#"spec Rules for Upload {
  scenario "a greater one" {
    start
    send Up
    expect state.count + 1 > state.count
    expect state.count + 1 > 2147483647
    send Up
    expect state.count >= 0
  }
}
"#;
    insta::assert_snapshot!(results(counter, rules));
}

#[test]
fn a_command_has_one_name_and_one_last_outcome() {
    let work = "module App.Upload exposing (..)

import Machine exposing (plugin machine)

machine Worker {
  data { tries : Int }
  initial Idle { tries = 0 }
  state Idle | Busy
  terminal Done
  event Go | Pay BigInt
  command Work | Said BigInt
  completion Work = Worked | Failed
  on Idle + Go -> Busy emit Work
  on Idle + Pay sum -> stay emit Said sum
  on Busy + Worked -> Done
  on Busy + Failed -> stay { tries = data.tries + 1 } emit Work
  otherwise reject
}
";
    let rules = r#"spec Rules for Upload {
  scenario "one name" {
    start
    send Go
    expect commands [Work as first]
    expect commands [Work as second]
  }
  scenario "the outcome of a try that was made again" {
    start
    send Go
    expect commands [Work as first]
    complete first Failed
    expect commands [Work as second]
    complete first Failed expect rejected
    complete first Worked expect rejected
    complete second Worked
    expect phase Done
  }
  scenario "a number written another way" {
    start
    send Pay 16n
    expect commands [Said 0x10n]
  }
}
"#;
    insta::assert_snapshot!(results(work, rules));
}
