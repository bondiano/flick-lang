//! A recorded run against the rules of the machine: a run that follows them,
//! and one line changed at a time.

use std::fmt::Write as _;

use flick_explore::trace::{Checked, Trace, Verdict, check};
use flick_explore::{Evidence, Taken};
use serde_json::{Value, json};

use crate::specs::{read, upload};

const NONE: &str = "spec None for Upload {
  scenario \"starts\" {
    start
  }
}
";

fn shown(text: &str) -> Value {
    json!({ "_tag": "Shown", "_0": text })
}

fn hidden() -> Value {
    json!({ "_tag": "Redacted", "_0": "private" })
}

fn event(text: &str) -> Value {
    json!({ "_tag": "Event", "_0": shown(text) })
}

fn outcome(attempt: &str, text: &str) -> Value {
    json!({ "_tag": "Outcome", "_0": { "attempt": attempt, "was": shown(text) } })
}

fn took(phase: &str, bytes: i32, commands: &[&str]) -> Value {
    let commands: Vec<_> = commands.iter().copied().map(shown).collect();
    let view = shown(&format!("{{ bytes = {bytes}, phase = {phase} }}"));
    json!({ "_tag": "Took", "_0": { "view": view, "commands": commands } })
}

fn refused(why: &str) -> Value {
    json!({ "_tag": "Refused", "_0": shown(why) })
}

fn turn(turn: usize, input: &Value, decided: &Value) -> Value {
    json!({ "_tag": "Turn", "_0": { "turn": turn, "input": input, "decided": decided } })
}

fn sent(turn: usize, command: usize, attempt: &str) -> Value {
    json!({ "_tag": "Sent", "_0": { "turn": turn, "command": command, "attempt": attempt } })
}

fn late(attempt: &str, text: &str) -> Value {
    json!({ "_tag": "Late", "_0": { "attempt": attempt, "outcome": shown(text) } })
}

fn end(turns: usize, lines: usize) -> Value {
    json!({ "_tag": "End", "_0": { "turns": turns, "lines": lines } })
}

/// The first line of a file, then a commit that is rejected, one that nobody
/// knows the end of, and one more while the answer to the first comes twice.
fn run() -> Vec<Value> {
    let publishing = took("Publishing", 2, &["Audit", "Commit 2"]);
    vec![
        json!({
            "format": "flick-machine-trace",
            "version": 1,
            "machine": { "name": "App.Upload", "digest": "" },
            "adapter": { "name": "by hand", "version": "1" },
        }),
        turn(1, &event("Append { count = 2 }"), &took("Writing", 2, &[])),
        turn(2, &event("Append { count = 9 }"), &refused("GuardFailed")),
        turn(3, &event("Seal"), &took("Sealed", 2, &[])),
        turn(4, &event("Publish"), &publishing),
        sent(4, 2, "a1"),
        turn(5, &outcome("a1", "CommitRejected"), &took("Sealed", 2, &[])),
        turn(6, &event("Publish"), &publishing),
        sent(6, 1, "log"),
        sent(6, 2, "a2"),
        late("a1", "CommitRejected"),
        turn(
            7,
            &outcome("a2", "OutcomeUnknown"),
            &took("Uncertain", 2, &[]),
        ),
        turn(8, &event("Cancel"), &refused("Denied Pending")),
        turn(
            9,
            &outcome("a2", "ResolvedPublished"),
            &took("Published", 2, &[]),
        ),
        turn(10, &event("Seal"), &refused("Terminal")),
        end(10, 14),
    ]
}

fn text(lines: &[Value]) -> String {
    let lines: Vec<_> = lines.iter().map(Value::to_string).collect();
    lines.join("\n") + "\n"
}

/// What each file comes to.
fn verdicts(files: &[(&str, String)]) -> String {
    verdicts_of(&upload(), files)
}

fn verdicts_of(machine: &str, files: &[(&str, String)]) -> String {
    read(machine, NONE, |machine, _, _, _| {
        let mut out = String::new();
        for (name, file) in files {
            let said = match Trace::read(file) {
                Ok(trace) => {
                    let checked = check(machine, &trace);
                    let evidence = checked.evidence(machine, &trace.start.adapter);
                    let broken = matches!(checked.verdict, Verdict::Broken { .. });
                    assert_eq!(evidence.is_none(), broken, "{name}");
                    if let Some(Evidence::Divergence { steps, .. }) = &evidence {
                        let numbers: Vec<_> =
                            steps.iter().map(|step: &Taken| step.occurrence).collect();
                        assert_eq!(numbers, (1..=steps.len()).collect::<Vec<_>>(), "{name}");
                    }
                    say(&checked)
                }
                Err(why) => format!("unreadable: {why}"),
            };
            writeln!(out, "{name}\n  {said}").expect("text");
        }
        out
    })
}

fn say(checked: &Checked) -> String {
    let seen = &checked.seen;
    match &checked.verdict {
        Verdict::Conforms => format!(
            "conforms: {} turns, {} rejected, {} commands, {} sent, {} late, open {:?}",
            seen.turns, seen.rejected, seen.commands, seen.sent, seen.late, seen.open
        ),
        Verdict::Differs(it) => format!(
            "differs in line {}, turn {}, {}: {}\n    recorded {}\n    expected {}",
            it.line,
            it.turn,
            it.transition.as_deref().unwrap_or("no rule"),
            it.what,
            it.recorded,
            it.expected
        ),
        Verdict::Incomplete { line, why } => format!("incomplete at line {line}: {why}"),
        Verdict::Broken { line, why } => format!("broken at line {line}: {why}"),
    }
}

/// The run with its line `at`, from 1, as `line`.
fn with(at: usize, line: Value) -> String {
    let mut lines = run();
    lines[at - 1] = line;
    text(&lines)
}

/// The run up to line `at`, then `line`.
fn then(at: usize, line: Value) -> String {
    let mut lines = run();
    lines.truncate(at);
    lines.push(line);
    text(&lines)
}

#[test]
fn a_run_that_follows_the_machine_conforms_and_any_other_differs_where_it_first_does() {
    let publishing = took("Publishing", 2, &["Audit", "Commit 2"]);
    let found = verdicts(&[
        ("the run", text(&run())),
        (
            "takes what is too much",
            with(
                3,
                turn(2, &event("Append { count = 9 }"), &took("Writing", 11, &[])),
            ),
        ),
        (
            "refuses what it may take",
            with(4, turn(3, &event("Seal"), &refused("GuardFailed"))),
        ),
        (
            "another reason",
            with(
                3,
                turn(2, &event("Append { count = 9 }"), &refused("Unhandled")),
            ),
        ),
        (
            "another reason of the machine's own",
            with(13, turn(8, &event("Cancel"), &refused("Denied Other"))),
        ),
        (
            "another state",
            with(
                2,
                turn(1, &event("Append { count = 2 }"), &took("Writing", 3, &[])),
            ),
        ),
        (
            "another command",
            with(
                5,
                turn(
                    4,
                    &event("Publish"),
                    &took("Publishing", 2, &["Audit", "Commit 1"]),
                ),
            ),
        ),
        (
            "the commands the other way round",
            with(
                5,
                turn(
                    4,
                    &event("Publish"),
                    &took("Publishing", 2, &["Commit 2", "Audit"]),
                ),
            ),
        ),
        (
            "a command that is not recorded",
            with(
                5,
                turn(4, &event("Publish"), &took("Publishing", 2, &["Commit 2"])),
            ),
        ),
        ("runs what nobody asked for", with(6, sent(3, 1, "a1"))),
        ("runs a command twice", with(7, sent(4, 2, "again"))),
        (
            "an outcome of nothing",
            then(
                6,
                turn(5, &outcome("a9", "CommitRejected"), &took("Sealed", 2, &[])),
            ),
        ),
        (
            "takes the outcome of an earlier attempt",
            then(
                10,
                turn(7, &outcome("a1", "CommitRejected"), &took("Sealed", 2, &[])),
            ),
        ),
        (
            "calls the outcome it waits for late",
            with(11, late("a2", "CommitRejected")),
        ),
        (
            "tries again while it does not know",
            with(13, turn(8, &event("Publish"), &publishing)),
        ),
    ]);
    insta::assert_snapshot!(found);
}

#[test]
fn a_file_that_does_not_say_all_is_no_run_that_conforms() {
    let mut cut = text(&run());
    cut.truncate(cut.len() - 5);
    let unread = json!({ "_tag": "Turn", "_0": { "turn": 1, "input": event("Seal") } });
    let without = |at: usize| {
        let mut lines = run();
        lines.remove(at - 1);
        text(&lines)
    };
    let mut private = run();
    private[4]["_0"]["decided"]["_0"]["commands"][1] = hidden();
    private[1]["_0"]["decided"]["_0"]["view"] = hidden();
    let mut unknown = run();
    unknown[2]["_0"]["input"]["_0"] = hidden();
    let mut crossed = run();
    crossed.swap(2, 3);
    let found = verdicts(&[
        ("no end", without(16)),
        ("a last line cut off", cut),
        ("a turn that is missing", without(3)),
        ("a command that was not seen to run", without(6)),
        (
            "a reason to stop",
            then(5, json!({ "_tag": "Gap", "_0": "the disk was full" })),
        ),
        ("values left out", text(&private)),
        ("an input left out", text(&unknown)),
        ("two turns changed over", text(&crossed)),
        ("another count at the end", with(16, end(9, 14))),
        ("fewer lines at the end", with(16, end(10, 13))),
        ("a try that is missing", without(9)),
        ("a late outcome that is missing", without(11)),
        ("a gap that is missing", with(16, end(10, 15))),
        (
            "more after the end",
            text(&[run(), vec![sent(6, 1, "more")]].concat()),
        ),
        ("one name for two attempts", with(9, sent(6, 1, "a1"))),
        (
            "an outcome of another command",
            with(
                12,
                turn(
                    7,
                    &outcome("log", "CommitRejected"),
                    &took("Sealed", 2, &[]),
                ),
            ),
        ),
        (
            "an event of another machine",
            with(4, turn(3, &event("Close"), &took("Sealed", 2, &[]))),
        ),
        (
            "a number that is no Int",
            with(
                2,
                turn(
                    1,
                    &event("Append { count = 2147483648 }"),
                    &refused("GuardFailed"),
                ),
            ),
        ),
        ("a line without its decision", with(2, unread)),
        (
            "a claim that it conforms",
            with(
                16,
                json!({ "_tag": "End", "_0": { "turns": 10, "lines": 14, "conforms": true } }),
            ),
        ),
        (
            "another version",
            with(1, json!({ "format": "flick-machine-trace", "version": 2 })),
        ),
        (
            "another format",
            with(1, json!({ "format": "flick-evidence", "version": 1 })),
        ),
        ("nothing", String::new()),
    ]);
    insta::assert_snapshot!(found);
}

const SHAPES: &str = "module App.Upload exposing (..)

import Machine exposing (plugin machine)

type Part = Whole | Piece Int

machine Upload {
  initial On
  state On
  event Plain | Odd Float (List String) | Number Int | Named { count : Int; name : String }
    | Nested Part (Option Int) | Mixed Float (Int, String) | Many (List Part) | Big Unit BigInt
  on On + Plain -> stay
  on On + Odd _ _ -> stay
  on On + Number _ -> stay
  on On + Named _ -> stay
  on On + Nested _ _ -> stay
  on On + Mixed _ _ -> stay
  on On + Many _ -> stay
  on On + Big _ _ -> stay
  otherwise reject
}
";

/// The texts are what `show` printed of these values.
#[test]
fn every_form_that_show_gives_is_read_as_the_value() {
    let texts = [
        "Plain",
        "Number -3",
        r#"Named { count = 2, name = "a\"b, {\n😀" }"#,
        "Nested (Piece 1) (Some 2)",
        "Nested Whole None",
        r#"Mixed 1 (-2, "x")"#,
        r#"Mixed -0.5 (3, "\\")"#,
        r#"Mixed -1e-7 (-2, "-3, {")"#,
        "Many [Whole, Piece 2]",
        "Many []",
        "Big () 12345678901234567890n",
        r#"Odd NaN ["a\u001bb\bc\fd\t", "\\u001b", "-0"]"#,
        "Odd Infinity []",
        "Odd -Infinity []",
        "Odd -0 []",
        "Odd 1e+21 []",
    ];
    let took = json!({ "_tag": "Took", "_0": { "view": shown("{ phase = On }"), "commands": [] } });
    let turns = (texts.iter().zip(1..)).map(|(text, n)| turn(n, &event(text), &took));
    let end = vec![end(texts.len(), texts.len())];
    let file = [run()[..1].to_vec(), turns.collect(), end].concat();
    let read = read(SHAPES, NONE, |machine, _, _, _| {
        let trace = Trace::read(&text(&file)).expect("a trace");
        let checked = check(machine, &trace);
        assert_eq!(checked.verdict, Verdict::Conforms);
        checked.occurrences
    });
    let read: Vec<_> = read.iter().map(|one| one.input.to_string()).collect();
    let read = read.join("\n");
    insta::assert_snapshot!(read);
}

const WORKER: &str = "module App.Upload exposing (..)

import Machine exposing (plugin machine)

machine Worker {
  data { tries : Int; level : Float }
  initial Idle { tries = 0; level = -0.0 }
  state Idle | Busy | Loading
  terminal Done
  event Go | Load | Skip
  command Work | Fetch Int
  completion Work = Worked | Failed
  completion Fetch = Part | Whole
  on Idle + Go -> Busy emit Work
  on Busy + Worked -> Done
  on Busy + Failed -> stay { tries = data.tries + 1 } emit Work
  on Idle + Load -> Loading emit Fetch 1 emit Fetch 2
  on Loading + Part -> stay
  on Loading + Whole -> stay { tries = data.tries + 1 }
  on Loading + Skip -> Idle
  otherwise reject
}
";

#[test]
fn an_attempt_is_told_from_the_next_one_of_its_command() {
    let view = |phase: &str, tries: i32| {
        let view = shown(&format!(
            "{{ level = -0, phase = {phase}, tries = {tries} }}"
        ));
        move |commands: &[&str]| {
            let commands: Vec<_> = commands.iter().copied().map(shown).collect();
            json!({ "_tag": "Took", "_0": { "view": view, "commands": commands } })
        }
    };
    let file = |lines: &[Value]| {
        let turns = lines.iter().filter(|line| line["_tag"] == "Turn").count();
        text(&[&run()[..1], lines, &[end(turns, lines.len())]].concat())
    };
    // the machine asks again without leaving the state
    let failed = turn(2, &outcome("a", "Failed"), &view("Busy", 1)(&["Work"]));
    let again = [
        turn(1, &event("Go"), &view("Busy", 0)(&["Work"])),
        sent(1, 1, "a"),
        failed,
        sent(2, 1, "b"),
    ];
    let twice = turn(3, &outcome("a", "Failed"), &view("Busy", 2)(&["Work"]));
    let done = turn(3, &outcome("b", "Worked"), &view("Done", 1)(&[]));
    // two of one command at a time
    let loading = [
        turn(
            1,
            &event("Load"),
            &view("Loading", 0)(&["Fetch 1", "Fetch 2"]),
        ),
        sent(1, 1, "a"),
        sent(1, 2, "b"),
        turn(2, &outcome("a", "Part"), &view("Loading", 0)(&[])),
    ];
    let part = turn(3, &outcome("a", "Part"), &view("Loading", 0)(&[]));
    let whole = turn(3, &outcome("b", "Whole"), &view("Loading", 1)(&[]));
    let skip = turn(3, &event("Skip"), &view("Idle", 0)(&[]));
    let more = |lines: &[Value], more: &[&Value]| {
        let more: Vec<_> = more.iter().copied().cloned().collect();
        file(&[lines, &more].concat())
    };
    let found = verdicts_of(
        WORKER,
        &[
            (
                "a late one is kept away",
                more(&again, &[&late("a", "Failed"), &done]),
            ),
            ("a late one is taken", more(&again, &[&twice])),
            ("a second one while another waits", more(&loading, &[&part])),
            (
                "a late one while another waits",
                more(&loading, &[&late("a", "Part")]),
            ),
            (
                "a second one when each has one",
                more(
                    &loading,
                    &[
                        &whole,
                        &turn(4, &outcome("a", "Part"), &view("Loading", 1)(&[])),
                    ],
                ),
            ),
            (
                "a late one when nobody waits",
                more(&loading, &[&skip, &late("a", "Whole")]),
            ),
        ],
    );
    insta::assert_snapshot!(found);
}
