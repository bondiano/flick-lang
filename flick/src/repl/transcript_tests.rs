//! Unit tests for the v1 and v2 REPL transcript format (`#1533`).

use std::path::PathBuf;

use super::session_io::{TranscriptEntry, format_stash};
use super::transcript::{
    Expect, ExpectKind, Input, Pins, ProjectFile, Step, Transcript, parse_transcript,
};

fn parse(text: &str) -> Transcript {
    parse_transcript(text)
        .expect("a transcript header")
        .expect("a valid transcript")
}

fn parse_error(text: &str) -> (usize, String) {
    let err = parse_transcript(text)
        .expect("a transcript header")
        .expect_err("an invalid transcript");
    (err.line, err.message)
}

fn input(line: usize, text: &str, expects: Vec<Expect>) -> Step {
    Step::Input(Input {
        line,
        text: text.to_owned(),
        expects,
    })
}

#[test]
fn stash_writes_v2_and_round_trips_without_failed_entries() {
    let entry = |input: &str, succeeded, is_command| TranscriptEntry {
        input: input.to_owned(),
        succeeded,
        is_command,
    };
    let stashed = format_stash(
        &[],
        &[
            entry("let x = 10", true, false),
            entry("1 + \"bad\"", false, false),
            entry(":t x", true, true),
            entry(":bogus", false, true),
            entry("let y = x + 32", true, false),
        ],
    );
    assert!(stashed.starts_with("-- flick-repl-stash v2\n"), "{stashed}");
    assert!(stashed.contains("-- failed:\n-- 1 + \"bad\""), "{stashed}");
    assert!(stashed.contains("-- failed:\n-- :bogus"), "{stashed}");
    let parsed = parse(&stashed);
    assert!(!parsed.writes_files());
    assert_eq!(
        parsed.inputs().collect::<Vec<_>>(),
        ["let x = 10", ":t x", "let y = x + 32"]
    );
    assert!(parse_transcript("module Foo exposing (..)\nlet x = 1\n").is_none());
}

#[test]
fn stash_counts_lines_of_entries_that_read_as_sections() {
    let tricky = "let s = \"\"\"\n-- phrase 99\n-- command:\n-- failed:\n-- flick-repl-stash v2\n-- expect value: 1\n-- file: a.fl\n\"\"\"";
    let entry = |input: &str, succeeded, is_command| TranscriptEntry {
        input: input.to_owned(),
        succeeded,
        is_command,
    };
    let stashed = format_stash(
        &[],
        &[
            entry(tricky, true, false),
            entry("phrase 3", false, false),
            entry(":t s", true, true),
            entry("s", true, false),
        ],
    );
    assert!(stashed.contains("-- phrase 1 (lines: 8)\n"), "{stashed}");
    assert!(
        stashed.contains("-- failed: (lines: 1)\n-- phrase 3\n"),
        "{stashed}"
    );
    assert!(stashed.contains("-- command:\n:t s\n"), "{stashed}");
    let parsed = parse(&format!("{stashed}-- expect value: \"x\"\n"));
    assert_eq!(parsed.inputs().collect::<Vec<_>>(), [tricky, ":t s", "s"]);
    let Some(Step::Input(last)) = parsed.steps.last() else {
        panic!("{parsed:?}");
    };
    assert_eq!(last.expects.len(), 1);

    // The `(lines: N)` headers read the same in a v1 file.
    let v1 = "-- flick-repl-stash v1\n-- command: (lines: 2)\n:t\n-- phrase 1\n-- phrase 2 (lines: 1)\n2\n";
    assert_eq!(
        parse(v1).inputs().collect::<Vec<_>>(),
        [":t\n-- phrase 1", "2"]
    );
}

#[test]
fn v1_transcripts_keep_their_meaning() {
    let v1 = "\
-- flick-repl-stash v1

-- phrase 1
let x = 10
-- expect value: 10

-- file: src/A.fl
-- command:
:t x

-- command:
:save out.fl

-- failed:
-- 1 + \"bad\"
";
    let parsed = parse(v1);
    // A v1 file has no expectation or file sections: those lines are phrase text.
    assert_eq!(
        parsed.steps,
        [
            input(
                3,
                "let x = 10\n-- expect value: 10\n\n-- file: src/A.fl",
                vec![]
            ),
            input(8, ":t x", vec![]),
        ]
    );
    assert!(parsed.files.is_empty());
}

#[test]
fn v2_reads_files_edits_and_expectations() {
    let text = "\
-- flick-repl-stash v2
-- A comment line outside a section.

-- file: flick.toml
schema-version = 1

-- file: src/App/Calc.fl

module App.Calc exposing (price)
  -- an indented Flick comment stays file text
let price x = x * 2

-- phrase 1
App.Calc.price 21
-- expect value: 42
-- expect type: Int

-- edit: src/App/Calc.fl
module App.Calc exposing (price)
-- command:
:reload
-- expect value: reloaded App.Calc (rev 2, 1 definition hot-swapped)
-- phrase 2
1 + \"bad\"
-- expect diagnostic: T003
-- expect diagnostic: std/L001
-- expect failure
-- expect type: { a : Int }
";
    let parsed = parse(text);
    assert_eq!(
        parsed.files,
        [
            ProjectFile {
                line: 4,
                path: PathBuf::from("flick.toml"),
                content: "schema-version = 1\n".to_owned(),
            },
            ProjectFile {
                line: 7,
                path: PathBuf::from("src/App/Calc.fl"),
                content: "module App.Calc exposing (price)\n  -- an indented Flick comment stays file text\nlet price x = x * 2\n".to_owned(),
            },
        ]
    );
    let expect = |line, kind| Expect { line, kind };
    assert_eq!(
        parsed.steps,
        [
            input(
                13,
                "App.Calc.price 21",
                vec![
                    expect(15, ExpectKind::Value("42".to_owned())),
                    expect(16, ExpectKind::Type("Int".to_owned())),
                ]
            ),
            Step::Edit(ProjectFile {
                line: 18,
                path: PathBuf::from("src/App/Calc.fl"),
                content: "module App.Calc exposing (price)\n".to_owned(),
            }),
            input(
                20,
                ":reload",
                vec![expect(
                    22,
                    ExpectKind::Value(
                        "reloaded App.Calc (rev 2, 1 definition hot-swapped)".to_owned()
                    )
                )]
            ),
            input(
                23,
                "1 + \"bad\"",
                vec![
                    expect(25, ExpectKind::Diagnostic("FLICK-T003".to_owned())),
                    expect(26, ExpectKind::Diagnostic("std/L001".to_owned())),
                    expect(27, ExpectKind::Failure),
                    expect(28, ExpectKind::Type("{ a : Int }".to_owned())),
                ]
            ),
        ]
    );
    assert!(parsed.writes_files());
}

#[test]
fn v2_rejects_malformed_sections_with_their_line() {
    let header = "-- flick-repl-stash v2\n";
    let cases = [
        ("-- expect value: 1\n", 2, "must follow a phrase or command"),
        (
            "-- phrase 1\n1\n-- expect valeu: 1\n",
            4,
            "unknown expectation `-- expect valeu: 1`",
        ),
        ("-- phrase 1\n1\n-- expect value:\n", 4, "needs a text"),
        ("-- phrase 1\n1\n-- expect\n", 4, "unknown expectation"),
        (
            "-- phrase 1\n:save out.fl\n-- expect failure\n",
            4,
            "must follow a phrase or command",
        ),
        (
            "-- edit: a.fl\nx\n-- expect failure\n",
            4,
            "must follow a phrase or command",
        ),
        (
            "-- phrase 1\n1\n-- expect type: Int\n2\n",
            5,
            "text outside a section",
        ),
        (
            "-- phrase 1\n1\n-- file: src/A.fl\n",
            4,
            "after the first step; use `-- edit:`",
        ),
        ("-- file: a.fl\n-- file: a.fl\n", 3, "`a.fl` is given twice"),
        ("-- file: ../escape.fl\n", 2, "not a relative path inside"),
        ("-- edit: /etc/passwd\n", 2, "not a relative path inside"),
        ("-- file:\n", 2, "not a relative path inside"),
    ];
    for (body, line, message) in cases {
        let (got_line, got) = parse_error(&format!("{header}{body}"));
        assert_eq!(got_line, line, "{body:?}: {got}");
        assert!(got.contains(message), "{body:?}: {got}");
    }
}

#[test]
fn v2_pins_a_store_codes_and_capabilities_before_the_first_step() {
    let code = format!("01010501{}:0", "ab".repeat(32));
    let other = format!("01010501{}:1", "ab".repeat(32));
    let header = [
        "-- store: ../pins".to_owned(),
        format!("-- code: {code}"),
        format!("-- code: {other}"),
        "-- capabilities: pure".to_owned(),
    ];
    let entry = TranscriptEntry {
        input: "1 + 1".to_owned(),
        succeeded: true,
        is_command: false,
    };
    let parsed = parse(&format_stash(&header, &[entry]));
    let pins = Pins {
        store: Some(PathBuf::from("../pins")),
        codes: vec![(3, code.clone()), (4, other)],
        capabilities: Some("pure".to_owned()),
    };
    assert_eq!(parsed.pins, pins);
    assert_eq!(parsed.inputs().collect::<Vec<_>>(), ["1 + 1"]);
    assert_eq!(
        parse("-- flick-repl-stash v2\n-- phrase 1\n1\n").pins,
        Pins::default()
    );

    let cases = [
        (
            format!("-- phrase 1\n1\n-- code: {code}\n"),
            4,
            "after the first step",
        ),
        ("-- store:\n".to_owned(), 2, "`-- store:` needs a value"),
        (
            "-- store: a\n-- store: b\n".to_owned(),
            3,
            "`-- store:` is given twice",
        ),
        (
            format!("-- code: {code}\n-- code: {code}\n"),
            3,
            "`-- code:` is given twice",
        ),
        (
            "-- code: 0a:0\n".to_owned(),
            2,
            "`0a:0` is no code reference",
        ),
        (
            "-- capabilities: some\n".to_owned(),
            2,
            "unknown capabilities `some`",
        ),
    ];
    for (body, line, message) in cases {
        let (got_line, got) = parse_error(&format!("-- flick-repl-stash v2\n{body}"));
        assert_eq!(got_line, line, "{body:?}: {got}");
        assert!(got.contains(message), "{body:?}: {got}");
    }
}
