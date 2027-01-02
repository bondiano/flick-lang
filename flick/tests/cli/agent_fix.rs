//! `flick agent fix`: the safe fixes of one file, all of them or none, and
//! what is left for its author.

use std::fs;
#[cfg(unix)]
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};

use serde_json::{Value, json};

use super::agent_json::{ask, mismatch, schema};
use crate::common::{self, flick_in, flick_stdin};

/// What a model writes that knows the language and not its short forms.
pub const WRITTEN: &str = "module Users exposing (emails, owned)

import List

type alias User = { id : Int; email : String }
type alias Row = { doc : { key : String } }

emails : List User -> List String
let emails allowed = List.map (\\user -> user.email) allowed

owned : String -> List Row -> Option Row
let owned key rows = List.find (\\row -> row.doc.key == key) rows
";

/// A function that may only read users, and also sends mail.
pub const MIXED: &str = "module Mixed exposing (Users, Mail, dispatch)

import List

type alias User = { id : Int; email : String }

service Users =
  all : Unit ->{} List User

service Mail =
  send : String ->{} Unit

dispatch : Unit ->{Users} (List String)
let dispatch () =
  let found = List.map (\\user -> user.email) (Users.all ())
  Mail.send \"sent\"
  found
";

/// Each pass shortens one of the functions, and there are more than passes.
pub const DEEP: &str = "module Deep exposing (f)

g : Int -> Int
let g x = x + 1

f : Int -> Int
let f = \\a -> (\\b -> (\\c -> (\\d -> (\\e -> (\\h -> (\\i -> (\\j -> (\\k -> (\\l -> (\\m -> (\\n -> g n) m) l) k) j) i) h) e) d) c) b) a
";

/// Once `y` can change, the function may not use it.
pub const HIDDEN: &str = "module Hidden exposing (adder)

adder : Int -> (Int -> Int)
let adder x =
  let y = x
  y = 3
  \\z -> z + y
";

/// The signature does not allow the service of the call.
const SILENT: &str = "module Silent exposing (shout)

import Console

shout : String -> Unit
let shout text = Console.log text
";

pub fn project(name: &str, files: &[(&str, &str)]) -> PathBuf {
    let manifest = format!(
        "schema-version = 1\n\n[project]\nkind = \"lib\"\n\n[dependencies]\nstd = \"{}\"\n\n[lint]\nshort-functions = \"require\"\n",
        flick_core::DEFAULT_STD_VERSION
    );
    let files = [&[("flick.toml", manifest.as_str())], files].concat();
    common::project(&format!("agent_fix/{name}"), &files)
}

pub fn text(dir: &Path, path: &str) -> String {
    fs::read_to_string(dir.join(path)).expect("a source")
}

/// The exit code and stdout of `flick agent fix`.
fn fix(dir: &Path, args: &[&str]) -> (Option<i32>, String) {
    let out = flick_in(dir, &[&["agent", "fix"], args].concat());
    let stdout = String::from_utf8(out.stdout).expect("utf-8");
    (out.status.code(), stdout)
}

fn answer(dir: &Path, args: &[&str]) -> (Option<i32>, Value) {
    let (code, value) = ask(dir, &[&["agent", "--json", "fix"], args].concat());
    let schema = schema();
    assert_eq!(mismatch(&schema, &schema, &value, "$"), None, "{args:?}");
    (code, value)
}

fn offset(value: &Value) -> usize {
    usize::try_from(value.as_u64().expect("an offset")).expect("small")
}

/// `new` with the diff taken back, the way `patch -R` does it.
fn undone(new: &str, diff: &str) -> String {
    let mut lines: Vec<&str> = new.split_inclusive('\n').collect();
    let mut hunks: Vec<(usize, Vec<&str>)> = Vec::new();
    for line in diff.split_inclusive('\n').skip(2) {
        if let Some(rest) = line.strip_prefix("@@ ") {
            let start = rest.split(['+', ',', ' ']).nth(3).expect("a start");
            hunks.push((start.parse().expect("a line"), Vec::new()));
        } else {
            hunks.last_mut().expect("a hunk").1.push(line);
        }
    }
    for (start, hunk) in hunks.into_iter().rev() {
        let side = |sign: char| -> Vec<&str> {
            let on = |line: &&&str| line.starts_with(sign) || line.starts_with(' ');
            hunk.iter().filter(on).map(|line| &line[1..]).collect()
        };
        let (old, new) = (side('-'), side('+'));
        let from = start - 1;
        assert_eq!(lines[from..from + new.len()], new);
        lines.splice(from..from + new.len(), old);
    }
    lines.concat()
}

#[test]
fn a_file_gets_the_fixes_of_check_and_a_second_run_does_nothing() {
    let files = [("src/Users.fl", WRITTEN)];
    let (dir, by_check) = (project("fix", &files), project("fix_check", &files));
    let checked = flick_in(&by_check, &["check", "--fix"]);
    assert!(checked.status.success(), "{checked:?}");
    let wanted = text(&by_check, "src/Users.fl");
    assert!(wanted.contains("List.map .email allowed"), "{wanted}");
    assert!(wanted.contains("List.find (_.doc.key == key) rows"));

    let (code, planned) = answer(&dir, &["src/Users.fl", "--preview"]);
    assert_eq!(code, Some(0));
    assert_eq!(text(&dir, "src/Users.fl"), WRITTEN);
    let (code, shown) = fix(&dir, &["src/Users.fl", "--preview"]);
    let diff = planned["payload"]["diff"].as_str().expect("a diff");
    assert_eq!(
        (code, shown),
        (Some(0), format!("Would fix src/Users.fl\n{diff}"))
    );
    assert_eq!(text(&dir, "src/Users.fl"), WRITTEN);

    let (code, mut done) = answer(&dir, &["src/Users.fl"]);
    assert_eq!((code, &done["outcome"]), (Some(0), &"success".into()));
    assert_eq!(text(&dir, "src/Users.fl"), wanted);
    assert_eq!(done["payload"]["written"], true);
    done["payload"]["written"] = false.into();
    assert_eq!(planned["payload"], done["payload"]);
    assert_eq!(done["diagnostics"], json!([]));
    let applied = done["payload"]["fixes"].as_array().expect("fixes");
    let repairs: Vec<_> = applied.iter().map(|fix| &fix["code"]).collect();
    assert_eq!(repairs, ["FLICK-T097", "FLICK-T097"]);
    let changes = done["payload"]["changes"].as_array().expect("changes");
    let lines: Vec<_> = changes.iter().map(|place| &place["line"]).collect();
    assert_eq!(lines, [9, 12]);
    for place in changes {
        let (start, end) = (&place["range"]["start"], &place["range"]["end"]);
        assert!(wanted[offset(start)..offset(end)].starts_with("let "));
    }
    assert_eq!(undone(&wanted, diff), WRITTEN);

    let (code, again) = answer(&dir, &["src/Users.fl"]);
    assert_eq!((code, &again["outcome"]), (Some(0), &"success".into()));
    let payload = &again["payload"];
    assert_eq!(payload["result"], "unchanged");
    assert_eq!(
        (&payload["written"], &payload["diff"]),
        (&json!(false), &json!(""))
    );
    assert_eq!(
        payload["revision-before"],
        done["payload"]["revision-after"]
    );
    assert_eq!(
        fix(&dir, &["src/Users.fl"]),
        (Some(0), "src/Users.fl has no safe fix to make\n".to_owned())
    );
}

#[test]
fn an_error_that_was_there_is_reported_and_no_signature_changes() {
    let dir = project(
        "mixed",
        &[("src/Mixed.fl", MIXED), ("src/Silent.fl", SILENT)],
    );
    let (code, done) = answer(&dir, &["src/Mixed.fl"]);
    assert_eq!((code, &done["outcome"]), (Some(0), &"partial".into()));
    assert_eq!(done["payload"]["result"], "fixed");
    let after = MIXED.replace("(\\user -> user.email)", ".email");
    assert_eq!(text(&dir, "src/Mixed.fl"), after);
    let left = done["diagnostics"].as_array().expect("diagnostics");
    assert_eq!(left.len(), 1, "{left:#?}");
    assert_eq!(left[0]["path"], "src/Mixed.fl");
    let start = offset(&left[0]["range"]["start"]);
    assert!(after[start..].starts_with("Mail.send"), "{left:#?}");
    let (code, shown) = fix(&dir, &["src/Mixed.fl"]);
    assert_eq!(
        (code, shown.as_str()),
        (Some(0), "src/Mixed.fl has no safe fix to make\n")
    );

    // the safe fix of `flick check --fix` adds the service to the signature
    let (_, done) = answer(&dir, &["src/Silent.fl"]);
    assert_eq!(done["payload"]["result"], "unchanged", "{done:#}");
    assert_eq!(done["outcome"], "partial");
    assert_eq!(text(&dir, "src/Silent.fl"), SILENT);
    let left = done["diagnostics"].as_array().expect("diagnostics");
    assert!(
        left[0]["fixes"][0]["safe"]
            .as_bool()
            .is_some_and(|safe| safe),
        "{left:#?}"
    );
    flick_in(&dir, &["check", "--fix"]);
    assert_ne!(text(&dir, "src/Silent.fl"), SILENT, "no such fix any more");
}

#[test]
fn fixes_that_do_not_settle_or_bring_an_error_are_not_made() {
    let dir = project(
        "refused",
        &[("src/Deep.fl", DEEP), ("src/Hidden.fl", HIDDEN)],
    );
    for (path, before, reason, said) in [
        (
            "src/Deep.fl",
            DEEP,
            "not-settled",
            "do not settle in 10 passes",
        ),
        (
            "src/Hidden.fl",
            HIDDEN,
            "new-error",
            "src/Hidden.fl:7:13: FLICK-G005",
        ),
    ] {
        for args in [&[path][..], &[path, "--preview"]] {
            let (code, value) = answer(&dir, args);
            assert_eq!((code, &value["outcome"]), (Some(0), &"partial".into()));
            let payload = &value["payload"];
            assert_eq!(payload["result"], "refused");
            assert_eq!(payload["refusal"]["reason"], reason);
            let message = payload["refusal"]["message"].as_str().expect("why");
            assert!(message.contains(said), "{message}");
            assert_eq!(payload["written"], false);
            assert_eq!(payload["revision-before"], payload["revision-after"]);
            assert_eq!(
                (&payload["fixes"], &payload["changes"]),
                (&json!([]), &json!([]))
            );
            let diff = payload["diff"].as_str().expect("a diff");
            assert!(diff.contains("\n-"), "the fixes that were not made: {diff}");
            assert_eq!(text(&dir, path), before);
        }
        let (code, shown) = fix(&dir, &[path]);
        assert_eq!(code, Some(0));
        assert!(
            shown.starts_with(&format!("Left {path} as it is: ")),
            "{shown}"
        );
        assert!(shown.contains(said), "{shown}");
    }
}

#[test]
fn only_a_module_of_the_project_is_fixed() {
    let dir = project("bounds", &[("src/Users.fl", WRITTEN), ("notes.txt", "")]);
    let outside = dir.with_file_name("bounds_outside.fl");
    fs::write(&outside, WRITTEN).expect("write");
    let outside = outside.to_str().expect("utf-8");
    #[cfg(unix)]
    symlink(outside, dir.join("src/Linked.fl")).expect("a link");
    for (args, code, outcome) in [
        (&["../bounds_outside.fl"][..], 2, "invalid"),
        (&[outside], 2, "invalid"),
        #[cfg(unix)]
        (&["src/Linked.fl"], 2, "invalid"),
        (&["src/Gone.fl"], 1, "missing"),
        (&[], 2, "invalid"),
        (&["--hook", "--preview"], 2, "invalid"),
        (&["src/Users.fl", "--package", "x"], 2, "invalid"),
    ] {
        let (exit, value) = answer(&dir, args);
        assert_eq!(
            (exit, &value["outcome"]),
            (Some(code), &outcome.into()),
            "{args:?}"
        );
    }
    let manifest = text(&dir, "flick.toml");
    fs::write(dir.join("flick.toml"), format!("{manifest}nonsense")).expect("write");
    let (exit, value) = answer(&dir, &["src/Users.fl"]);
    assert_eq!(
        (exit, &value["outcome"]),
        (Some(2), &"invalid".into()),
        "{value:#}"
    );
    assert_eq!(value["diagnostics"][0]["path"], "flick.toml");
    assert_eq!(text(&dir, "src/Users.fl"), WRITTEN);
    assert_eq!(fs::read_to_string(outside).expect("kept"), WRITTEN);
}

/// What a hook of Claude Code gets after `Write` wrote `path`.
pub fn hook_input(dir: &Path, path: &str) -> Value {
    json!({
        "session_id": "s", "transcript_path": "/dev/null", "cwd": dir,
        "permission_mode": "default", "hook_event_name": "PostToolUse",
        "tool_name": "Write", "tool_use_id": "t",
        "tool_input": { "file_path": dir.join(path), "content": "" },
        "tool_response": { "success": true },
    })
}

#[test]
fn a_command_hook_speaks_only_of_what_the_model_must_know() {
    let files = [
        ("src/Users.fl", WRITTEN),
        ("src/Mixed.fl", MIXED),
        ("README.md", "# Users\n"),
        ("loose/One.fl", "module One exposing ()\n"),
    ];
    let dir = project("hook", &files);
    let hook = |input: &str| {
        let out = flick_stdin(&["agent", "fix", "--hook"], input);
        let stdout = String::from_utf8(out.stdout).expect("utf-8");
        (out.status.code(), stdout)
    };
    let quiet = (Some(0), String::new());
    let (code, said) = hook(&hook_input(&dir, "src/Users.fl").to_string());
    assert_eq!(code, Some(0));
    let said: Value = serde_json::from_str(&said).expect("JSON");
    let output = &said["hookSpecificOutput"];
    assert_eq!(output["hookEventName"], "PostToolUse");
    let context = output["additionalContext"].as_str().expect("context");
    assert_eq!(
        context,
        "Flick applied its safe fixes (FLICK-T097) to `src/Users.fl` after this edit, so the file differs from the edit at lines 9, 12."
    );
    assert!(text(&dir, "src/Users.fl").contains(".email allowed"));
    assert_eq!(hook(&hook_input(&dir, "src/Users.fl").to_string()), quiet);

    let (code, said) = hook(&hook_input(&dir, "src/Mixed.fl").to_string());
    assert_eq!(code, Some(0));
    let said: Value = serde_json::from_str(&said).expect("JSON");
    assert_eq!(said["decision"], "block");
    let reason = said["reason"].as_str().expect("a reason");
    assert!(reason.contains("src/Mixed.fl:16:3: FLICK-"), "{reason}");

    for path in [
        "README.md",
        "src/Gone.fl",
        "../elsewhere/One.fl",
        "loose/One.fl",
    ] {
        assert_eq!(hook(&hook_input(&dir, path).to_string()), quiet, "{path}");
    }
    let loose = project("hook_loose", &[]);
    fs::remove_file(loose.join("flick.toml")).expect("no project");
    fs::write(loose.join("One.fl"), WRITTEN).expect("write");
    assert_eq!(hook(&hook_input(&loose, "One.fl").to_string()), quiet);
    assert_eq!(text(&loose, "One.fl"), WRITTEN);
    // a tool that names no file
    assert_eq!(hook("{}"), quiet);
    assert_eq!(hook("not json").0, Some(2));
}
