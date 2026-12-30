//! `flick prove --against`: which functions it compares, and that the text,
//! the event and the exit code say the same of them.

use std::process::{Output, Stdio};
use std::time::{Duration, Instant};
use std::{fs, thread};

use serde_json::{Value, json};

use crate::repository::{Repository, git};

const CONFIG: &str = "schema-version = 1\n\n[project]\nkind = \"lib\"\n";

const OLD: &str = "\
module App.Inventory exposing (consume, reserve, label, refund, name, free, spare)

import App.Units as Units

consume : Int -> Int -> Int
let consume available used = if used == available then available else used

reserve : Int -> Int -> Int
let reserve _ _ = 0

label : Int -> String
let label _ = \"some\"

refund : Int -> Int
let refund paid = paid

name : Int -> String
let name _ = \"a\" ++ \"b\"

free : Int -> Int
let free n = Units.none n

spare : Int -> Int
let spare n = n
";

const NEW: &str = "\
module App.Inventory exposing (consume, reserve, label, restock, name, free, spare)

import App.Units as Units

consume : Int -> Int -> Int
let consume _ used = used

reserve : Int -> Int -> Int
let reserve available used = if available == 0 && used == 0 then 1 else 0

label : Int -> String
let label _ =
  \"some\" ++ \"one\"

restock : Int -> Int
let restock n = n

name : Int -> String
let name _ = \"a\" ++ \"b\"

free : Int -> Int
let free n = Units.none n

spare : Int -> Int
let spare other = other
";

const UNITS: &str = "module App.Units exposing (none)\n\nnone : Int -> Int\nlet none _ = 0\n";

/// A module `App.Main` that offers `f` with `body`, of `n`.
fn main_of(body: &str) -> String {
    format!("module App.Main exposing (f)\n\nf : Int -> Int\nlet f n = {body}\n")
}

/// A repository whose tag `v1` has `old` in the files of the working tree.
fn repository(name: &str, old: &[(&str, &str)]) -> Repository {
    let repository = Repository::new(name);
    repository.write("flick.toml", CONFIG);
    for (path, text) in old {
        repository.write(path, text);
    }
    repository.commit("v1");
    repository
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

/// The event of a run, which has to be the last of the stream.
fn event(out: &Output) -> Value {
    assert_eq!(text(&out.stdout), "", "{out:?}");
    let stream = text(&out.stderr);
    let last = stream.lines().last().expect("an event");
    let event: Value = serde_json::from_str(last).expect("an object");
    assert_eq!(event["type"], "comparison", "{event}");
    event
}

fn compare(repository: &Repository, args: &[&str]) -> Output {
    let all = [&["prove", "--against", "v1"], args].concat();
    repository.run("", &all)
}

fn compare_json(repository: &Repository, args: &[&str]) -> Value {
    event(&compare(
        repository,
        &[args, &["--diagnostics", "json"]].concat(),
    ))
}

#[test]
fn both_reports_say_the_same_of_every_function() {
    let old = [("src/App/Inventory.fl", OLD), ("src/App/Units.fl", UNITS)];
    let repository = repository("against_reports", &old);
    let hash = git(&repository.dir, &["rev-parse", "HEAD"]);
    let hash = hash.trim();
    repository.write("src/App/Inventory.fl", NEW);

    let out = compare(&repository, &[]);
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    assert_eq!(text(&out.stderr), "");
    let report = format!(
        "\
Comparing with {hash} (v1), the working tree has local changes

App.Inventory
  preserved   consume
  incomplete  label     body: outside the fragment: `++` on `String` is outside the domain
                          src/App/Inventory.fl:13:3
  changed     refund    removed
  changed     reserve   body: at available = 0, used = 0 it gave 0 and gives 1
  added       restock

9 functions selected: 5 affected, 4 unchanged
1 preserved, 2 changed, 1 incomplete, 1 added
Changed: `refund` is gone, `reserve` gives another result. Not a full comparison: `label` was not compared.
"
    );
    assert_eq!(text(&out.stdout), report);
    // it is what the command is asked for, no service output
    assert_eq!(text(&compare(&repository, &["--quiet"]).stdout), report);

    let out = compare(&repository, &["--diagnostics", "json"]);
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let status =
        |own, body| json!({ "own": own, "domain": "proved", "guarantee": "proved", "body": body });
    let expected = json!({
        "schema-version": 1,
        "type": "comparison",
        "domain": "PureTotalV2",
        "baseline": { "revision": "v1", "commit": hash },
        "candidate": { "dirty": true },
        "outcome": "changed",
        "selected": 9,
        "counts": { "unchanged": 4, "preserved": 1, "changed": 2, "incomplete": 1, "added": 1 },
        "functions": [
            {
                "module": "App.Inventory", "name": "consume", "outcome": "preserved",
                "obligations": status("proved", "proved"),
            },
            {
                "module": "App.Inventory", "name": "label", "outcome": "incomplete",
                "reason": "outside-fragment", "obligations": status("refused", "refused"),
                "detail": "`++` on `String` is outside the domain",
                "at": {
                    "revision": "candidate", "file": "src/App/Inventory.fl", "line": 13, "column": 3
                },
            },
            { "module": "App.Inventory", "name": "refund", "outcome": "changed", "reason": "removed" },
            {
                "module": "App.Inventory", "name": "reserve", "outcome": "changed", "reason": "body",
                "obligations": status("proved", "refuted"),
                "counterexample": {
                    "kind": "behavior", "arguments": { "available": "0", "used": "0" },
                    "baseline": "0", "candidate": "1",
                },
            },
            { "module": "App.Inventory", "name": "restock", "outcome": "added" },
        ],
    });
    assert_eq!(event(&out), expected);
}

#[test]
fn the_exit_code_is_that_of_the_outcome() {
    let old = main_of("if n == 7 then 7 else n");
    let repository = repository("against_codes", &[("src/App/Main.fl", &old)]);
    for (body, code, conclusion) in [
        (
            None,
            0,
            "1 function selected: 0 affected, 1 unchanged\n\
             Preserved: no function of the baseline is affected.\n",
        ),
        (
            Some("n"),
            0,
            "1 preserved\nPreserved: each pair gives the same value on every input the baseline allowed.\n",
        ),
        (
            Some("if n == 7 then 8 else n"),
            1,
            "1 changed\nChanged: `f` gives another result.\n",
        ),
        (
            Some("if n == 7 then n + 2147483647 else n"),
            1,
            "own: at n = 7 an `Int` leaves its range\n\n\
             1 function selected: 1 affected, 0 unchanged\n1 changed\n\
             Changed: `f` breaks its contract.\n",
        ),
        (
            Some("n * 1"),
            1,
            "1 incomplete\nNot a full comparison: `f` was not compared.\n",
        ),
    ] {
        repository.write("src/App/Main.fl", &body.map_or(old.clone(), main_of));
        let out = compare(&repository, &[]);
        assert_eq!(out.status.code(), Some(code), "{body:?}: {out:?}");
        let said = text(&out.stdout);
        assert!(said.ends_with(conclusion), "{body:?}: {said}");
        let dirty = !said.contains("the working tree has no local changes");
        assert_eq!(dirty, body.is_some(), "{said}");
    }
}

#[test]
fn a_clause_that_the_program_reads_otherwise_proves_no_body() {
    // at 2147483647 each helper wraps, the clause is `true` and the bodies differ
    let main = |helper: &str, clause: &str, body: &str| {
        format!(
            "module App.Main exposing (f)\n\n{helper}\n\n\
             f : Int -> Int\nlet f n\nwhere\n  require ({clause} <= 10)\n=\n  {body}\n"
        )
    };
    let status = |of_clause| {
        json!({
            "own": of_clause, "domain": "not-checked", "guarantee": "not-checked",
            "body": of_clause,
        })
    };
    let total = "total : Int -> Int -> Int\nlet total a b = a + b + b";
    let why = "arithmetic inside an uncontracted helper used in a contract specification \
               is outside the domain";
    let part = "part : Int -> Int\nlet part n\nwhere\n  require (n < 100)\n  \
                ensure (fun r -> n < r)\n=\n  1 + n";
    for (name, helper, clause, expected, said) in [
        (
            "against_wrapping_helper",
            total,
            "total n 1",
            json!([{
                "module": "App.Main", "name": "f", "outcome": "incomplete",
                "reason": "outside-fragment", "obligations": status("refused"), "detail": why,
                "at": {
                    "revision": "baseline", "file": "src/App/Main.fl", "line": 4, "column": 17
                },
            }]),
            &*format!("{why}\n{:20}v1:src/App/Main.fl:4:17\n", ""),
        ),
        (
            "against_call_outside",
            part,
            "part n",
            json!([{
                "module": "App.Main", "name": "f", "outcome": "incomplete",
                "reason": "unproved", "obligations": status("unproved"),
            }]),
            "own: neither a proof nor an input that refutes it was found\n",
        ),
    ] {
        let old = main(helper, clause, "n");
        let repository = repository(name, &[("src/App/Main.fl", &old)]);
        let new = main(helper, clause, "if 10 <= n then 0 else n");
        repository.write("src/App/Main.fl", &new);
        assert_eq!(compare_json(&repository, &[])["functions"], expected);
        let report = text(&compare(&repository, &[]).stdout);
        assert!(report.contains(said), "{report}");
    }
}

#[test]
fn a_wrong_invocation_is_no_comparison() {
    let old = main_of("n");
    let repository = repository("against_refused", &[("src/App/Main.fl", &old)]);
    let fails = |args: &[&str], code: i32, said: &str| {
        let out = repository.run("", &[&["prove"], args].concat());
        assert_eq!(out.status.code(), Some(code), "{args:?}: {out:?}");
        assert_eq!(text(&out.stdout), "", "{args:?}");
        assert!(text(&out.stderr).contains(said), "{args:?}: {out:?}");
    };
    fails(&["--against", "none"], 1, "FLICK-P025");
    fails(&["--against"], 2, "a value is required");
    for path in ["src/App/Mian.fl", ".."] {
        fails(&["--against", "v1", "src", path], 1, "FLICK-P001");
    }
    repository.write("flick.toml", "schema-version = 1\n\n[projekt]\n");
    fails(&["--against", "v1"], 2, "projekt");
}

#[test]
fn a_path_selects_in_either_revision() {
    let units = ("src/App/Units.fl", UNITS);
    let main = main_of("n");
    let gone = "module App.Gone.Deep exposing (g)\n\ng : Int\nlet g = 1\n";
    let old = [
        ("src/App/Main.fl", &*main),
        units,
        ("src/App/Gone/Deep.fl", gone),
    ];
    let repository = repository("against_paths", &old);
    repository.write("src/App/Main.fl", &main_of("if n == 1 then 0 else n"));
    repository.write("src/App/Units.fl", &UNITS.replace("= 0", "= 1"));
    repository.write("notes.md", "no module\n");
    fs::remove_dir_all(repository.dir.join("src/App/Gone")).expect("a directory");

    let found = |paths: &[&str]| {
        let event = compare_json(&repository, paths);
        let functions = event["functions"].as_array().expect("a list").clone();
        let named = |f: &Value| format!("{} {}", f["name"], f["outcome"]).replace('"', "");
        let mut found: Vec<String> = functions.iter().map(named).collect();
        found.extend(event["reason"].as_str().map(str::to_owned));
        found
    };
    let all = ["g changed", "f changed", "none changed"];
    assert_eq!(found(&[]), all);
    assert_eq!(found(&["src"]), all);
    assert_eq!(found(&["src/App/Main.fl"]), ["f changed"]);
    assert_eq!(found(&["src/App/Gone"]), ["g changed"]);
    assert_eq!(
        found(&["src/App/Gone/Deep.fl", "./src/App/Units.fl"]),
        ["g changed", "none changed"]
    );
    assert_eq!(found(&["notes.md"]), ["empty-selection"]);
    let said = text(&compare(&repository, &[]).stdout);
    let changed = "Changed: `App.Gone.Deep.g` is gone, `App.Main.f` gives another result, \
        `App.Units.none` gives another result.\n";
    assert!(said.ends_with(changed), "{said}");

    let out = compare(&repository, &["notes.md"]);
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let said = text(&out.stdout);
    let nothing = "\n0 functions selected: 0 affected, 0 unchanged\n\
        Not a full comparison: no function is selected.\n";
    assert!(said.ends_with(nothing), "{said}");
}

#[test]
fn a_sentence_names_the_first_of_many_functions() {
    let names = ["a", "b", "c", "d", "e", "f", "g"];
    let constants = names.map(|name| format!("\n{name} : Int\nlet {name} = 1\n"));
    let old = format!(
        "module App.Main exposing ({})\n{}",
        names.join(", "),
        constants.concat()
    );
    let repository = repository("against_many", &[("src/App/Main.fl", &old)]);
    fs::remove_file(repository.dir.join("src/App/Main.fl")).expect("a file");
    repository.write("src/App/Other.fl", UNITS.replace("Units", "Other").as_str());
    let said = text(&compare(&repository, &[]).stdout);
    let gone = "Changed: `App.Main.a` is gone, `App.Main.b` is gone, `App.Main.c` is gone, \
        `App.Main.d` is gone, `App.Main.e` is gone and 2 more.\n";
    assert!(said.ends_with(gone), "{said}");
}

#[test]
fn a_test_is_no_function_of_the_comparison() {
    let main = main_of("n");
    let test = "module App.MainTest exposing (tests)\n\nimport App.Main\nimport Test\n\n\
        tests : List Test.Test\nlet tests = [Test.test \"f\" (fun () -> Test.equal 1 (App.Main.f 1))]\n";
    for (name, config, path) in [
        ("against_tests", CONFIG.to_owned(), "tests/App/MainTest.fl"),
        (
            "against_nested_tests",
            format!("{CONFIG}test-dir = \"src/checks\"\n"),
            "src/checks/App/MainTest.fl",
        ),
    ] {
        let repository = Repository::new(name);
        repository.write("flick.toml", &config);
        repository.write("src/App/Main.fl", &main);
        repository.write(path, test);
        repository.commit("v1");
        repository.write(path, &test.replace("equal 1", "equal 2"));
        let event = compare_json(&repository, &[]);
        assert_eq!(
            (&event["selected"], &event["outcome"]),
            (&json!(1), &json!("preserved"))
        );
    }
}

#[test]
fn a_revision_with_an_error_leaves_every_function_open() {
    let (good, wrong) = (main_of("n"), main_of("\"text\""));
    for (name, config, old, new, said, place) in [
        (
            "against_broken_old",
            CONFIG,
            &wrong,
            &good,
            "baseline-broken",
            "v1:src/App/Main.fl",
        ),
        (
            "against_broken_new",
            CONFIG,
            &good,
            &wrong,
            "candidate-broken",
            "src/App/Main.fl",
        ),
        // no wrong invocation: the user cannot change the commit
        (
            "against_broken_manifest",
            "[projekt]\n",
            &good,
            &good,
            "baseline-broken",
            "v1:flick.toml",
        ),
    ] {
        let repository = Repository::new(name);
        repository.write("flick.toml", config);
        repository.write("src/App/Main.fl", old);
        repository.commit("v1");
        repository.write("flick.toml", CONFIG);
        repository.write("src/App/Main.fl", new);
        let out = compare(&repository, &["--diagnostics", "json"]);
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let first: Value = serde_json::from_str(text(&out.stderr).lines().next().expect("a line"))
            .expect("an object");
        assert_eq!(first["path"], place, "{name}: {first}");
        let event = event(&out);
        assert_eq!(event["outcome"], "incomplete", "{name}");
        let open =
            json!([{ "module": "App.Main", "name": "f", "outcome": "incomplete", "reason": said }]);
        assert_eq!(event["functions"], open, "{name}");
    }
}

#[test]
fn a_project_in_a_directory_is_named_from_there() {
    let repository = Repository::new("against_nested");
    let project = "apps/мой lib";
    repository.write("apps/мой lib/flick.toml", CONFIG);
    repository.write("apps/мой lib/src/App/Main.fl", &main_of("n * 2"));
    repository.commit("v1");
    repository.write("apps/мой lib/src/App/Main.fl", &main_of("n"));
    let args = ["prove", "--against", "HEAD", "src/App/Main.fl"];
    let said = text(&repository.run(project, &args).stdout);
    assert!(
        said.contains("HEAD:apps/мой lib/src/App/Main.fl:4:"),
        "{said}"
    );
    let hash = git(&repository.dir, &["rev-parse", "HEAD"]);
    let path = "apps/мой lib/src/App/Main.fl";
    let args = [
        "prove",
        "--against",
        hash.trim(),
        path,
        "--project",
        project,
    ];
    let said = text(&repository.run("", &args).stdout);
    let first = format!(
        "Comparing with {}, the working tree has local changes\n",
        hash.trim()
    );
    assert!(said.starts_with(&first), "{said}");
    let out = repository.run("", &[&args[..], &["--diagnostics", "json"]].concat());
    let at = &event(&out)["functions"][0]["at"];
    assert_eq!(
        (&at["revision"], &at["file"]),
        (&json!("baseline"), &json!(path))
    );
}

#[test]
fn a_watch_keeps_the_commit_it_started_with() {
    let old = main_of("n");
    let repository = repository("against_watch", &[("src/App/Main.fl", &old)]);
    let hash = git(&repository.dir, &["rev-parse", "HEAD"]);
    let path = repository.temporary.with_file_name("report");
    let mut run = repository
        .flick("", &["prove", "--against", "v1", "--watch"])
        .stdout(fs::File::create(&path).expect("a file"))
        .stderr(Stdio::null())
        .spawn()
        .expect("flick runs");
    let reports = |count: usize| {
        let started = Instant::now();
        loop {
            let said = fs::read_to_string(&path).expect("a report");
            if said.matches("selected:").count() == count && said.ends_with(".\n") {
                return said;
            }
            assert!(
                started.elapsed() < Duration::from_secs(120),
                "{count}: {said}"
            );
            thread::sleep(Duration::from_millis(50));
        }
    };
    let first = reports(1);
    git(
        &repository.dir,
        &["commit", "--quiet", "--allow-empty", "-m", "v2"],
    );
    git(&repository.dir, &["tag", "--force", "v1"]);
    repository.write("src/App/Main.fl", &main_of("if n == 3 then 4 else n"));
    let second = reports(2);
    run.kill().expect("a run");
    run.wait().expect("a run");
    assert!(first.contains("Preserved: "), "{first}");
    assert_eq!(second.matches(hash.trim()).count(), 2, "{second}");
    assert!(
        second.contains("at n = 3 it gave 3 and gives 4"),
        "{second}"
    );
}

#[test]
fn a_pair_with_a_contract_is_open_until_all_of_it_is_checked() {
    let with = |body: &str| {
        format!(
            "module App.Main exposing (f)\n\nf : Int -> Int\nlet f n\nwhere\n  require (0 <= n)\n=\n  {body}\n"
        )
    };
    let repository = repository("against_clauses", &[("src/App/Main.fl", &with("n"))]);
    repository.write("src/App/Main.fl", &with("if n < 0 then 0 else n"));
    let function = &compare_json(&repository, &[])["functions"][0];
    let reported = (&function["outcome"], &function["reason"]);
    assert_eq!(
        reported,
        (&json!("incomplete"), &json!("clauses-not-compared"))
    );
}
