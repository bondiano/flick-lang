//! What a command says it did, to a program that reads its report: one that
//! knows the schema and nothing of the compiler.

use crate::common;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use common::project;
use serde_json::{Value, json};

use crate::module_store::APP;
use crate::package_cache::files;

const BASE: &str =
    "module App.Base exposing (x, z)\n\nx : Float\nlet x = 1.0\n\nz : Float\nlet z = 1.0\n";

const MAIN: &str = "module App.Main exposing (main)

import App.Base exposing (x)
import Host
import Platform

main : Unit ->{Host.Console; AppError} Unit
let main () = Platform.stdout_line (show (x + 1.0))
";

fn flick(root: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(args)
        .current_dir(root.join("app"))
        .env("XDG_CACHE_HOME", root.join("cache"))
        .env("NO_COLOR", "1")
        .output()
        .expect("flick runs")
}

fn app(name: &str) -> (PathBuf, PathBuf) {
    let root = project(
        name,
        &[
            ("app/flick.toml", APP),
            ("app/src/App/Base.fl", BASE),
            ("app/src/App/Main.fl", MAIN),
        ],
    );
    let base = root.join("app/src/App/Base.fl");
    (root, base)
}

/// The part of a report that its reader needs, or why it is not for it.
#[derive(Debug, PartialEq)]
struct Seen {
    status: String,
    /// `module: reason`.
    modules: Vec<String>,
    /// `question: gave` of each that was asked anew.
    renewed: Vec<String>,
    interfaces: Value,
}

/// Reads one event as a program would: another version is refused, a field it
/// does not know is passed over, and a list that is not there is unknown.
fn read(event: &Value) -> Result<Seen, String> {
    if event["schema-version"] != 1 {
        return Err(format!("schema {}", event["schema-version"]));
    }
    let text = |value: &Value| value.as_str().unwrap_or("?").to_owned();
    let list = |value: &Value| value.as_array().cloned();
    let check = list(&event["checks"]).and_then(|checks| checks.first().cloned());
    let check = check.ok_or("no check was counted")?;
    Ok(Seen {
        status: text(&event["status"]),
        modules: (list(&event["module-cache"]).ok_or("no modules")?.iter())
            .map(|m| format!("{}: {}", text(&m["module"]), text(&m["reason"])))
            .collect(),
        renewed: (list(&check["renewed"]).ok_or("no questions")?.iter())
            .map(|q| {
                let by = q["by"].as_str().map(|by| format!(" by {by}"));
                let by = by.unwrap_or_default();
                format!(
                    "{} {}{by}: {}",
                    text(&q["query"]),
                    text(&q["of"]),
                    text(&q["gave"])
                )
            })
            .collect(),
        interfaces: check["interfaces"].clone(),
    })
}

/// The event among the diagnostics of `out`, which are events of the same
/// stream.
fn event(out: &Output) -> Value {
    let stderr = String::from_utf8_lossy(&out.stderr);
    let mut events = (stderr.lines()).map(|line| {
        serde_json::from_str::<Value>(line).unwrap_or_else(|error| panic!("{error}: {line}"))
    });
    let found = events.find(|event| event["type"] == "timings");
    found.unwrap_or_else(|| panic!("no report: {stderr}"))
}

const BUILD: [&str; 6] = [
    "build",
    "--target",
    "js",
    "--timings",
    "--diagnostics",
    "json",
];

#[test]
fn a_program_reads_what_each_edit_reached() {
    let (root, base) = app("incremental-report");
    let build = || {
        let out = flick(&root, &BUILD);
        (out.status.code(), event(&out))
    };
    assert_eq!(build().0, Some(0));
    // a build that a cache answers whole checks nothing, so it counts nothing
    let (code, whole) = build();
    assert_eq!((code, &whole["status"]), (Some(0), &json!("completed")));
    assert_eq!(whole["checks"], json!([]));
    assert_eq!(read(&whole), Err("no check was counted".to_owned()));

    fs::write(&base, BASE.replace("let x = 1.0", "let x = 2.0")).expect("write");
    let (_, leaf) = build();
    assert_eq!(
        read(&leaf),
        Ok(Seen {
            status: "completed".to_owned(),
            modules: ["App.Base: source", "App.Main: taken from the store"]
                .map(str::to_owned)
                .to_vec(),
            renewed: [
                "exported App.Base: same",
                "lowered App.Base: changed",
                "module App.Base: changed",
                "said App.Base: changed",
                "source App.Base: changed",
                "words App.Base: changed",
                "world App.Base: same",
            ]
            .map(str::to_owned)
            .to_vec(),
            interfaces: json!([]),
        })
    );

    let signature = BASE
        .replace("z)", "z, w)")
        .replace("z : Float\nlet z = 1.0", "z : Int\nlet z = 1");
    fs::write(&base, signature + "\nlet w = 2.0\n").expect("write");
    let (_, signature) = build();
    let seen = read(&signature).expect("a report");
    // no text names what changed
    assert_eq!(
        seen.modules,
        ["App.Base: source", "App.Main: taken from the store"]
    );
    assert_eq!(
        seen.interfaces,
        json!([{
            "module": "App.Base",
            "added": ["w"],
            "changed": ["z"],
            "removed": [],
            "types": false
        }])
    );
    assert!(
        seen.renewed
            .contains(&"named App.Base by App.Main: same".to_owned())
    );

    // a later compiler may say more; one that means something else says so
    let mut later = signature.clone();
    later["new"] = json!({ "field": 1 });
    later["checks"][0]["new"] = json!(true);
    assert_eq!(read(&later), read(&signature));
    later["schema-version"] = json!(2);
    assert_eq!(read(&later), Err("schema 2".to_owned()));
}

#[test]
fn a_report_of_a_failed_run_has_what_it_did_and_a_person_reads_the_same() {
    let (root, base) = app("incremental-report-failed");
    let check = ["check", "--timings"];
    assert!(flick(&root, &check).status.success());
    fs::write(
        &base,
        BASE.replace("x : Float\nlet x = 1.0", "x : String\nlet x = \"\""),
    )
    .expect("write");
    let out = flick(&root, &["check", "--timings", "--diagnostics", "json"]);
    assert_eq!(out.status.code(), Some(1));
    let failed = read(&event(&out)).expect("a report");
    assert_eq!(failed.status, "failed");
    assert_eq!(
        failed.modules,
        ["App.Base: source", "App.Main: import App.Base ← source"]
    );
    assert_eq!(failed.interfaces[0]["changed"], json!(["x"]));

    // the text of before and the edit again: its answers come back
    fs::write(&base, BASE).expect("write");
    let out = flick(&root, &check);
    let stderr = String::from_utf8_lossy(&out.stderr);
    for line in ["  interface of App.Base: ~x\n", "App.Main: "] {
        assert_eq!(stderr.contains(line), line.contains("~x"), "{stderr}");
    }
    assert!(stderr.contains("Inputs: 1 new or changed of "), "{stderr}");
}

#[test]
fn a_report_changes_neither_the_build_nor_what_it_says() {
    let (root, _) = app("incremental-report-output");
    let built = |args: &[&str]| {
        let _ = fs::remove_dir_all(root.join("app/dist"));
        let _ = fs::remove_dir_all(root.join("cache"));
        let out = flick(&root, args);
        assert_eq!(out.status.code(), Some(0), "{out:?}");
        let files = files(&root.join("app/dist"));
        assert!(!files.is_empty());
        (out.stdout, files)
    };
    assert_eq!(built(&BUILD), built(&["build", "--target", "js"]));
}

#[test]
fn an_inspection_of_dependencies_writes_and_checks_nothing() {
    let (root, base) = app("incremental-inspect");
    let inspect = |module: &str| flick(&root, &["inspect", module, "--emit", "deps"]);
    let none = inspect("App.Base");
    assert_eq!(none.status.code(), Some(2));
    let said = String::from_utf8_lossy(&none.stderr).into_owned();
    assert!(said.contains("run `flick check` first"), "{said}");
    assert!(!root.join("cache").exists(), "a look makes no cache");

    assert!(flick(&root, &["check"]).status.success());
    let state = || {
        (files(&root.join("cache")).into_iter())
            .map(|(path, _)| {
                let changed =
                    fs::metadata(root.join("cache").join(&path)).and_then(|meta| meta.modified());
                (path, changed.expect("a time"))
            })
            .collect::<Vec<_>>()
    };
    let before = state();
    let read = |module: &str| {
        let out = inspect(module);
        assert!(out.status.success(), "{out:?}");
        serde_json::from_slice::<Value>(&out.stdout).expect("JSON")
    };
    let of = |list: &Value, id: &str| {
        let list = list.as_array().expect("a list");
        (list.iter().find(|asked| asked["id"] == id))
            .unwrap_or_else(|| panic!("no `{id}` in {list:#?}"))
            .clone()
    };
    let found = read("App.Base");
    assert_eq!(found["module"], "App.Base");
    assert_eq!(found["truncated"], false);
    of(&found["reads"], "source App.Base");
    let reader = of(&found["read-by"], "named App.Base by App.Main");
    assert_eq!(reader["edges"], json!(["module App.Main"]));
    // the last check, whatever the files say by now
    fs::write(&base, "no module").expect("write");
    assert_eq!(read("App.Base"), found);
    let text = found.to_string();
    assert!(!text.contains(&*root.to_string_lossy()), "{text}");
    assert_eq!(state(), before);
}
