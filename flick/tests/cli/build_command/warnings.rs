//! Warnings of a build taken from a cache: a repeated command says what the
//! run that compiled said, at the same places, and compiles nothing.

use std::fs;
use std::path::Path;
use std::process::Command;

use super::MAIN;
use crate::common::{APP, project};

/// `flick args` in `dir` with a cache of its own: the exit code, the
/// diagnostics and whether it compiled anything.
fn flick(dir: &Path, args: &[&str]) -> (Option<i32>, Vec<serde_json::Value>, bool) {
    let out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["--timings", "--diagnostics", "json"])
        .args(args)
        .current_dir(dir)
        .env("XDG_CACHE_HOME", dir.with_extension("cache"))
        .env_remove("FLICK_STORE")
        .output()
        .expect("flick runs");
    let text = [out.stdout, out.stderr].concat();
    let events: Vec<serde_json::Value> = (String::from_utf8(text).expect("utf-8").lines())
        .filter_map(|line| serde_json::from_str(line).ok())
        .collect();
    let compiled = (events.iter())
        .filter_map(|event| event["stages"].as_array())
        .flatten()
        .any(|stage| stage["label"] == "Compiling Flick modules");
    let said = (events.into_iter())
        .filter(|event| event.get("code").is_some())
        .collect();
    (out.status.code(), said, compiled)
}

#[test]
fn a_build_with_a_warning_is_cached_and_says_it_again() {
    let warned = format!("{MAIN}\nlet unused = 1\n");
    let dir = project(
        "build_warnings",
        &[("flick.toml", APP), ("src/App/Main.fl", &warned)],
    );
    let _ = fs::remove_dir_all(dir.with_extension("cache"));
    let (code, said, compiled) = flick(&dir, &["build"]);
    assert_eq!((code, said.len(), compiled), (Some(0), 1, true), "{said:?}");
    assert_eq!(said[0]["severity"], "warning", "{said:?}");
    // from the cache, with its files in place and with them written again
    assert_eq!(flick(&dir, &["build"]), (Some(0), said.clone(), false));
    fs::remove_dir_all(dir.join("dist")).expect("remove the output");
    assert_eq!(flick(&dir, &["build"]), (Some(0), said.clone(), false));
    let (code, errors, compiled) = flick(&dir, &["build", "--warnings-as-errors"]);
    assert_eq!((code, compiled), (Some(1), false), "{errors:?}");
    assert_eq!(errors[0]["severity"], "error", "{errors:?}");
    assert_eq!(errors[0]["code"], said[0]["code"]);
    // an edit that moves the warning gives its new place
    let main = dir.join("src/App/Main.fl");
    fs::write(&main, format!("{MAIN}\n// moved\nlet unused = 1\n")).expect("edit");
    let (code, moved, compiled) = flick(&dir, &["build"]);
    assert_eq!((code, moved.len(), compiled), (Some(0), 1, true));
    assert_ne!(moved, said);
    fs::write(&main, MAIN).expect("edit");
    assert_eq!(flick(&dir, &["build"]), (Some(0), Vec::new(), true));
}
