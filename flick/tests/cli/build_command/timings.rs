use std::fs;
use std::process::Command;

use super::{APP, MAIN, project};

#[test]
fn timings_name_the_phases_and_the_input_that_missed_the_cache() {
    // TypeScript is generated from the whole program at once
    let typescript = format!("{APP}\n[target.js]\ntypescript = true\n");
    let dir = project(
        "build_timings",
        &[("flick.toml", &typescript), ("src/App/Main.fl", MAIN)],
    );
    // its own cache and store, beside the project: a module another run
    // stored would not be compiled here
    let cache = dir.with_extension("cache");
    let _ = fs::remove_dir_all(&cache);
    let stderr = |args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_flick"))
            .args(args)
            .current_dir(&dir)
            .env_remove("NO_COLOR")
            .env("XDG_CACHE_HOME", &cache)
            .env_remove("FLICK_STORE")
            .output()
            .expect("flick runs");
        assert!(out.status.success(), "{out:?}");
        String::from_utf8(out.stderr).expect("utf-8 stderr")
    };
    let first = stderr(&["build", "--timings"]);
    assert!(first.contains(" ms  Compiling Flick modules\n"), "{first}");
    assert!(first.contains(" ms  App.Main\n"), "{first}");
    assert!(
        first.contains("Build cache missed: no earlier build is recorded\n"),
        "{first}"
    );
    // a hit compiles nothing and reports no miss
    let hit = stderr(&["build", "--timings"]);
    assert!(hit.contains(" ms  Checking build cache\n"), "{hit}");
    assert!(
        !hit.contains("Compiling") && !hit.contains("missed"),
        "{hit}"
    );
    assert!(stderr(&["build"]).find("Timings").is_none());
    // a hit that writes its artifacts again is no miss
    fs::remove_dir_all(dir.join("dist")).expect("remove the output");
    let restored = stderr(&["build", "--timings"]);
    assert!(
        restored.contains(" ms  Restoring cached artifacts\n"),
        "{restored}"
    );
    assert!(!restored.contains("missed"), "{restored}");
    // a hit answers from the store: it never reads or loads the component
    for loading in [
        "backend component read",
        "backend component digest",
        "backend component init",
    ] {
        for hit in [&hit, &restored] {
            assert!(!hit.contains(loading), "{loading}: {hit}");
        }
    }

    fs::write(dir.join("src/App/Main.fl"), format!("{MAIN}\n")).expect("edit");
    let events = stderr(&["build", "--timings", "--diagnostics", "json"]);
    let timings = timings_of(&events);
    assert_eq!(
        timings["cache-misses"][0],
        "the last cached build differs in `input src/App/Main.fl`"
    );
    assert_eq!(timings["modules"][0]["module"], "App.Main");
    let phases: Vec<&str> = timings["phases"]
        .as_array()
        .expect("phases")
        .iter()
        .filter_map(|p| p["label"].as_str())
        .collect();
    for expected in [
        "backend component digest",
        "backend component init (wasmtime load)",
        "backend packages report",
        "build cache key",
        "backend prepare: program CBOR encode",
        "backend prepare: source inputs",
        "backend prepare: interface inputs",
        "backend prepare: JavaScript facts",
        "backend prepare: resources & environment",
        "backend host input snapshot",
        "backend check-target: host inputs & request",
        "backend check-target: instantiate",
        "backend check-target: guest call",
        "backend generate #1: guest call",
        "backend outputs",
        "backend host request validation (decode #1)",
        "backend check-target (guest decode #2)",
        "backend generate #1 (guest decode #3)",
        "backend result validation #1",
        "backend determinism replay generate #2 (guest decode #4)",
        "backend replay validation #2",
        "backend external tool steps",
        "backend emission residual",
        "atomic output publication",
    ] {
        assert!(
            phases.contains(&expected),
            "missing attributed phase `{expected}` in {phases:?}"
        );
    }
    request_sizes_add_up(&timings);
    phases_add_up(&timings["generations"][0]);
}

/// An application is emitted one module at a time, and its phases are those of
/// all the calls.
#[test]
fn the_phases_of_an_emission_in_units_add_up_to_its_calls() {
    let build = |main: &str| {
        let files = [("flick.toml", APP), ("src/App/Main.fl", main)];
        let dir = project("build_timings_units", &files);
        let cache = dir.with_extension("cache");
        let _ = fs::remove_dir_all(&cache);
        let out = Command::new(env!("CARGO_BIN_EXE_flick"))
            .args(["build", "--profile", "release", "--timings"])
            .args(["--diagnostics", "json"])
            .current_dir(&dir)
            .env("XDG_CACHE_HOME", &cache)
            .env_remove("FLICK_STORE")
            .output()
            .expect("flick runs");
        assert!(out.status.success(), "{out:?}");
        let events = String::from_utf8(out.stderr).expect("utf-8 stderr");
        timings_of(&events)["generations"][0].clone()
    };
    let generation = build(MAIN);
    let calls = generation["calls"].as_array().expect("calls");
    let count = |name: &str| {
        let call = calls.iter().find(|call| call["call"] == name);
        call.map_or(0, |call| call["count"].as_u64().expect("a count"))
    };
    assert_eq!(count("plan"), 1, "{generation}");
    assert!(count("summarize") > 1 && count("emit") > 1, "{generation}");
    let replayed = calls.iter().map(|call| call["count"].as_u64()).sum();
    assert_eq!(Some(2 * count("replay")), replayed, "{generation}");
    phases_add_up(&generation);
    let phases = generation["phases"].as_array().expect("phases");
    assert!((phases.iter()).any(|phase| phase["label"] == "optimizer: inline"));
    // the same program is the same request
    let request = |generation: &serde_json::Value| {
        let run = generation["run"].as_str().expect("a run");
        run.split_once('-').expect("a time").0.to_owned()
    };
    assert_eq!(request(&generation), request(&build(MAIN)));
    let edited = build(&format!("{MAIN}\n"));
    assert_ne!(request(&generation), request(&edited));
}

/// The report among the events of a command.
fn timings_of(events: &str) -> serde_json::Value {
    (events.lines())
        .map(|line| serde_json::from_str::<serde_json::Value>(line).expect("an event"))
        .find(|event| event["type"] == "timings")
        .expect("a timings event")
}

/// The phases of a generation take the time of its calls once. The replay has
/// none.
fn phases_add_up(generation: &serde_json::Value) {
    let micros = |of: &serde_json::Value| of["micros"].as_u64().expect("micros");
    let phases = generation["phases"].as_array().expect("phases");
    assert!(phases.iter().any(|phase| phase["label"] == "print"));
    let whole: u64 = (generation["calls"].as_array().expect("calls").iter())
        .filter(|call| call["call"] != "replay")
        .map(micros)
        .sum();
    // each of them is rounded down
    let together: u64 = phases.iter().map(micros).sum();
    let rounded = u64::try_from(phases.len()).expect("few phases");
    assert!(
        together.abs_diff(whole) <= rounded && whole > 0,
        "{generation}"
    );
}

/// The request's byte counts: each kind of input, their sum and the whole request.
fn request_sizes_add_up(timings: &serde_json::Value) {
    let metrics = timings["metrics"].as_array().expect("metrics");
    let size = |label: &str| {
        (metrics.iter())
            .find(|m| m["label"] == label)
            .and_then(|m| m["bytes"].as_u64())
            .unwrap_or_else(|| panic!("no `{label}` in {metrics:?}"))
    };
    for label in [
        "program_bytes",
        "inputs_bytes",
        "source_bytes",
        "target_facts_bytes",
    ] {
        assert!(size(label) > 0, "expected non-zero {label} in {metrics:?}");
    }
    assert!(
        !metrics.iter().any(|m| m["label"] == "interface_bytes"),
        "flick/js does not declare interface inputs: {metrics:?}"
    );
    let kinds = ["source_bytes", "target_facts_bytes"]
        .into_iter()
        .chain(
            [
                "foreign_bytes",
                "interface_bytes",
                "resource_bytes",
                "lockfile_bytes",
            ]
            .into_iter()
            .filter(|label| metrics.iter().any(|m| m["label"] == *label)),
        )
        .map(size)
        .sum::<u64>();
    assert_eq!(kinds, size("inputs_bytes"), "{metrics:?}");
    assert_eq!(
        size("request_bytes"),
        size("program_bytes") + size("inputs_bytes")
    );
}
