use std::fs::{self, File};
use std::path::Path;
use std::process::Command;
use std::time::{Duration, SystemTime};

use super::{APP, MAIN, flick_in, project};
use crate::common::seal;

#[test]
fn absent_and_empty_plugin_inputs_have_different_build_keys() {
    let manifest = format!(
        "{APP}\n[plugins.pairs]\nfs-read = [\"settings.txt\"]\nenv = [\"FLICK_TEST_OPTIONAL_VALUE\"]\n"
    );
    let dir = project(
        "plugin_input_presence",
        &[("flick.toml", &manifest), ("src/App/Main.fl", MAIN)],
    );
    let build = |value: Option<&str>| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_flick"));
        command.current_dir(&dir).args(["build", "--timings"]);
        if let Some(value) = value {
            command.env("FLICK_TEST_OPTIONAL_VALUE", value);
        } else {
            command.env_remove("FLICK_TEST_OPTIONAL_VALUE");
        }
        let output = command.output().expect("build");
        let log = String::from_utf8(output.stderr).expect("timing log");
        assert!(output.status.success(), "{log}");
        log.contains(" ms  Compiling Flick modules\n")
    };
    assert!(build(None));
    assert!(!build(None), "same absent inputs");
    fs::write(dir.join("settings.txt"), "").expect("empty declared resource");
    assert!(build(None), "absent file became empty");
    assert!(build(Some("")), "absent variable became empty");
    assert!(!build(Some("")), "same present inputs");
    fs::remove_file(dir.join("settings.txt")).expect("remove declared resource");
    assert!(!build(None), "both inputs returned to their original state");
}

#[test]
fn unchanged_build_keeps_artifact_and_restores_a_missing_one() {
    let dir = project(
        "build_noop",
        &[("flick.toml", APP), ("src/App/Main.fl", MAIN)],
    );
    let module = dir.join("dist/App/Main.js");
    assert!(flick_in(&dir, &["build"]).status.success());
    let before = fs::metadata(&module)
        .expect("module")
        .modified()
        .expect("mtime");
    assert!(flick_in(&dir, &["build"]).status.success());
    assert_eq!(
        fs::metadata(&module)
            .expect("module")
            .modified()
            .expect("mtime"),
        before
    );
    fs::remove_file(&module).expect("remove module");
    assert!(flick_in(&dir, &["build"]).status.success());
    assert!(module.is_file());
}

#[test]
fn timings_name_the_phases_and_the_input_that_missed_the_cache() {
    // a release build asks for the whole program at once
    let release = format!("{APP}\n[build]\nprofile = \"release\"\n");
    let dir = project(
        "build_timings",
        &[("flick.toml", &release), ("src/App/Main.fl", MAIN)],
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
        assert!(!restored.contains(loading), "{loading}: {restored}");
    }

    fs::write(dir.join("src/App/Main.fl"), format!("{MAIN}\n")).expect("edit");
    let events = stderr(&["build", "--timings", "--diagnostics", "json"]);
    let timings: serde_json::Value = (events.lines())
        .map(|line| serde_json::from_str::<serde_json::Value>(line).expect("an event"))
        .find(|event| event["type"] == "timings")
        .expect("a timings event");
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
    generations_add_up(&timings);
}

/// The phases of the first call of a generation, which none of them counts twice.
fn generations_add_up(timings: &serde_json::Value) {
    let generation = &timings["generations"][0];
    let micros = |of: &serde_json::Value| of["micros"].as_u64().expect("micros");
    let phases = generation["phases"].as_array().expect("phases");
    assert!(phases.iter().any(|phase| phase["label"] == "print"));
    assert!(
        phases
            .iter()
            .any(|phase| phase["label"] == "optimizer: inline")
    );
    let call = (generation["calls"].as_array().expect("calls").iter())
        .find(|call| call["call"] == "generate")
        .expect("the first call");
    // each of them is rounded down
    let (together, whole) = (phases.iter().map(micros).sum::<u64>(), micros(call));
    let rounded = u64::try_from(phases.len()).expect("few phases");
    assert!(
        together <= whole && whole <= together + rounded,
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

#[test]
fn a_project_keeps_the_builds_stored_last() {
    let dir = project(
        "build_cache_bound",
        &[("flick.toml", APP), ("src/App/Main.fl", MAIN)],
    );
    assert!(flick_in(&dir, &["build"]).status.success());
    let cache = dir.join(".flick/cache");
    let long_ago = SystemTime::now() - Duration::from_hours(1);
    for n in 0..20 {
        let stale = cache.join(format!("stale{n}.json"));
        fs::write(&stale, "[]").expect("a stale build");
        File::options()
            .write(true)
            .open(&stale)
            .and_then(|file| file.set_modified(long_ago))
            .expect("a time of writing");
    }
    let source = dir.join("src/App/Main.fl");
    fs::write(&source, MAIN.replace("hi", "ho")).expect("an edit");
    assert!(flick_in(&dir, &["build"]).status.success());
    let kept = fs::read_dir(&cache).expect("the cache").count();
    assert_eq!(kept, 16, "the two builds and the newest of the stale ones");

    // the build stored last is still the one an unchanged build takes
    let module = dir.join("dist/App/Main.js");
    let written = |path: &Path| {
        fs::metadata(path)
            .and_then(|m| m.modified())
            .expect("mtime")
    };
    let before = written(&module);
    assert!(flick_in(&dir, &["build"]).status.success());
    assert_eq!(written(&module), before);
}

/// In release, a module reads the fields of a projection another module
/// exports where it uses it, from that module's body: the build cache keys
/// on every source, so an edit of that body alone, its type the same,
/// builds the module that inlined it again.
#[test]
fn an_edited_projection_builds_again_the_module_that_inlined_it() {
    let lib = |label: &str| {
        format!(
            "module App.Lib exposing (User, get)\n\n\
             type alias User = {{ name : String; nick : String }}\n\n\
             get : User -> String\nlet get = .{label}\n"
        )
    };
    let main = "module App.Main exposing (main)\n\n\
        import App.Lib exposing (User)\nimport Host\nimport Platform\n\n\
        main : Unit ->{Host.Arguments, Host.Console; AppError} Unit\n\
        let main () =\n  \
        let users = List.map ({ name = _1; nick = _1 ++ \"!\" }) (Platform.args ())\n  \
        Platform.stdout_line (show (List.map App.Lib.get users))\n";
    let dir = project(
        "build_projection",
        &[
            ("flick.toml", APP),
            ("src/App/Lib.fl", &lib("name")),
            ("src/App/Main.fl", main),
        ],
    );
    let built = |dir: &Path| {
        let out = flick_in(dir, &["build", "--profile", "release"]);
        assert!(out.status.success(), "{out:?}");
        fs::read_to_string(dir.join("dist/App/Main.js")).expect("the module")
    };
    let read = |js: &str, label: &str| {
        js.contains(&format!(".{label};")) || js.contains(&format!(".{label});"))
    };
    let before = built(&dir);
    assert!(read(&before, "name") && !before.contains("get"), "{before}");
    fs::write(dir.join("src/App/Lib.fl"), lib("nick")).expect("an edit");
    let after = built(&dir);
    assert!(read(&after, "nick") && !read(&after, "name"), "{after}");
}

/// A `node` a build pins is hashed and asked its version once: later builds
/// take its pin from the store while `stat` says it is unchanged, and a
/// changed `node` is hashed again and misses the build cache.
#[cfg(unix)]
#[test]
fn an_unchanged_tool_is_pinned_from_the_store() {
    use std::os::unix::fs::PermissionsExt;
    use std::process::Output;

    let dir = project(
        "build_tool_stamp",
        &[("flick.toml", APP), ("src/App/Main.fl", MAIN)],
    );
    let (bin, log) = (dir.join("bin"), dir.join("node.log"));
    fs::create_dir_all(&bin).expect("bin");
    let node = |version: &str| {
        let path = bin.join("node");
        let script = format!(
            "#!/bin/sh\necho \"$@\" >> '{}'\nif [ \"$1\" = --version ]; then echo {version}; fi\n",
            log.display()
        );
        fs::write(&path, script).expect("node");
        fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).expect("mode");
        // settled: a file changed within its clock tick is not remembered
        let past = SystemTime::now() - Duration::from_secs(60);
        File::options()
            .write(true)
            .open(&path)
            .and_then(|f| f.set_modified(past))
            .expect("mtime");
    };
    let build = || -> Output {
        let out = Command::new(env!("CARGO_BIN_EXE_flick"))
            .args(["build", "--timings"])
            .current_dir(&dir)
            .env("PATH", format!("{}:/usr/bin:/bin", bin.display()))
            .env("FLICK_STORE", dir.join("store"))
            .output()
            .expect("flick runs");
        assert!(out.status.success(), "{out:?}");
        out
    };
    let calls = || fs::read_to_string(&log).map_or(0, |l| l.lines().count());
    node("v24.0.0");
    build();
    assert_eq!(calls(), 1, "the first build asks the version");
    build();
    assert_eq!(calls(), 1, "an unchanged node is not run again");
    node("v24.0.1");
    let changed = String::from_utf8(build().stderr).expect("utf-8");
    assert_eq!(calls(), 2, "a changed node is hashed and asked again");
    assert!(changed.contains("Build cache missed"), "{changed}");
}

#[test]
fn corrupt_artifact_cache_rebuilds_the_clean_output() {
    let source = MAIN.replace("hi", "CACHE_TEST_MARKER");
    let dir = project(
        "build_corrupt_entry",
        &[("flick.toml", APP), ("src/App/Main.fl", &source)],
    );
    let cold = flick_in(&dir, &["--silent", "build"]);
    assert!(cold.status.success(), "{cold:?}");
    let module = dir.join("dist/App/Main.js");
    let expected = fs::read(&module).expect("clean JS");
    let entry = fs::read_dir(dir.join(".flick/cache"))
        .expect("cache")
        .next()
        .expect("cached build")
        .expect("entry")
        .path();
    let original = fs::read(&entry).expect("clean entry");
    let mut changed = original.clone();
    let marker = b"CACHE_TEST_MARKER";
    // Preserve the serialized structure and string length while changing its value.
    let at = changed
        .windows(marker.len())
        .position(|s| s == marker)
        .expect("JS literal");
    changed[at] = b'X';
    for damaged in [&changed[..], &original[..original.len() / 2]] {
        fs::write(&entry, damaged).expect("damaged entry");
        fs::remove_dir_all(dir.join("dist")).expect("remove previous outputs");
        let rebuilt = flick_in(&dir, &["--silent", "build"]);
        assert!(rebuilt.status.success(), "{rebuilt:?}");
        assert_eq!(rebuilt.stderr, cold.stderr, "clean diagnostics");
        assert_eq!(fs::read(&module).expect("rebuilt JS"), expected);
        assert_eq!(fs::read(&entry).expect("repaired entry"), original);
    }
}

/// The same component pin can have a different cached target contract. A
/// hit must agree with a fresh preflight under the current descriptor.
#[cfg(feature = "wasm-backends")]
#[test]
fn build_cache_tracks_storage_capabilities_and_profile() {
    use flick_backend::{Capability, Descriptor};

    let source = r"module App.Main exposing (main)

import Host
import Platform

answer : Int -> List Int
let answer seed = mut {
  let a = Local.Array.make 1 seed
  Local.Array.to_list a
}

main : Unit ->{Host.Console; AppError} Unit
let main () = Platform.stdout_line (show (answer 42))
";
    let dir = project(
        "build_storage_contract",
        &[("flick.toml", APP), ("src/App/Main.fl", source)],
    );
    let store = dir.join("store");
    let build = |profile: &str, success: bool| {
        let out = Command::new(env!("CARGO_BIN_EXE_flick"))
            .args([
                "build",
                "--offline",
                "--target",
                "js",
                "--timings",
                "--profile",
                profile,
            ])
            .current_dir(&dir)
            .env("FLICK_STORE", &store)
            .output()
            .expect("build");
        let log = String::from_utf8(out.stderr).expect("build log");
        assert_eq!(out.status.success(), success, "{log}");
        log
    };
    let restored = |log: &str| log.contains("Restoring cached artifacts");
    let module = dir.join("dist/App/Main.js");
    for profile in ["debug", "release"] {
        assert!(!restored(&build(profile, true)));
        let cold = fs::read(&module).expect("cold output");
        fs::remove_file(&module).expect("require restoration");
        assert!(restored(&build(profile, true)));
        assert_eq!(fs::read(&module).expect("warm output"), cold);
    }

    let (path, mut descriptor) = fs::read_dir(store.join("descriptors"))
        .expect("descriptor cache")
        .flatten()
        .find_map(|file| {
            let bytes = fs::read(file.path()).ok()?;
            let d: Descriptor = ciborium::from_reader(bytes.as_slice()).ok()?;
            (d.identity.id == "flick/js").then(|| (file.path(), d))
        })
        .expect("cached JS descriptor");
    let original = fs::read(&path).expect("original descriptor");
    let sha256 = path.file_stem().expect("a digest").to_string_lossy();
    let save = |d: &Descriptor| {
        let mut bytes = Vec::new();
        ciborium::into_writer(d, &mut bytes).expect("encode");
        let record = seal("backend-descriptor-cbor-v1", &sha256, bytes);
        fs::write(&path, record).expect("descriptor");
    };
    // A changed memory policy is a new target even when it still accepts this program.
    for version in ["0.1.0", "0.2.0"] {
        let mut policy = descriptor.clone();
        policy.capabilities.push(Capability {
            name: "memory.alignment".into(),
            version: version.into(),
        });
        save(&policy);
        assert!(!restored(&build("debug", true)));
    }

    descriptor
        .capabilities
        .retain(|c| c.name != "storage.local");
    save(&descriptor);
    fs::remove_file(&module).expect("remove successful output");
    for profile in ["debug", "release"] {
        let rejected = build(profile, false);
        assert!(
            rejected.contains("FLICK-P013")
                && rejected.contains("storage.local")
                && rejected.contains("Main.fl"),
            "{rejected}"
        );
        assert!(!restored(&rejected) && !module.exists(), "{rejected}");
    }
    fs::write(&path, original).expect("restore descriptor");
    assert!(restored(&build("debug", true)));
}
