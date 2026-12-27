//! What startup builds after reading the built-in interfaces from their
//! cache, and when it builds it at all.

use std::fs;
use std::path::Path;
use std::process::Command;

use crate::common::project;

/// What startup builds after reading the cache is timed when a module is
/// checked, and not built when the store gives every module.
#[test]
fn timings_show_the_built_in_environment_only_when_a_module_is_checked() {
    let app = project(
        "builtins_cache_environment",
        &[
            (
                "flick.toml",
                "schema-version = 1\n\n[project]\nkind = \"lib\"\n",
            ),
            (
                "src/App/Main.fl",
                "module App.Main exposing (x)\nx : Int\nlet x = 1\n",
            ),
        ],
    );
    let cache = app.join("cache");
    let std = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/std");
    let phases = || {
        let out = Command::new(env!("CARGO_BIN_EXE_flick"))
            .args(["check", "--timings"])
            .current_dir(&app)
            .env("FLICK_STD_PATH", &std)
            .env("XDG_CACHE_HOME", &cache)
            .output()
            .expect("flick runs");
        assert!(out.status.success(), "{out:?}");
        String::from_utf8(out.stderr).expect("utf-8 stderr")
    };
    let first = phases();
    for phase in ["built-in environment learned", "lang items found"] {
        assert!(first.contains(phase), "{phase}: {first}");
    }
    let stored = phases();
    assert!(!stored.contains("built-in environment learned"), "{stored}");
}

/// A REPL phrase after the first run takes the built-in modules, their IR
/// and their declarations from the cache instead of checking and lowering
/// the standard library again.
#[test]
fn a_warm_repl_phrase_lowers_no_built_in_module() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("builtins_repl_warm");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("temp dir");
    let cache = dir.join("cache");
    let std = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/std");
    let run = || {
        let out = Command::new(env!("CARGO_BIN_EXE_flick"))
            .args(["repl", "--timings", "--color", "never"])
            .args(["--eval", "let twice x = x * 2", "--eval", "twice 21"])
            .current_dir(&dir)
            .env("FLICK_STD_PATH", &std)
            .env("XDG_CACHE_HOME", &cache)
            .output()
            .expect("flick runs");
        assert!(out.status.success(), "{out:?}");
        let stdout = String::from_utf8(out.stdout).expect("utf-8 stdout");
        assert!(stdout.contains("42"), "{stdout}");
        String::from_utf8(out.stderr).expect("utf-8 stderr")
    };
    run();
    let warm = run();
    assert!(warm.contains("built-in IR index header read"), "{warm}");
    assert!(warm.contains("stdlib.ir.decoded_modules"), "{warm}");
    for phase in ["built-in modules checked", "built-in modules lowered"] {
        assert!(!warm.contains(phase), "{phase}: {warm}");
    }
}
