//! A saved file of the built-in modules whose bytes changed but still
//! decode is rejected by its checksum and made again: a build never emits
//! what a damaged cache says the `std` is.

use std::fs;
use std::path::Path;
use std::process::Command;

use crate::common::project;

#[test]
fn a_damaged_file_of_the_built_in_modules_is_made_again() {
    let app = project(
        "builtins_cache_damaged",
        &[
            (
                "flick.toml",
                concat!(
                    "schema-version = 1\n\n[project]\nkind = \"lib\"\n",
                    crate::official_packages!()
                ),
            ),
            (
                "src/App/Main.fl",
                "module App.Main exposing (x)\n\nimport Markdown\n\nx : String\nlet x = Markdown.escape \"<\"\n",
            ),
        ],
    );
    let cache = app.join("cache");
    let std = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/std");
    // each build misses the build cache, so each reads the built-in modules
    let build = || {
        let _ = fs::remove_dir_all(app.join(".flick"));
        let out = Command::new(env!("CARGO_BIN_EXE_flick"))
            .args(["build", "--timings", "--quiet"])
            .current_dir(&app)
            .env("FLICK_STD_PATH", &std)
            .env("XDG_CACHE_HOME", &cache)
            .output()
            .expect("flick runs");
        let stderr = String::from_utf8(out.stderr).expect("utf-8 stderr");
        assert!(out.status.success(), "{stderr}");
        let js = fs::read_to_string(app.join("dist/_flick/Markdown.js")).expect("emitted");
        (js, stderr)
    };
    let (clean, _) = build();
    assert!(clean.contains("&lt;"), "{clean}");
    let saved = |suffix: &str| {
        (fs::read_dir(cache.join("flick")).expect("cache"))
            .map(|entry| entry.expect("an entry").path())
            .find(|path| path.to_string_lossy().ends_with(suffix))
            .unwrap_or_else(|| panic!("a saved {suffix}"))
    };
    let changes = [
        (".jsonl", "builtin-interfaces-jsonl-v1", "escape", "ESCAPE"),
        (
            ".preflight.cbor",
            "builtin-preflight-cbor-v1",
            "escape",
            "ESCAPE",
        ),
        (".ir.v2.cbor", "builtin-ir-v2", "&lt;", "&LT;"),
    ];
    for (suffix, kind, from, to) in changes {
        let path = saved(suffix);
        let whole = fs::read(&path).expect("a saved file");
        let at = (whole.windows(from.len()))
            .position(|window| window == from.as_bytes())
            .unwrap_or_else(|| panic!("{from} in {suffix}"));
        let mut damaged = whole.clone();
        damaged[at..at + to.len()].copy_from_slice(to.as_bytes());
        fs::write(&path, &damaged).expect("a damaged file");
        if suffix == ".ir.v2.cbor" {
            // A lazy reader can recover just the damaged section from source.
            let (js, stderr) = build();
            assert_eq!(js, clean, "{stderr}");
            assert!(stderr.contains("corrupted IR section"), "{stderr}");
            assert!(stderr.contains("(Markdown)"), "{stderr}");
            // Repeat the corruption with preflight missing to force a full read.
            fs::write(&path, &damaged).expect("a damaged IR section");
            fs::remove_file(saved(".preflight.cbor")).expect("remove preflight");
        }
        let (js, stderr) = build();
        assert_eq!(js, clean, "{suffix}: {stderr}");
        assert!(
            stderr.contains(&format!("Rejected as damaged: {kind} ")),
            "{suffix}: {stderr}"
        );
        assert_eq!(
            fs::read(&path).expect("saved"),
            whole,
            "{suffix}: saved anew"
        );
    }
}
