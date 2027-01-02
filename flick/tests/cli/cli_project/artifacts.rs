use super::*;
#[cfg(feature = "wasm-backends")]
use flick_core::types::{builtin_sources, implicit_package_of};
use std::collections::BTreeSet;
use std::time::{Duration, Instant, UNIX_EPOCH};
use std::{str, thread};

#[test]
fn cache_identity_keeps_selected_roots_separate_from_available_sources() {
    let a = "module A exposing (answer)\nanswer : Float\nlet answer = 1\n";
    let b = "module B exposing (answer)\nanswer : Float\nlet answer = 2\n";
    let dir = project(
        "cli_cache_selected_roots",
        &[("flick.toml", LIB), ("src/A.fl", a), ("src/B.fl", b)],
    );
    let first = flick_in(&dir, &["build", "src/A.fl"]);
    assert_eq!(code(&first), Some(0), "{first:?}");
    assert!(dir.join("dist/A.js").exists());
    let same = flick_in(&dir, &["build", "./src/../src/A.fl", "src/A.fl"]);
    assert_eq!(code(&same), Some(0), "{same:?}");
    assert_eq!(cached(&dir), 1, "normalized selection is a set");
    let second = flick_in(&dir, &["build", "src/B.fl"]);
    assert_eq!(code(&second), Some(0), "{second:?}");
    assert!(dir.join("dist/B.js").exists(), "B is not an A cache hit");
    assert_eq!(cached(&dir), 2);

    let dir = project(
        "cli_cache_partial_then_invalid_full",
        &[
            ("flick.toml", LIB),
            ("src/A.fl", a),
            (
                "src/B.fl",
                "module B exposing (answer)\nanswer : Float\nlet answer = \"wrong\"\n",
            ),
        ],
    );
    let partial = flick_in(&dir, &["build", "src/A.fl"]);
    assert_eq!(code(&partial), Some(0), "{partial:?}");
    assert_eq!(cached(&dir), 1);
    let full = flick_in(&dir, &["build"]);
    assert_eq!(code(&full), Some(1), "{full:?}");
    assert!(stderr(&full).contains("FLICK-T003"), "{full:?}");
    assert!(
        dir.join("dist/A.js").exists(),
        "failure keeps the last publication"
    );
    assert_eq!(cached(&dir), 1, "a failed full build is not cached");
}

#[test]
fn publication_reconciles_emit_modes_on_cache_misses_and_hits() {
    let dir = project(
        "cli_emit_reconciliation",
        &[
            ("flick.toml", APP),
            ("src/App/Main.fl", MAIN),
            ("dist/notes.txt", "mine"),
        ],
    );
    for _ in 0..2 {
        let js = flick_in(&dir, &["build", "--target", "js", "--declarations"]);
        assert_eq!(code(&js), Some(0), "{js:?}");
        assert!(dir.join("dist/App/Main.js").exists());
        assert!(dir.join("dist/App/Main.d.ts").exists());
        assert!(!dir.join("dist/App/Main.ts").exists());
        let ts = flick_in(&dir, &["build", "--target", "js", "--typescript"]);
        assert_eq!(code(&ts), Some(0), "{ts:?}");
        assert!(dir.join("dist/App/Main.ts").exists());
        for stale in ["App/Main.js", "App/Main.js.map", "App/Main.d.ts"] {
            assert!(!dir.join("dist").join(stale).exists(), "stale {stale}");
        }
        assert_eq!(
            fs::read_to_string(dir.join("dist/notes.txt")).expect("notes"),
            "mine"
        );
    }
    assert_eq!(
        cached(&dir),
        2,
        "the second cycle restores cached artifacts"
    );
    assert_eq!(code(&flick_in(&dir, &["clean"])), Some(0));
    assert_eq!(
        dist(&dir),
        vec![("dist/notes.txt".to_owned(), "mine".to_owned())]
    );
}

#[test]
fn publication_removes_renamed_modules_without_claiming_user_files() {
    let original = "module Original exposing (answer)\nlet answer = 1\n";
    let renamed = "module Renamed exposing (answer)\nlet answer = 2\n";
    let dir = project(
        "cli_module_reconciliation",
        &[
            ("flick.toml", LIB),
            ("src/Original.fl", original),
            ("dist/notes.txt", "mine"),
        ],
    );
    assert_eq!(code(&flick_in(&dir, &["build"])), Some(0));
    fs::remove_file(dir.join("src/Original.fl")).expect("remove original");
    fs::write(dir.join("src/Renamed.fl"), renamed).expect("rename");
    assert_eq!(code(&flick_in(&dir, &["build"])), Some(0));
    for stale in ["Original.js", "Original.js.map", "Original.iface"] {
        assert!(!dir.join("dist").join(stale).exists(), "stale {stale}");
    }
    assert!(dir.join("dist/Renamed.js").exists());
    fs::remove_file(dir.join("src/Renamed.fl")).expect("remove renamed");
    fs::write(dir.join("src/Original.fl"), original).expect("restore original");
    assert_eq!(code(&flick_in(&dir, &["build"])), Some(0));
    assert_eq!(
        cached(&dir),
        2,
        "returning to the original source is a cache hit"
    );
    assert!(!dir.join("dist/Renamed.js").exists());
    assert!(dir.join("dist/Original.js").exists());
    assert_eq!(code(&flick_in(&dir, &["clean"])), Some(0));
    assert_eq!(
        dist(&dir),
        vec![("dist/notes.txt".to_owned(), "mine".to_owned())]
    );
}

#[test]
fn a_failed_publication_does_not_forget_the_previous_manifest() {
    let dir = project(
        "cli_publication_failure",
        &[
            ("flick.toml", APP),
            ("src/App/Main.fl", MAIN),
            ("dist/notes.txt", "mine"),
        ],
    );
    assert_eq!(code(&flick_in(&dir, &["build", "--target", "js"])), Some(0));
    fs::create_dir(dir.join("dist/App/Main.ts")).expect("blocked output");
    let failed = flick_in(&dir, &["build", "--target", "js", "--typescript"]);
    assert_eq!(code(&failed), Some(1), "{failed:?}");
    assert!(stderr(&failed).contains("FLICK-P013"), "{failed:?}");
    assert!(
        dir.join("dist/App/Main.js").exists(),
        "stale removal waits for successful writes"
    );
    assert_eq!(code(&flick_in(&dir, &["clean"])), Some(0));
    assert!(
        !dir.join("dist/App/Main.js").exists(),
        "the old manifest is still owned"
    );
    assert_eq!(
        fs::read_to_string(dir.join("dist/notes.txt")).expect("notes"),
        "mine"
    );
}

#[test]
fn failed_generation_builds_release_their_reservations() {
    let dir = project(
        "cli_failed_generation",
        &[
            ("flick.toml", APP),
            (
                "src/App/Main.fl",
                "module App.Main exposing (main)\nlet main () = missing\n",
            ),
        ],
    );
    let failed = flick_in(&dir, &["run"]);
    assert_eq!(code(&failed), Some(1), "{failed:?}");
    assert_eq!(
        fs::read_dir(dir.join(".flick/run"))
            .expect("reservation root")
            .count(),
        0,
        "a typechecking failure cannot leak a reserved generation"
    );
}

/// `flick build --watch` in a project, ended with the test.
struct Watcher(process::Child);

impl Watcher {
    fn start(dir: &Path) -> Self {
        Self(
            process::Command::new(env!("CARGO_BIN_EXE_flick"))
                .args(["build", "--watch"])
                .current_dir(dir)
                .stdout(Stdio::null())
                .spawn()
                .expect("watch"),
        )
    }

    fn until(&mut self, ready: impl Fn() -> bool) {
        let deadline = Instant::now() + Duration::from_mins(1);
        while !ready() {
            assert!(
                self.0.try_wait().expect("watch status").is_none(),
                "watch exited"
            );
            assert!(
                Instant::now() < deadline,
                "watch did not publish the change"
            );
            thread::sleep(Duration::from_millis(20));
        }
    }
}

impl Drop for Watcher {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

#[test]
fn build_watch_follows_a_library_added_while_it_runs() {
    let library =
        |answer| format!("module Lib.Answer exposing (answer)\nlet answer = \"{answer}\"\n");
    let dir = project(
        "cli_watch_added_library",
        &[
            ("app/flick.toml", LIB),
            (
                "app/src/Main.fl",
                "module Main exposing (shown)\nlet shown = \"alone\"\n",
            ),
            (
                "lib/flick.toml",
                "schema-version = 1\n\n[package]\nname = \"lib\"\nversion = \"0.1.0\"\n\n[project]\nkind = \"lib\"\n",
            ),
            ("lib/src/Lib/Answer.fl", &library("first")),
        ],
    );
    let app = dir.join("app");
    let built = |text: &str| {
        let source = fs::read_to_string(app.join("dist/Main.js")).unwrap_or_default();
        let library = fs::read_to_string(app.join("dist/Lib/Answer.js")).unwrap_or_default();
        source.contains(text) || library.contains(text)
    };
    let mut watch = Watcher::start(&app);
    watch.until(|| built("alone"));
    fs::write(
        app.join("flick.toml"),
        format!("{LIB}\n[dependencies]\nlib = {{ path = \"../lib\" }}\n"),
    )
    .expect("dependency");
    fs::write(
        app.join("src/Main.fl"),
        "module Main exposing (shown)\nimport Lib.Answer\nlet shown = Lib.Answer.answer\n",
    )
    .expect("import");
    watch.until(|| built("first"));
    fs::write(dir.join("lib/src/Lib/Answer.fl"), library("second")).expect("library");
    watch.until(|| built("second"));
}

#[test]
fn build_watch_follows_changes_creation_and_deletion_with_a_future_file() {
    let dir = project(
        "cli_watch_future",
        &[
            ("flick.toml", LIB),
            (
                "src/Main.fl",
                "module Main exposing (answer)\nlet answer = 1\n",
            ),
            (
                "src/Future.fl",
                "module Future exposing (answer)\nlet answer = 0\n",
            ),
        ],
    );
    let set_time = |path: &Path, seconds| {
        fs::File::open(path)
            .expect("source")
            .set_times(fs::FileTimes::new().set_modified(UNIX_EPOCH + Duration::from_secs(seconds)))
            .expect("timestamp");
    };
    set_time(&dir.join("src/Future.fl"), 4_102_444_800);
    set_time(&dir.join("src/Main.fl"), 1_000);
    let mut watch = Watcher::start(&dir);
    watch.until(|| cached(&dir) == 1);
    let original = fs::read(dir.join("dist/Main.js")).expect("initial artifact");
    fs::write(
        dir.join("src/Main.fl"),
        "module Main exposing (answer)\nlet answer = 2\n",
    )
    .expect("change");
    set_time(&dir.join("src/Main.fl"), 2_000);
    watch.until(|| cached(&dir) == 2);
    assert_ne!(
        fs::read(dir.join("dist/Main.js")).expect("changed artifact"),
        original
    );
    fs::write(
        dir.join("src/New.fl"),
        "module New exposing (answer)\nlet answer = 3\n",
    )
    .expect("create");
    watch.until(|| cached(&dir) == 3);
    assert!(dir.join("dist/New.js").exists(), "new paths are built");
    fs::remove_file(dir.join("src/New.fl")).expect("delete");
    watch.until(|| !dir.join("dist/New.js").exists());
    assert_eq!(
        cached(&dir),
        3,
        "deletion restored the previous cached selection"
    );
}

#[cfg(unix)]
#[test]
fn ir_output_is_checked_with_the_entire_publication_before_writing() {
    use std::os::unix::fs::symlink;

    let dir = project(
        "cli_ir_publication_redirect",
        &[
            ("flick.toml", LIB),
            (
                "src/Main.fl",
                "module Main exposing (answer)\nlet answer = 1\n",
            ),
        ],
    );
    fs::create_dir_all(dir.join("dist")).expect("output directory");
    fs::write(dir.join("kept.json"), "owned elsewhere").expect("outside file");
    symlink(dir.join("kept.json"), dir.join("dist/program.ir.json")).expect("IR output symlink");
    let failed = flick_in(&dir, &["build", "--emit-ir", "json"]);
    assert_eq!(code(&failed), Some(1), "{failed:?}");
    assert!(stderr(&failed).contains("FLICK-P013"), "{failed:?}");
    assert_eq!(
        fs::read(dir.join("kept.json")).expect("outside remains"),
        b"owned elsewhere"
    );
    assert!(!dir.join("dist/Main.js").exists(), "no partial publication");
}

#[test]
fn ir_files_are_owned_outputs_without_polluting_the_normal_build_cache() {
    let dir = project(
        "cli_ir_publication_owned",
        &[
            ("flick.toml", LIB),
            (
                "src/Main.fl",
                "module Main exposing (answer)\nlet answer = 1\n",
            ),
        ],
    );
    for (format, name) in [("json", "program.ir.json"), ("cbor", "program.ir.cbor")] {
        let result = flick_in(&dir, &["build", "--emit-ir", format]);
        assert_eq!(code(&result), Some(0), "{result:?}");
        let bytes = fs::read(dir.join("dist").join(name)).expect("IR output");
        let ir = if format == "json" {
            flick_ir::Program::from_json(str::from_utf8(&bytes).expect("JSON"))
        } else {
            flick_ir::Program::from_cbor(&bytes)
        }
        .expect("portable IR");
        let mut all_core = vec!["Main"];
        // the language's own: a project that declares no official package
        // builds in none
        #[cfg(feature = "wasm-backends")]
        all_core.extend(
            (builtin_sources().iter())
                .map(|(name, _)| *name)
                .filter(|name| implicit_package_of(name).is_none()),
        );
        all_core.sort_unstable();
        let mut actual: Vec<_> = ir
            .modules
            .iter()
            .map(|module| module.name.as_str())
            .collect();
        actual.sort_unstable();
        let unique: BTreeSet<_> = actual.iter().copied().collect();
        assert_eq!(actual.len(), unique.len(), "no duplicate modules in IR");
        assert!(actual.contains(&"Main"), "own module present: {actual:?}");
        for module in &actual {
            assert!(
                all_core.binary_search(module).is_ok(),
                "unexpected module `{module}` outside own + language-core built-ins"
            );
        }
        #[cfg(feature = "wasm-backends")]
        {
            assert!(
                actual.len() < all_core.len(),
                "unreached built-ins must be omitted without --declarations: {actual:?}"
            );
            for unreached in ["String.CaseData", "Local.Array"] {
                assert!(
                    !actual.contains(&unreached),
                    "unreached built-in `{unreached}` should be omitted"
                );
            }
            for item in &ir.lang {
                assert!(
                    ir.modules.iter().any(|m| m.name == item.module),
                    "missing builtin IR for {}",
                    item.lang
                );
            }
            // Under --declarations, every non-shadowed language-core built-in is included.
            let decl = flick_in(&dir, &["build", "--declarations", "--emit-ir", format]);
            assert_eq!(code(&decl), Some(0), "{decl:?}");
            let decl_bytes = fs::read(dir.join("dist").join(name)).expect("declarations IR output");
            let decl_ir = if format == "json" {
                flick_ir::Program::from_json(str::from_utf8(&decl_bytes).expect("JSON"))
            } else {
                flick_ir::Program::from_cbor(&decl_bytes)
            }
            .expect("portable declarations IR");
            let mut decl_actual: Vec<_> = decl_ir
                .modules
                .iter()
                .map(|module| module.name.as_str())
                .collect();
            decl_actual.sort_unstable();
            assert_eq!(
                decl_actual, all_core,
                "--declarations emits the exact full module inventory"
            );
        }
        let result = flick_in(&dir, &["clean"]);
        assert_eq!(code(&result), Some(0), "{result:?}");
        assert!(!dir.join("dist").join(name).exists(), "clean owns IR");
    }
    let result = flick_in(&dir, &["build"]);
    assert_eq!(code(&result), Some(0), "{result:?}");
    assert!(!dir.join("dist/program.ir.json").exists());
    assert!(!dir.join("dist/program.ir.cbor").exists());
}

#[cfg(unix)]
#[test]
fn a_trusted_project_alias_keeps_publication_and_clean_ownership_consistent() {
    use std::os::unix::fs::symlink;

    let dir = project(
        "cli_trusted_project_alias",
        &[
            ("real/flick.toml", LIB),
            (
                "real/src/Main.fl",
                "module Main exposing (answer)\nlet answer = 1\n",
            ),
        ],
    );
    symlink(dir.join("real"), dir.join("alias")).expect("project alias");
    let selected = dir.join("alias").to_string_lossy().into_owned();
    for command in ["build", "build", "clean", "build"] {
        let result = flick_in(&dir, &["--project", &selected, command]);
        assert_eq!(code(&result), Some(0), "{command}: {result:?}");
        assert_eq!(dir.join("real/dist/Main.js").exists(), command != "clean");
    }
    let outside = dir.join("unowned");
    fs::create_dir(&outside).expect("outside directory");
    fs::write(outside.join("Main.js"), "owned elsewhere").expect("outside file");
    fs::remove_dir_all(dir.join("real/dist")).expect("remove output");
    symlink(&outside, dir.join("real/dist")).expect("output redirect");
    for command in ["build", "clean"] {
        let result = flick_in(&dir, &["--project", &selected, command]);
        assert_eq!(code(&result), Some(1), "{command}: {result:?}");
        assert!(stderr(&result).contains("FLICK-P013"), "{result:?}");
        assert_eq!(
            fs::read(outside.join("Main.js")).expect("outside remains"),
            b"owned elsewhere"
        );
    }
}
