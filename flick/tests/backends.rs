//! A backend package selection takes effect before any old output is restored.

#[cfg(feature = "wasm-backends")]
#[path = "backends/arena_locations.rs"]
mod arena_locations;
mod common;
#[cfg(feature = "wasm-backends")]
#[path = "backends/deep.rs"]
mod deep;
#[cfg(feature = "wasm-backends")]
#[path = "backends/dependencies.rs"]
mod dependencies;
#[cfg(feature = "wasm-backends")]
#[path = "backends/doctor.rs"]
mod doctor;
#[cfg(feature = "wasm-backends")]
#[path = "backends/env_gating.rs"]
mod env_gating;
#[cfg(feature = "wasm-backends")]
#[path = "backends/environments.rs"]
mod environments;
#[cfg(feature = "wasm-backends")]
#[path = "backends/foreign_adapters.rs"]
mod foreign_adapters;
#[cfg(feature = "wasm-backends")]
#[path = "backends/foreign_inline.rs"]
mod foreign_inline;
#[cfg(feature = "wasm-backends")]
#[path = "backends/foreign_meta_regression.rs"]
mod foreign_meta_regression;
#[cfg(feature = "wasm-backends")]
#[path = "backends/go.rs"]
mod go;
#[cfg(feature = "wasm-backends")]
#[path = "backends/go_adt.rs"]
mod go_adt;
#[cfg(feature = "wasm-backends")]
#[path = "backends/go_option.rs"]
mod go_option;
#[cfg(feature = "wasm-backends")]
#[path = "backends/go_record.rs"]
mod go_record;
#[cfg(feature = "wasm-backends")]
#[path = "backends/go_sources_only.rs"]
mod go_sources_only;
#[cfg(feature = "wasm-backends")]
#[path = "backends/host_stack_buffers.rs"]
mod host_stack_buffers;
#[cfg(feature = "wasm-backends")]
#[path = "backends/interfaces.rs"]
mod interfaces;
#[cfg(feature = "wasm-backends")]
#[path = "backends/kernel.rs"]
mod kernel;
#[cfg(feature = "wasm-backends")]
#[path = "backends/layout_specialize.rs"]
mod layout_specialize;
#[cfg(feature = "wasm-backends")]
#[path = "backends/library_exports.rs"]
mod library_exports;
#[cfg(feature = "wasm-backends")]
#[path = "backends/library_exports_diag.rs"]
mod library_exports_diag;
#[cfg(feature = "wasm-backends")]
#[path = "backends/llvm_wasm_migration.rs"]
mod llvm_wasm_migration;
#[cfg(feature = "wasm-backends")]
#[path = "backends/native_overrides.rs"]
mod native_overrides;
#[cfg(feature = "wasm-backends")]
#[path = "backends/review.rs"]
mod review;
#[cfg(all(feature = "wasm-backends", unix))]
#[path = "backends/steps.rs"]
mod steps;
#[cfg(feature = "wasm-backends")]
#[path = "backends/templates.rs"]
mod templates;
#[cfg(feature = "wasm-backends")]
#[path = "backends/typed_ir.rs"]
mod typed_ir;
#[cfg(feature = "wasm-backends")]
#[path = "backends/value_abi.rs"]
mod value_abi;
#[cfg(feature = "wasm-backends")]
#[path = "backends/wasm.rs"]
mod wasm;

use std::fs;
#[cfg(feature = "wasm-backends")]
use std::path::Path;

use common::{flick_in, project};

/// An app `App` that declares every official package, `std` without its
/// prelude: a program of the fixture backend is its own modules.
const CONFIG: &str = concat!(
    "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"App\"\n",
    crate::std_without_prelude!(),
    crate::optional_packages!()
);

fn pinned() -> String {
    format!(
        "{CONFIG}\n[build.backend]\nid = \"test/literal\"\nversion = \"1.0.0\"\n\
         sha256 = \"{}\"\ncomponent = \"backend.wasm\"\n",
        "a".repeat(64)
    )
}

#[test]
fn a_backend_package_selection_cannot_fall_through_to_native_codegen() {
    let root = project(
        "backend_selection",
        &[
            ("flick.toml", CONFIG),
            (
                "src/App.fl",
                "module App exposing (main)\nmain : Unit -> Unit\nlet main () = ()\n",
            ),
            ("backend.wasm", "not a component"),
        ],
    );
    let native = flick_in(&root, &["build"]);
    assert!(native.status.success(), "{native:?}");
    let old = fs::read(root.join("dist/App.js")).expect("old output");
    fs::write(root.join("flick.toml"), pinned()).expect("select a backend");
    for command in ["build", "run", "test", "build"] {
        let selected = flick_in(&root, &[command, "--diagnostics", "json"]);
        assert_eq!(selected.status.code(), Some(1), "{selected:?}");
        let errors = String::from_utf8_lossy(&selected.stderr);
        assert!(errors.contains("FLICK-P013"), "{errors}");
        #[cfg(not(feature = "wasm-backends"))]
        assert!(
            errors.contains("built without WebAssembly backends"),
            "{errors}"
        );
        #[cfg(feature = "wasm-backends")]
        assert!(errors.contains("digest"), "{errors}");
        assert_eq!(fs::read(root.join("dist/App.js")).expect("old output"), old);
    }
}

#[cfg(feature = "wasm-backends")]
#[test]
#[ignore = "requires just wasm-backends"]
fn a_pinned_component_builds_runs_and_restores_binary_output() {
    let root = project(
        "backend_component_run",
        &[
            ("flick.toml", CONFIG),
            (
                "src/App.fl",
                "module App exposing (main)\nmain : Unit -> Unit\nlet main () = ()\n",
            ),
        ],
    );
    let component = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../target/wasm32-wasip2/release/flick_test_backend.wasm");
    let bytes = fs::read(component).expect("just wasm-backends builds the fixture");
    fs::write(root.join("backend.wasm"), &bytes).expect("component");
    let config = pinned().replace(&"a".repeat(64), &flick_backend::sha256(&bytes));
    fs::write(root.join("flick.toml"), config).expect("pin");
    for profile in ["debug", "release"] {
        for _ in 0..2 {
            let build = flick_in(&root, &["build", "--profile", profile, "--offline"]);
            assert!(build.status.success(), "{build:?}");
            assert_eq!(
                fs::read(root.join("dist/data.bin")).expect("binary"),
                [0, 255, 128]
            );
            assert_eq!(
                fs::read_to_string(root.join("dist/App.js")).expect("source"),
                "export const main = (_) => undefined;\n"
            );
            assert!(
                root.join("dist/invoke-main.mjs").is_file(),
                "runner chosen by the backend"
            );
            assert!(!root.join("dist/flick-main.js").exists());
            fs::remove_dir_all(root.join("dist")).expect("remove outputs");
        }
        let run = flick_in(&root, &["run", "--profile", profile, "--offline"]);
        assert!(run.status.success(), "{run:?}");
        assert!(run.stdout.is_empty(), "pure Unit main prints nothing");
    }
    fs::write(root.join("backend.wasm"), "changed").expect("change component bytes");
    let invalidated = flick_in(&root, &["build", "--offline"]);
    assert_eq!(invalidated.status.code(), Some(1), "{invalidated:?}");
    assert!(String::from_utf8_lossy(&invalidated.stderr).contains("digest"));
}

#[cfg(feature = "wasm-backends")]
#[test]
#[ignore = "requires just wasm-backends"]
fn a_component_test_launch_executes_assertions_and_preserves_reporter_options() {
    let root = project(
        "backend_component_tests",
        &[
            ("flick.toml", CONFIG),
            (
                "src/App.fl",
                "module App exposing (main)\nmain : Unit -> Unit\nlet main () = ()\n",
            ),
            (
                "test/Suite.fl",
                "module Suite exposing (tests)\n\nimport Test\ntests : List Test.Test\nlet tests = [Test.test \"pass\" (fun () -> Test.Pass), Test.test \"failure\" (fun () -> Test.Failed \"expected failure\")]\n",
            ),
        ],
    );
    let component = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../target/wasm32-wasip2/release/flick_test_backend.wasm");
    let bytes = fs::read(component).expect("fixture");
    fs::write(root.join("backend.wasm"), &bytes).expect("component");
    fs::write(
        root.join("flick.toml"),
        pinned().replace(&"a".repeat(64), &flick_backend::sha256(&bytes)),
    )
    .expect("pin");
    for profile in ["debug", "release"] {
        for _ in 0..2 {
            let result = flick_in(
                &root,
                &[
                    "test",
                    "--profile",
                    profile,
                    "--reporter",
                    "json",
                    "--seed",
                    "7",
                    "--jobs",
                    "2",
                    "--offline",
                ],
            );
            assert_eq!(result.status.code(), Some(1), "{result:?}");
            let json: serde_json::Value =
                serde_json::from_slice(&result.stdout).expect("real test report");
            assert_eq!(json["seed"], 7);
            let tests = json["tests"].as_array().expect("test results");
            assert_eq!(tests.len(), 2, "{json}");
            assert_eq!(tests[0]["status"], "passed", "{json}");
            assert_eq!(tests[1]["status"], "failed", "{json}");
            assert!(
                result
                    .stdout
                    .windows(b"expected failure".len())
                    .any(|s| s == b"expected failure")
            );
            assert!(root.join(".flick/test/invoke-tests.mjs").is_file());
            assert!(
                !root.join(".flick/test/test.js").exists(),
                "host must use the component launch"
            );
            fs::remove_dir_all(root.join(".flick/test")).expect("remove outputs");
        }
        let filtered = flick_in(
            &root,
            &[
                "test",
                "--profile",
                profile,
                "--filter",
                "pass",
                "--reporter",
                "json",
                "--offline",
            ],
        );
        assert!(filtered.status.success(), "{filtered:?}");
    }
}

#[cfg(feature = "wasm-backends")]
#[test]
#[ignore = "requires just wasm-backends"]
fn component_preflight_refusals_preserve_spans_and_existing_output() {
    let root = project(
        "backend_component_refusals",
        &[
            ("flick.toml", CONFIG),
            (
                "src/App.fl",
                "module App exposing (main)\nmain : Unit -> Unit\nlet main () = ()\n",
            ),
        ],
    );
    let component = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../target/wasm32-wasip2/release/flick_test_backend.wasm");
    let bytes = fs::read(component).expect("fixture");
    fs::write(root.join("backend.wasm"), &bytes).expect("component");
    let config = pinned().replace(&"a".repeat(64), &flick_backend::sha256(&bytes));
    fs::write(root.join("flick.toml"), &config).expect("pin");
    let build = flick_in(&root, &["build"]);
    assert!(build.status.success(), "{build:?}");
    let old = fs::read(root.join("dist/App.js")).expect("previous output");
    let source = "module App exposing (main)\n// π preserves UTF-8 byte offsets\nmain : Unit -> Unit\nlet main unit = unit\n";
    fs::write(root.join("src/App.fl"), source).expect("unsupported identity function");
    let rejected = flick_in(&root, &["build", "--diagnostics", "json"]);
    assert_eq!(rejected.status.code(), Some(1), "{rejected:?}");
    let diagnostics: Vec<serde_json::Value> = String::from_utf8(rejected.stderr)
        .expect("UTF-8")
        .lines()
        .map(|l| serde_json::from_str(l).expect("diagnostic"))
        .collect();
    let diagnostic = diagnostics
        .iter()
        .find(|d| d["code"] == "FLICK-P012")
        .expect("backend unsupported diagnostic");
    assert_eq!(diagnostic["path"], "src/App.fl");
    let start =
        usize::try_from(diagnostic["range"]["start"].as_u64().expect("start")).expect("start fits");
    let end = usize::try_from(diagnostic["range"]["end"].as_u64().expect("end")).expect("end fits");
    assert_eq!(&source[start..end], "let main unit = unit");
    assert!(
        diagnostic["message"]
            .as_str()
            .expect("message")
            .contains("test/literal@1.0.0#")
    );
    assert_eq!(
        fs::read(root.join("dist/App.js")).expect("previous output"),
        old
    );
    fs::write(
        root.join("src/App.fl"),
        "module App exposing (main)\nmain : Unit -> Unit\nlet main () = ()\n",
    )
    .expect("supported main");
    for (invalid, expected_code, expected_exit) in [
        (config.replace("1.0.0", "1.0.1"), "FLICK-P013", 1),
        (
            config.replace(
                "[build.backend]",
                "[build]\nenvironment = \"js/browser\"\n[build.backend]",
            ),
            "FLICK-P065",
            2,
        ),
    ] {
        fs::write(root.join("flick.toml"), invalid).expect("incompatible target");
        let rejected = flick_in(&root, &["build", "--diagnostics", "json"]);
        assert_eq!(rejected.status.code(), Some(expected_exit), "{rejected:?}");
        assert!(
            String::from_utf8_lossy(&rejected.stderr).contains(expected_code),
            "expected {expected_code}: {}",
            String::from_utf8_lossy(&rejected.stderr)
        );
        assert_eq!(
            fs::read(root.join("dist/App.js")).expect("previous output"),
            old
        );
    }
}

#[test]
fn the_selected_backend_rejects_an_unsupported_environment() {
    let root = project(
        "backend_selected_environment",
        &[
            ("flick.toml", CONFIG),
            (
                "src/App.fl",
                "module App exposing (main)\nmain : Unit -> Unit\nlet main () = ()\n",
            ),
        ],
    );
    fs::write(
        root.join("flick.toml"),
        format!("{CONFIG}\n[build]\nenvironment = \"js/node\"\n"),
    )
    .expect("node");
    let node = flick_in(&root, &["build"]);
    assert!(node.status.success(), "{node:?}");
    let old = fs::read(root.join("dist/App.js")).expect("node output");
    fs::write(
        root.join("flick.toml"),
        format!("{CONFIG}\n[build]\nenvironment = \"js/unsupported\"\n"),
    )
    .expect("unsupported platform");
    let unsupported = flick_in(&root, &["build", "--diagnostics", "json"]);
    assert_eq!(unsupported.status.code(), Some(2), "{unsupported:?}");
    let errors = String::from_utf8_lossy(&unsupported.stderr);
    assert!(
        errors.contains("FLICK-P065")
            && errors.contains("unsupported environment")
            && errors.contains("js/unsupported"),
        "{errors}"
    );
    assert_eq!(
        fs::read(root.join("dist/App.js")).expect("node output"),
        old
    );
}

#[cfg(feature = "wasm-backends")]
#[test]
#[ignore = "requires just wasm-backends"]
fn component_devtools_is_refused_before_building_a_generation() {
    let root = project(
        "backend_component_devtools",
        &[
            ("flick.toml", CONFIG),
            (
                "src/App.fl",
                "module App exposing (main)\nmain : Unit -> Unit\nlet main () = ()\n",
            ),
        ],
    );
    let component = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../target/wasm32-wasip2/release/flick_test_backend.wasm");
    let bytes = fs::read(component).expect("component fixture");
    fs::write(root.join("backend.wasm"), &bytes).expect("component");
    fs::write(
        root.join("flick.toml"),
        pinned().replace(&"a".repeat(64), &flick_backend::sha256(&bytes)),
    )
    .expect("pin");
    let result = flick_in(&root, &["run", "--devtools", "http://127.0.0.1:4319"]);
    assert_eq!(result.status.code(), Some(2), "{result:?}");
    let errors = String::from_utf8_lossy(&result.stderr);
    assert!(
        errors.contains("FLICK-P058") && errors.contains("--devtools"),
        "{errors}"
    );
    assert!(
        !root.join(".flick/run").exists(),
        "refuse before reserving a generation"
    );
}

#[cfg(feature = "wasm-backends")]
#[test]
#[ignore = "requires just wasm-backends"]
fn component_launch_policy_rejects_unapproved_args_and_env() {
    let component = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../target/wasm32-wasip2/release/flick_test_backend.wasm");
    let bytes = fs::read(component).expect("component fixture");
    let digest = flick_backend::sha256(&bytes);
    for case in ["bad-launch-arg", "bad-launch-env"] {
        let root = project(
            &format!("backend_launch_policy_{case}"),
            &[
                (
                    "flick.toml",
                    &format!(
                        "{}\n[target.literal]\ncase = \"{case}\"\n",
                        pinned().replace(&"a".repeat(64), &digest)
                    ),
                ),
                (
                    "src/App.fl",
                    "module App exposing (main)\nmain : Unit -> Unit\nlet main () = ()\n",
                ),
            ],
        );
        fs::write(root.join("backend.wasm"), &bytes).expect("component");
        let built = flick_in(&root, &["build", "--offline", "--diagnostics", "json"]);
        assert_eq!(built.status.code(), Some(1), "{case}: {built:?}");
        let errors = String::from_utf8_lossy(&built.stderr);
        assert!(errors.contains("FLICK-P013"), "{case}: {errors}");
        assert!(!root.join("dist").exists(), "{case}: published nothing");
    }
}

#[cfg(feature = "wasm-backends")]
#[test]
#[ignore = "requires just js-component"]
fn official_js_component_builds_runs_and_tests_with_independent_results() {
    let root = project(
        "official_js_component",
        &[
            ("flick.toml", CONFIG),
            (
                "src/App.fl",
                "module App exposing (main)\n\nimport Host\nimport Platform\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line (show (20 + 22))\n",
            ),
            (
                "test/Suite.fl",
                "module Suite exposing (tests)\n\nimport Test\ntests : List Test.Test\nlet tests = [Test.test \"arithmetic\" (fun () -> Test.equal 42 (20 + 22)), Test.test \"expected failure\" (fun () -> Test.Failed \"independent error\")]\n",
            ),
        ],
    );
    let component = Path::new(env!("CARGO_MANIFEST_DIR")).join("../target/backends/js.wasm");
    let bytes = fs::read(component).expect("official component");
    fs::write(root.join("backend.wasm"), &bytes).expect("component");
    let config = pinned()
        .replace("test/literal", "flick/js")
        .replace("1.0.0", "0.5.0")
        .replace(&"a".repeat(64), &flick_backend::sha256(&bytes));
    fs::write(root.join("flick.toml"), config).expect("pin");
    for profile in ["debug", "release"] {
        let built = flick_in(&root, &["build", "--profile", profile, "--offline"]);
        assert!(built.status.success(), "{built:?}");
        assert!(
            root.join("dist/.flick-backend.cbor").is_file(),
            "the common component driver owns the launch"
        );
        assert!(root.join("dist/App.js.map").is_file());
        assert!(root.join("dist/App__own.iface").is_file());
        for _ in 0..2 {
            let run = flick_in(&root, &["run", "--profile", profile, "--offline"]);
            assert!(run.status.success(), "{run:?}");
            assert_eq!(String::from_utf8(run.stdout).expect("UTF-8"), "42\n");
        }
        let tested = flick_in(
            &root,
            &[
                "test",
                "--profile",
                profile,
                "--reporter",
                "json",
                "--offline",
            ],
        );
        assert_eq!(tested.status.code(), Some(1), "{tested:?}");
        let report: serde_json::Value =
            serde_json::from_slice(&tested.stdout).expect("test report");
        let tests = report["tests"].as_array().expect("tests");
        assert_eq!(tests.len(), 2, "{report}");
        assert_eq!(tests[0]["status"], "passed", "{report}");
        assert_eq!(tests[1]["status"], "failed", "{report}");
    }
}
