//! Ambiguous and error-case tests for `flick migrate explicit-std`: homonymous
//! local modules (`FLICK-R002`), qualifier shadowing (`FLICK-R010`), parse
//! errors, untrusted official-package sources (`FLICK-R016`), and conflicting
//! CLI flags.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use flick_core::DEFAULT_STD_VERSION;
use flick_core::implicit_packages::IMPLICIT_PACKAGES;

use crate::common::{build_seed_dir, flick_in, project};

fn release_cli(dir: &Path, store: &Path, seed: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(args)
        .current_dir(dir)
        .env("FLICK_NO_CHECKOUT_STD", "1")
        .env_remove("FLICK_STD_PATH")
        .env("FLICK_STORE", store)
        .env("XDG_CACHE_HOME", store.join("cache"))
        .env("FLICK_SEED_DIR", seed)
        .env_remove("NO_COLOR")
        .output()
        .expect("flick runs")
}

fn read(dir: &Path, rel: &str) -> String {
    fs::read_to_string(dir.join(rel)).expect("read file")
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

fn seed_all(label: &str) -> (PathBuf, PathBuf) {
    let seed = build_seed_dir(label, IMPLICIT_PACKAGES, DEFAULT_STD_VERSION, |_, t| t);
    let store = project(&format!("{label}-store"), &[]);
    fs::create_dir_all(&store).expect("store dir");
    (seed, store)
}

const APP_MANIFEST: &str = "\
schema-version = 1

[project]
kind = \"app\"
entry = \"App.Main\"
source-dir = \"src\"

[build]
target = \"vm\"
";

#[test]
fn homonymous_local_module_refuses_rewrite_with_actionable_diagnostic() {
    let (seed, store) = seed_all("migrate-homonym");
    let local_list = "module List exposing (only)\n\nonly : a -> List a\nlet only x = [x]\n";
    let main = "\
module App.Main exposing (main)

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line \"hi\"
";
    let dir = project(
        "migrate_homonym_local_list",
        &[
            ("flick.toml", APP_MANIFEST),
            ("src/List.fl", local_list),
            ("src/App/Main.fl", main),
        ],
    );

    let out = release_cli(
        &dir,
        &store,
        &seed,
        &["migrate", "explicit-std", "--write", "--json", "--offline"],
    );
    assert_eq!(out.status.code(), Some(1), "{}", text(&out.stderr));
    let stderr = text(&out.stderr);
    assert!(stderr.contains("FLICK-R002"), "{stderr}");
    assert!(stderr.contains("src/List.fl"), "{stderr}");
    assert!(stderr.contains("List"), "{stderr}");

    let report: serde_json::Value = serde_json::from_slice(&out.stdout).expect("json");
    assert_eq!(report["manifest"]["written"], false);
    assert_eq!(report["written"], serde_json::json!([]));
    assert_eq!(
        report["ambiguities"][0]["kind"],
        serde_json::json!("homonymous_module")
    );
    assert_eq!(read(&dir, "flick.toml"), APP_MANIFEST);
    assert_eq!(read(&dir, "src/App/Main.fl"), main);
    assert!(!dir.join("flick.lock").exists());
}

#[test]
fn qualifier_shadowing_reports_location_and_skips_unsafe_import() {
    let (seed, store) = seed_all("migrate-shadowing");
    let clock = "module App.Clock exposing (tick)\n\ntick : Int\nlet tick = 1\n";
    let type_shadow = "\
module App.TypeShadow exposing (bad)

type alias Duration = { ms : Int }

bad : Result Duration.DurationError Duration.Duration
let bad = Duration.seconds 1.0
";
    let service_shadow = "\
module App.ServiceShadow exposing (bad)

service Duration =
  now : Unit ->{} Int

bad : Result Duration.DurationError Duration.Duration
let bad = Duration.seconds 1.0
";
    let alias_shadow = "\
module App.AliasShadow exposing (bad)

import App.Clock as Duration

bad : Bool
let bad = Duration.is_zero Duration.zero
";
    let main = "\
module App.Main exposing (main)

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line \"hi\"
";
    let dir = project(
        "migrate_qualifier_shadowing",
        &[
            ("flick.toml", APP_MANIFEST),
            ("src/App/Clock.fl", clock),
            ("src/App/TypeShadow.fl", type_shadow),
            ("src/App/ServiceShadow.fl", service_shadow),
            ("src/App/AliasShadow.fl", alias_shadow),
            ("src/App/Main.fl", main),
        ],
    );

    let out = release_cli(
        &dir,
        &store,
        &seed,
        &["migrate", "explicit-std", "--write", "--json", "--offline"],
    );
    assert_eq!(out.status.code(), Some(1), "{}", text(&out.stderr));
    let stderr = text(&out.stderr);
    assert!(stderr.contains("FLICK-R010"), "{stderr}");
    assert!(stderr.contains("App/TypeShadow.fl"), "{stderr}");
    assert!(stderr.contains("App/ServiceShadow.fl"), "{stderr}");
    assert!(stderr.contains("App/AliasShadow.fl"), "{stderr}");
    assert!(
        stderr.contains("import Duration as StdDuration"),
        "{stderr}"
    );

    // None of the shadowed files received an unsafe `import Duration`.
    for file in [
        "src/App/TypeShadow.fl",
        "src/App/ServiceShadow.fl",
        "src/App/AliasShadow.fl",
    ] {
        let after = read(&dir, file);
        assert!(
            !after.contains("import Duration\n"),
            "{file} was unsafely rewritten:\n{after}"
        );
    }

    let report: serde_json::Value = serde_json::from_slice(&out.stdout).expect("json");
    let amb = report["ambiguities"].as_array().expect("ambiguities");
    assert_eq!(amb.len(), 3, "{amb:?}");
    for item in amb {
        assert_eq!(item["kind"], "qualifier_shadowing");
        assert_eq!(item["name"], "Duration");
    }
}

#[test]
fn parse_error_refuses_partial_rewrite() {
    let (seed, store) = seed_all("migrate-parse-error");
    let broken = "module App.Broken\n\nlet oops = (\n";
    let main = "\
module App.Main exposing (main)

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line \"hi\"
";
    let dir = project(
        "migrate_parse_error_app",
        &[
            ("flick.toml", APP_MANIFEST),
            ("src/App/Broken.fl", broken),
            ("src/App/Main.fl", main),
        ],
    );

    let out = release_cli(
        &dir,
        &store,
        &seed,
        &["migrate", "explicit-std", "--write", "--offline"],
    );
    assert_eq!(out.status.code(), Some(1), "{}", text(&out.stderr));
    assert!(
        text(&out.stderr).contains("FLICK-S"),
        "{}",
        text(&out.stderr)
    );
    assert_eq!(read(&dir, "flick.toml"), APP_MANIFEST);
    assert_eq!(read(&dir, "src/App/Main.fl"), main);
    assert_eq!(read(&dir, "src/App/Broken.fl"), broken);
    assert!(!dir.join("flick.lock").exists());
}

#[test]
fn untrusted_official_package_source_refuses_rewrite() {
    let dir = project(
        "migrate_untrusted_std",
        &[
            (
                "fake-std/flick.toml",
                "schema-version = 1\n\n[package]\nname = \"std\"\nversion = \"0.3.0\"\n\n[project]\nkind = \"lib\"\nsource-dir = \"src\"\n",
            ),
            ("fake-std/src/modules.txt", "Fake\n"),
            (
                "fake-std/src/Fake.fl",
                "module Fake exposing (x)\n\nx : Int\nlet x = 1\n",
            ),
            (
                "app/flick.toml",
                "schema-version = 1\n\n[project]\nkind = \"lib\"\nsource-dir = \"src\"\n\n[dependencies]\nstd = { path = \"../fake-std\" }\n\n[build]\ntarget = \"vm\"\n",
            ),
            (
                "app/src/Lib.fl",
                "module Lib exposing (n)\n\nn : Int\nlet n = 1\n",
            ),
        ],
    );
    let app = dir.join("app");
    let before = read(&app, "flick.toml");
    let out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["migrate", "explicit-std", "--write", "--offline"])
        .current_dir(&app)
        .env("FLICK_STD_PATH", "")
        .env_remove("NO_COLOR")
        .output()
        .expect("flick runs");
    assert_eq!(out.status.code(), Some(1), "{}", text(&out.stderr));
    assert!(
        text(&out.stderr).contains("FLICK-R016"),
        "{}",
        text(&out.stderr)
    );
    assert_eq!(read(&app, "flick.toml"), before);
}

#[test]
fn write_and_dry_run_flags_conflict() {
    let dir = project(
        "migrate_flag_conflict",
        &[
            ("flick.toml", APP_MANIFEST),
            ("src/App/Main.fl", "module App.Main\n"),
        ],
    );
    let out = flick_in(&dir, &["migrate", "explicit-std", "--write", "--dry-run"]);
    assert_eq!(out.status.code(), Some(2), "{out:?}");
}
