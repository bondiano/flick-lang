//! End-to-end tests for `flick migrate explicit-std`: dry-run preview,
//! `--write` 2-pass manifest + lockfile + import migration, VM build/run,
//! `flick install --locked --offline`, strict idempotency, Prelude-only
//! projects, `prelude = false` with `MOVED_NAMES`, preserved path overrides,
//! multi-package plugin blocks, and workspaces.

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

const LEGACY_MANIFEST: &str = "\
schema-version = 1

[project]
kind = \"app\"
entry = \"App.Main\"
source-dir = \"src\"
test-dir = \"test\"
proof-dir = \"proofs\"

[build]
target = \"vm\"
";

const LEGACY_MAIN: &str = "\
module App.Main exposing (main)

import App.Helper exposing (describe)

main : Unit ->{Host.Console} Unit
let main () =
  let xs = List.map (* 2) [1, 2, 3]
  Platform.stdout_line (describe (identity xs))
";

const LEGACY_HELPER: &str = "\
module App.Helper exposing (describe)

describe : List Int -> String
let describe xs =
  let counts = HashMap.insert \"n\" (List.length xs) HashMap.empty
  let label = if Duration.is_zero Duration.zero then \"ok\" else \"no\"
  label ++ \":\" ++ show (HashMap.lookup \"n\" counts)
";

const LEGACY_COMPANION: &str = "\
module App.Helper

suite \"helper\" {
  test \"describes\" {
    Test.expect (Duration.is_zero Duration.zero) |> Test.to.equal true
    Test.expect (describe [1, 2]) |> Test.to.equal \"ok:Some 2\"
  }
}
";

const LEGACY_TEST: &str = "\
module App.MainTest

import App.Helper exposing (describe)

suite \"main\" {
  test \"empty\" {
    Test.expect (Duration.is_zero Duration.zero) |> Test.to.equal true
    Test.expect (describe []) |> Test.to.equal \"ok:Some 0\"
  }
}
";

const LEGACY_PROOF: &str = "\
module App.HelperProof exposing (zero_is_zero)

zero_is_zero : Bool
let zero_is_zero = Duration.is_zero Duration.zero
";

fn assert_legacy_preview(dir: &Path, store: &Path, seed: &Path) {
    // Default invocation is a safe dry-run preview writing nothing.
    let preview = release_cli(dir, store, seed, &["migrate", "explicit-std", "--offline"]);
    assert_eq!(preview.status.code(), Some(0), "{}", text(&preview.stderr));
    let preview_out = text(&preview.stdout);
    assert!(preview_out.contains("std"), "{preview_out}");
    assert!(preview_out.contains("src/App/Main.fl"), "{preview_out}");
    assert!(preview_out.contains("--write"), "{preview_out}");
    assert_eq!(read(dir, "flick.toml"), LEGACY_MANIFEST);
    assert_eq!(read(dir, "src/App/Main.fl"), LEGACY_MAIN);
    assert!(
        !dir.join("flick.lock").exists(),
        "preview writes no lockfile"
    );

    // Explicit `--dry-run --json` matches preview and writes nothing.
    let dry_json = release_cli(
        dir,
        store,
        seed,
        &[
            "migrate",
            "explicit-std",
            "--dry-run",
            "--json",
            "--offline",
        ],
    );
    assert_eq!(
        dry_json.status.code(),
        Some(0),
        "{}",
        text(&dry_json.stderr)
    );
    let report: serde_json::Value = serde_json::from_slice(&dry_json.stdout).expect("json");
    assert_eq!(report["dry_run"], true);
    assert_eq!(
        report["manifest"]["added"],
        serde_json::json!([{ "package": "std", "version": DEFAULT_STD_VERSION }])
    );
    assert_eq!(report["manifest"]["written"], false);
    assert_eq!(report["lockfile"]["updated"], false);
    assert_eq!(report["written"], serde_json::json!([]));
    assert_eq!(report["ambiguities"], serde_json::json!([]));
    assert_eq!(read(dir, "flick.toml"), LEGACY_MANIFEST);
    assert!(!dir.join("flick.lock").exists());
}

fn assert_legacy_second_run_idempotent(dir: &Path, store: &Path, seed: &Path) {
    let tracked = [
        "flick.toml",
        "flick.lock",
        "src/App/Main.fl",
        "src/App/Helper.fl",
        "src/App/Helper.test.fl",
        "test/App/MainTest.fl",
        "proofs/App/HelperProof.fl",
    ];
    let before: Vec<String> = tracked.iter().map(|rel| read(dir, rel)).collect();
    let second = release_cli(
        dir,
        store,
        seed,
        &["migrate", "explicit-std", "--write", "--json", "--offline"],
    );
    assert_eq!(second.status.code(), Some(0), "{}", text(&second.stderr));
    let report: serde_json::Value = serde_json::from_slice(&second.stdout).expect("json");
    assert_eq!(report["manifest"]["added"], serde_json::json!([]));
    assert_eq!(report["manifest"]["written"], false);
    assert_eq!(report["lockfile"]["updated"], false);
    assert_eq!(report["files"], serde_json::json!([]));
    assert_eq!(report["written"], serde_json::json!([]));
    assert_eq!(report["ambiguities"], serde_json::json!([]));
    for (rel, prev) in tracked.iter().zip(before) {
        assert_eq!(read(dir, rel), prev, "{rel} changed on second run");
    }
}

#[test]
fn legacy_project_migrates_end_to_end_and_is_strictly_idempotent() {
    let (seed, store) = seed_all("migrate-explicit-std-e2e");
    let dir = project(
        "migrate_explicit_std_e2e_app",
        &[
            ("flick.toml", LEGACY_MANIFEST),
            ("src/App/Main.fl", LEGACY_MAIN),
            ("src/App/Helper.fl", LEGACY_HELPER),
            ("src/App/Helper.test.fl", LEGACY_COMPANION),
            ("test/App/MainTest.fl", LEGACY_TEST),
            ("proofs/App/HelperProof.fl", LEGACY_PROOF),
        ],
    );

    // Before migration, `flick check --offline` fails with FLICK-R021.
    let before = release_cli(&dir, &store, &seed, &["check", "--offline"]);
    assert_eq!(before.status.code(), Some(1), "{}", text(&before.stderr));
    assert!(
        text(&before.stderr).contains("FLICK-R021"),
        "{}",
        text(&before.stderr)
    );

    assert_legacy_preview(&dir, &store, &seed);

    // `--write` adds minimal `std`, updates `flick.lock`, and inserts missing imports.
    let write = release_cli(
        &dir,
        &store,
        &seed,
        &["migrate", "explicit-std", "--write", "--offline"],
    );
    assert_eq!(write.status.code(), Some(0), "{}", text(&write.stderr));
    let manifest_after = read(&dir, "flick.toml");
    assert!(
        manifest_after.contains(&format!("std = \"{DEFAULT_STD_VERSION}\"")),
        "{manifest_after}"
    );
    for unused in ["http =", "ui =", "cli =", "rpc =", "stream =", "process ="] {
        assert!(!manifest_after.contains(unused), "{manifest_after}");
    }
    assert!(dir.join("flick.lock").is_file(), "lockfile created");
    assert!(read(&dir, "flick.lock").contains("name = \"std\""));

    let main_after = read(&dir, "src/App/Main.fl");
    assert!(main_after.contains("import Host\n"), "{main_after}");
    assert!(main_after.contains("import Platform\n"), "{main_after}");
    assert!(read(&dir, "src/App/Helper.fl").contains("import Duration\nimport HashMap\n"));
    assert!(read(&dir, "src/App/Helper.test.fl").contains("import Duration\n"));
    assert!(read(&dir, "test/App/MainTest.fl").contains("import Duration\n"));
    assert!(read(&dir, "proofs/App/HelperProof.fl").contains("import Duration\n"));

    // Migrated project checks, installs locked offline, builds, and runs on VM.
    let checked = release_cli(&dir, &store, &seed, &["check", "--offline"]);
    assert_eq!(checked.status.code(), Some(0), "{}", text(&checked.stderr));
    let locked = release_cli(&dir, &store, &seed, &["install", "--locked", "--offline"]);
    assert_eq!(locked.status.code(), Some(0), "{}", text(&locked.stderr));
    let built = release_cli(
        &dir,
        &store,
        &seed,
        &["build", "--offline", "--target", "vm"],
    );
    assert_eq!(built.status.code(), Some(0), "{}", text(&built.stderr));
    let ran = release_cli(&dir, &store, &seed, &["run", "--offline", "--target", "vm"]);
    assert_eq!(ran.status.code(), Some(0), "{}", text(&ran.stderr));
    assert_eq!(text(&ran.stdout), "ok:Some 3\n");

    assert_legacy_second_run_idempotent(&dir, &store, &seed);
}

#[test]
fn prelude_only_project_is_unchanged_without_adding_std() {
    let store = project("migrate_prelude_only_store", &[]);
    let empty_seed = project("migrate_prelude_only_seed", &[]);
    let manifest = "schema-version = 1\n\n[project]\nkind = \"lib\"\nsource-dir = \"src\"\n\n[build]\ntarget = \"vm\"\n";
    let list_mod =
        "module List exposing (singleton)\n\nsingleton : a -> List a\nlet singleton x = [x]\n";
    let lib_mod = "module Lib.Pure exposing (wrap)\n\nimport List\n\nwrap : Int -> List Int\nlet wrap n = List.singleton (n + 1)\n";
    let dir = project(
        "migrate_prelude_only_proj",
        &[
            ("flick.toml", manifest),
            ("src/List.fl", list_mod),
            ("src/Lib/Pure.fl", lib_mod),
        ],
    );

    let out = release_cli(
        &dir,
        &store,
        &empty_seed,
        &["migrate", "explicit-std", "--write", "--json", "--offline"],
    );
    assert_eq!(out.status.code(), Some(0), "{}", text(&out.stderr));
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).expect("json");
    assert_eq!(report["manifest"]["added"], serde_json::json!([]));
    assert_eq!(report["manifest"]["written"], false);
    assert_eq!(report["files"], serde_json::json!([]));
    assert_eq!(report["ambiguities"], serde_json::json!([]));
    assert_eq!(read(&dir, "flick.toml"), manifest);
    assert!(!dir.join("flick.lock").exists());

    let checked = release_cli(&dir, &store, &empty_seed, &["check", "--offline"]);
    assert_eq!(checked.status.code(), Some(0), "{}", text(&checked.stderr));
}

#[test]
fn multi_package_cli_block_converges_and_adds_only_direct_dependencies() {
    let (seed, store) = seed_all("migrate-explicit-std-cli");
    let manifest = "\
schema-version = 1

[project]
kind = \"app\"
entry = \"App.Main\"
source-dir = \"src\"

[build]
target = \"vm\"
";
    let main = "\
module App.Main exposing (main)

command : Cli.Command {Host.Console} none
let command = cli \"demo\" {
  description \"Demo\"
  arg name : String = \"world\"
  handle fun { name } -> Platform.stdout_line name
}

main : Unit ->{Host.Arguments, Host.Console, Host.Environment, Async; AppError} Unit
let main () =
  try Cli.run_version \"0.1.0\" command (Platform.args ()) with
  | Cli.CliError msg -> App.fail msg
";
    let helper = "\
module App.CliHelper exposing (run_cmd)

run_cmd :
  Cli.Command {Host.Console} none -> List String ->{Host.Environment, Host.Console, Async; Cli.CliError} Unit
let run_cmd cmd argv = Cli.run_version \"0.1.0\" cmd argv
";
    let dir = project(
        "migrate_explicit_std_cli_app",
        &[
            ("flick.toml", manifest),
            ("src/App/Main.fl", main),
            ("src/App/CliHelper.fl", helper),
        ],
    );

    let out = release_cli(
        &dir,
        &store,
        &seed,
        &["migrate", "explicit-std", "--write", "--offline"],
    );
    assert_eq!(out.status.code(), Some(0), "{}", text(&out.stderr));
    let manifest_after = read(&dir, "flick.toml");
    assert!(
        manifest_after.contains(&format!("std = \"{DEFAULT_STD_VERSION}\"")),
        "{manifest_after}"
    );
    assert!(
        manifest_after.contains(&format!("cli = \"{DEFAULT_STD_VERSION}\"")),
        "{manifest_after}"
    );
    assert!(!manifest_after.contains("http ="), "{manifest_after}");

    let main_after = read(&dir, "src/App/Main.fl");
    for imp in ["import App", "import Host", "import Platform"] {
        assert!(
            main_after.contains(imp),
            "missing `{imp}` in:\n{main_after}"
        );
    }
    let helper_after = read(&dir, "src/App/CliHelper.fl");
    assert!(
        helper_after.contains("import Cli\nimport Host\n"),
        "missing `import Cli` / `import Host` in:\n{helper_after}"
    );

    let checked = release_cli(&dir, &store, &seed, &["check", "--offline"]);
    assert_eq!(checked.status.code(), Some(0), "{}", text(&checked.stderr));

    let again = release_cli(
        &dir,
        &store,
        &seed,
        &["migrate", "explicit-std", "--write", "--json", "--offline"],
    );
    assert_eq!(again.status.code(), Some(0), "{}", text(&again.stderr));
    let report: serde_json::Value = serde_json::from_slice(&again.stdout).expect("json");
    assert_eq!(report["manifest"]["added"], serde_json::json!([]));
    assert_eq!(report["files"], serde_json::json!([]));
}

#[test]
fn preserves_std_prelude_false_and_inserts_std_base_moved_names() {
    let (seed, store) = seed_all("migrate-explicit-std-no-prelude");
    let manifest = format!(
        "\
schema-version = 1

[project]
kind = \"lib\"
source-dir = \"src\"

[dependencies]
std = {{ version = \"{DEFAULT_STD_VERSION}\", prelude = false }}

[build]
target = \"vm\"
"
    );
    let source = "\
module Lib.Explicit exposing (keep, fail_timeout)

keep : List Int -> List Int
let keep xs = List.map identity xs

fail_timeout : Unit ->{; TimeoutError} Unit
let fail_timeout () = Fail.fail TimeoutError
";
    let dir = project(
        "migrate_explicit_std_no_prelude_lib",
        &[("flick.toml", &manifest), ("src/Lib/Explicit.fl", source)],
    );

    let out = release_cli(
        &dir,
        &store,
        &seed,
        &["migrate", "explicit-std", "--write", "--offline"],
    );
    assert_eq!(out.status.code(), Some(0), "{}", text(&out.stderr));
    // Existing `prelude = false` declaration is preserved verbatim.
    assert_eq!(read(&dir, "flick.toml"), manifest);

    let after = read(&dir, "src/Lib/Explicit.fl");
    assert!(after.contains("import List\n"), "{after}");
    assert!(
        after.contains("import Std.Base exposing (TimeoutError(..), identity)\n"),
        "{after}"
    );

    let checked = release_cli(&dir, &store, &seed, &["check", "--offline"]);
    assert_eq!(checked.status.code(), Some(0), "{}", text(&checked.stderr));

    let second = release_cli(
        &dir,
        &store,
        &seed,
        &["migrate", "explicit-std", "--write", "--json", "--offline"],
    );
    assert_eq!(second.status.code(), Some(0), "{}", text(&second.stderr));
    let report: serde_json::Value = serde_json::from_slice(&second.stdout).expect("json");
    assert_eq!(report["files"], serde_json::json!([]));
}

#[test]
fn preserves_existing_trusted_path_dependency() {
    let std_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/std");
    let std_path = std_dir.to_string_lossy().replace('\\', "/");
    let manifest = format!(
        "\
schema-version = 1

[project]
kind = \"lib\"
source-dir = \"src\"

[dependencies]
std = {{ path = \"{std_path}\" }}

[build]
target = \"vm\"
"
    );
    let source = "\
module Lib.Time exposing (empty_dur)

empty_dur : Bool
let empty_dur = Duration.is_zero Duration.zero
";
    let dir = project(
        "migrate_explicit_std_path_dep",
        &[("flick.toml", &manifest), ("src/Lib/Time.fl", source)],
    );

    let out = flick_in(&dir, &["migrate", "explicit-std", "--write", "--offline"]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out.stderr));
    assert_eq!(read(&dir, "flick.toml"), manifest);
    assert!(read(&dir, "src/Lib/Time.fl").contains("import Duration\n"));

    let checked = flick_in(&dir, &["check", "--offline"]);
    assert_eq!(checked.status.code(), Some(0), "{}", text(&checked.stderr));
}

#[test]
fn workspace_migrates_each_member_independently() {
    let (seed, store) = seed_all("migrate-explicit-std-ws");
    let ws_manifest = "schema-version = 1\n\n[workspace]\nmembers = [\"pure-lib\", \"std-app\"]\n";
    let pure_manifest = "schema-version = 1\n\n[project]\nkind = \"lib\"\nsource-dir = \"src\"\n\n[build]\ntarget = \"vm\"\n";
    let pure_src = "module Pure exposing (inc)\n\ninc : Int -> Int\nlet inc n = n + 1\n";
    let app_manifest = "schema-version = 1\n\n[project]\nkind = \"app\"\nentry = \"App.Main\"\nsource-dir = \"src\"\n\n[build]\ntarget = \"vm\"\n";
    let app_src = "module App.Main exposing (main)\n\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line (show (Duration.is_zero Duration.zero))\n";

    let dir = project(
        "migrate_explicit_std_workspace",
        &[
            ("flick.toml", ws_manifest),
            ("pure-lib/flick.toml", pure_manifest),
            ("pure-lib/src/Pure.fl", pure_src),
            ("std-app/flick.toml", app_manifest),
            ("std-app/src/App/Main.fl", app_src),
        ],
    );

    // the members have other built-in modules, whose saved order a later run
    // reads for each of them
    for _ in 0..2 {
        let out = release_cli(
            &dir,
            &store,
            &seed,
            &["migrate", "explicit-std", "--offline"],
        );
        assert_eq!(out.status.code(), Some(0), "{}", text(&out.stderr));
    }
    let out = release_cli(
        &dir,
        &store,
        &seed,
        &["migrate", "explicit-std", "--write", "--offline"],
    );
    assert_eq!(out.status.code(), Some(0), "{}", text(&out.stderr));
    assert_eq!(
        read(&dir, "pure-lib/flick.toml"),
        pure_manifest,
        "Prelude-only workspace member must not gain `std`"
    );
    assert!(
        read(&dir, "std-app/flick.toml").contains(&format!("std = \"{DEFAULT_STD_VERSION}\"")),
        "{}",
        read(&dir, "std-app/flick.toml")
    );
    assert!(dir.join("std-app/flick.lock").is_file());
    let app_after = read(&dir, "std-app/src/App/Main.fl");
    assert!(app_after.contains("import Duration\n"), "{app_after}");
    assert!(app_after.contains("import Host\n"), "{app_after}");
    assert!(app_after.contains("import Platform\n"), "{app_after}");

    let checked = release_cli(&dir, &store, &seed, &["check", "--offline"]);
    assert_eq!(checked.status.code(), Some(0), "{}", text(&checked.stderr));
}
