//! End-to-end tests for `flick build --target go --sources-only` (and
//! `[target.go] sources-only = true`) on libraries, apps, and standalone files.

use std::fs;
use std::path::Path;
use std::process::Command;

use flick_core::build::go::executable;

use super::CONFIG;
use super::common::{flick_in, project};

const MAIN: &str = "module App exposing (main)\n\nimport Host\nimport Platform\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line (show (20 + 22))\n";

#[test]
#[ignore = "requires Go"]
#[allow(clippy::too_many_lines)]
fn official_go_sources_only_emits_compilable_library_and_app_sources() {
    let std_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/std");
    let flick_no_path = |cwd: &Path, args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_flick"))
            .args(args)
            .current_dir(cwd)
            .env("FLICK_STD_PATH", &std_dir)
            .env("PATH", "")
            .output()
            .expect("flick executes")
    };
    let run_go = |cwd: &Path, args: &[&str]| {
        let out = Command::new("go")
            .args(args)
            .current_dir(cwd)
            .env("GOTOOLCHAIN", "local")
            .output()
            .expect("go executes");
        assert!(
            out.status.success(),
            "go {args:?} in {} failed:\nstdout: {}\nstderr: {}",
            cwd.display(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
        out
    };

    // 1. Library project (`kind = "lib"`, no `main`, no `[tools]`): builds Go sources
    //    without `go` on PATH in both debug and release, passes `go vet`, and runs via `go test`.
    let lib_toml = concat!(
        "schema-version = 1\n[project]\nkind = \"lib\"\n",
        crate::std_without_prelude!(),
        "[build]\ntarget = \"go\"\n[target.go]\nsources-only = true\n"
    );
    let helper_fl = "\
module Lib.Helper exposing (offset, bump)

offset : Int
let offset = 2

bump : Int -> Int
let bump n = n + offset
";
    let math_fl = "\
module Lib.Math exposing (score, id_val)

import Lib.Helper as Helper

id_val : a -> a
let id_val x = x

score : Int -> Int -> Int
let score a b = Helper.bump (id_val (a + b))
";
    let test_fl = "\
module Lib.MathTest exposing (tests)

import Lib.Math exposing (score)
import Test

tests : List Test.Test
let tests = [Test.test \"score\" (fun () -> Test.equal 42 (score 20 20))]
";
    let lib_root = project(
        "official_go_sources_only_lib",
        &[
            ("flick.toml", lib_toml),
            ("src/Lib/Helper.fl", helper_fl),
            ("src/Lib/Math.fl", math_fl),
            ("test/Lib/MathTest.fl", test_fl),
        ],
    );
    for profile in ["debug", "release"] {
        let built = flick_no_path(&lib_root, &["build", "--profile", profile, "--offline"]);
        assert!(built.status.success(), "lib {profile}: {built:?}");
        let go_lib = lib_root.join("dist/go/lib");
        assert!(go_lib.join("go.mod").is_file());
        assert!(go_lib.join("init.go").is_file());
        assert!(go_lib.join("m_Lib_Helper.go").is_file());
        assert!(go_lib.join("m_Lib_Math.go").is_file());
        assert!(go_lib.join("flickrt").is_dir());
        assert!(!go_lib.join("main.go").exists());
        assert!(!lib_root.join("dist").join(executable("main")).exists());
        assert!(!lib_root.join("dist").join(executable("lib")).exists());

        run_go(&go_lib, &["vet", "./..."]);

        let test_file = go_lib.join("sources_only_caller_test.go");
        fs::write(
            &test_file,
            "package main\n\nimport (\n\t\"testing\"\n\t\"flick.app/flickrt\"\n)\n\nfunc TestLibScore(t *testing.T) {\n\tflickInit()\n\tvar fb *flickrt.Fiber\n\tif got := F_Lib_Math__score(fb, 20, 20); got != 42 {\n\t\tt.Fatalf(\"expected 42, got %d\", got)\n\t}\n}\n",
        )
        .expect("write go caller test");
        run_go(&go_lib, &["test", "./..."]);
        fs::remove_file(&test_file).expect("cleanup caller test");
    }

    // `flick test` still builds and executes the Go test binary when `[target.go] sources-only = true`.
    fs::write(
        lib_root.join("flick.toml"),
        format!("{lib_toml}[tools]\n\"flick/go\" = [\"go\"]\n"),
    )
    .expect("allow go for test");
    let tested = flick_in(&lib_root, &["test", "--offline"]);
    assert!(tested.status.success(), "lib test: {tested:?}");

    // Unsupported constructs in a library module still report FLICK-P012 at their span.
    let bad_fl = "module Lib.Bad exposing (now)\n\nnow : Unit ->{IO} Float\nforeign now from global \"Date.now\"\n";
    fs::write(lib_root.join("src/Lib/Bad.fl"), bad_fl).expect("write bad module");
    let refused = flick_no_path(&lib_root, &["build", "--offline", "--diagnostics", "json"]);
    assert_eq!(refused.status.code(), Some(1), "{refused:?}");
    let stderr = String::from_utf8_lossy(&refused.stderr);
    assert!(
        stderr.contains("FLICK-P012") && stderr.contains("src/Lib/Bad.fl"),
        "{stderr}"
    );
    fs::remove_file(lib_root.join("src/Lib/Bad.fl")).expect("cleanup bad module");

    // 2. App project with `--sources-only`: emits `go/main/main.go` without `flick-main`
    //    and without `go` on PATH; manual `go build` produces a working executable, and
    //    toggling `--sources-only` invalidates cache and cleans stale executables.
    let app_no_tools = format!("{CONFIG}[build]\ntarget = \"go\"\n");
    let app_root = project(
        "official_go_sources_only_app",
        &[("flick.toml", &app_no_tools), ("src/App.fl", MAIN)],
    );
    let src_only = flick_no_path(&app_root, &["build", "--sources-only", "--offline"]);
    assert!(src_only.status.success(), "app sources-only: {src_only:?}");
    let go_main = app_root.join("dist/go/main");
    assert!(go_main.join("go.mod").is_file());
    assert!(go_main.join("main.go").is_file());
    assert!(go_main.join("m_App__own-.go").is_file());
    assert!(go_main.join("flickrt").is_dir());
    let exe_path = app_root.join("dist").join(executable("main"));
    assert!(!exe_path.exists(), "sources-only must not produce binary");

    let manual_bin = app_root.join("manual-app");
    run_go(
        &go_main,
        &["build", "-o", manual_bin.to_str().expect("utf8"), "."],
    );
    let ran = Command::new(&manual_bin)
        .output()
        .expect("manual Go binary runs");
    assert!(ran.status.success(), "{ran:?}");
    assert_eq!(String::from_utf8(ran.stdout).expect("utf8"), "42\n");

    // Allow `go`, build full binary, then switch back to `--sources-only` and confirm stale binary removal.
    fs::write(
        app_root.join("flick.toml"),
        format!("{app_no_tools}[tools]\n\"flick/go\" = [\"go\"]\n"),
    )
    .expect("allow go");
    let full = flick_in(&app_root, &["build", "--offline"]);
    assert!(full.status.success(), "app full build: {full:?}");
    assert!(exe_path.is_file(), "full build produces binary");

    let back_to_sources = flick_in(&app_root, &["build", "--sources-only", "--offline"]);
    assert!(
        back_to_sources.status.success(),
        "back to sources-only: {back_to_sources:?}"
    );
    assert!(
        !exe_path.exists(),
        "switching to --sources-only must remove stale binary"
    );
    assert!(go_main.join("main.go").is_file());

    // 3. Standalone `.fl` file without `main`: builds Go sources under `go/lib/`.
    let standalone = project(
        "official_go_sources_only_standalone",
        &[(
            "Standalone.fl",
            "module Standalone exposing (inc)\n\ninc : Int -> Int\nlet inc x = x + 1\n",
        )],
    );
    let standalone_out = flick_no_path(
        &standalone,
        &[
            "build",
            "--target",
            "go",
            "--sources-only",
            "--offline",
            "Standalone.fl",
        ],
    );
    assert!(
        standalone_out.status.success(),
        "standalone: {standalone_out:?}"
    );
    let standalone_go = standalone.join("dist/go/lib");
    assert!(standalone_go.join("go.mod").is_file());
    assert!(standalone_go.join("init.go").is_file());
    assert!(standalone_go.join("m_Standalone.go").is_file());
    run_go(&standalone_go, &["vet", "./..."]);
}
