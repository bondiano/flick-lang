//! Dependency-graph, hash-verification, and sandbox enforcement tests for
//! `flick-vm` and `flick build --target vm --exe` executables.

use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;
use std::{env, fs};

use flick_vm::image::{compiler_hash, format_hash, memory_ir_hash};
use flick_vm::quickbin::{QUICKBIN_TRAILER_BYTES, build_runtime_stamp_with_hashes};

use super::{
    copy_executable, empty_dir, ensure_flick_vm_bin, exe_name, flick_no_path, run_clean_env,
    stderr, stdout, write_executable,
};
use crate::common::{APP, project};

#[test]
fn runtime_binary_excludes_compiler_and_backends_and_has_budget() {
    let cargo = env::var("CARGO").unwrap_or_else(|_| "cargo".to_owned());
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR")).join("../Cargo.toml");
    let tree = Command::new(&cargo)
        .args(["tree", "--manifest-path"])
        .arg(&manifest)
        .args([
            "-p", "flick-vm", "-e", "normal", "--prefix", "none", "--format", "{p} {f}",
        ])
        .output()
        .expect("cargo tree -p flick-vm");
    assert!(tree.status.success(), "{}", stderr(&tree));
    let lines = stdout(&tree);
    let crates: BTreeSet<&str> = lines
        .lines()
        .filter_map(|l| l.split_whitespace().next())
        .collect();
    for forbidden in [
        "flick",
        "flick-backend",
        "flick-backend-js",
        "flick-backend-go",
        "flick-wasm",
        "reedline",
        "ureq",
        "toml",
    ] {
        assert!(
            !crates.contains(forbidden),
            "forbidden compiler/CLI/backend crate `{forbidden}` in flick-vm dependency graph:\n{lines}"
        );
    }
    for line in lines.lines() {
        if line.starts_with("flick-core ") {
            assert!(
                !line.contains("embedded-std")
                    && !line.contains("native-js")
                    && !line.contains("native-project")
                    && !line.contains("ide")
                    && !line.contains("contracts"),
                "flick-core in flick-vm must keep compiler/IDE/backend features disabled: {line}"
            );
        }
    }

    // Building flick-vm without `native-regions` omits Cranelift/Wasmtime as well.
    let minimal_tree = Command::new(&cargo)
        .args(["tree", "--manifest-path"])
        .arg(&manifest)
        .args([
            "-p",
            "flick-vm",
            "--no-default-features",
            "--features",
            "native-host,record-shapes,http,ffi",
            "-e",
            "normal",
            "--prefix",
            "none",
            "--format",
            "{p}",
        ])
        .output()
        .expect("cargo tree -p flick-vm without native-regions");
    assert!(minimal_tree.status.success(), "{}", stderr(&minimal_tree));
    let minimal_lines = stdout(&minimal_tree);
    let minimal_crates: BTreeSet<&str> = minimal_lines
        .lines()
        .filter_map(|l| l.split_whitespace().next())
        .collect();
    for jit_crate in [
        "wasmtime",
        "cranelift-codegen",
        "wasm-encoder",
        "wasmparser",
    ] {
        assert!(
            !minimal_crates.contains(jit_crate),
            "flick-vm without native-regions must exclude `{jit_crate}`:\n{minimal_lines}"
        );
    }

    let budgets_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tools/perf/budgets.json");
    let budgets: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(budgets_path).expect("read budgets.json"))
            .expect("parse budgets.json");
    let runtime_budget = budgets["vm.runtime.binary"]["budget"]
        .as_u64()
        .expect("numeric vm.runtime.binary budget");
    assert!(
        (1_000_000..=30_000_000).contains(&runtime_budget),
        "unexpected vm.runtime.binary budget: {runtime_budget}"
    );
}

fn verify_build_time_runtime_errors(
    dir: &Path,
    wrong_comp: [u8; 32],
    expected_comp: &str,
    found_comp: &str,
) {
    // `flick build --target vm --exe` rejects a `FLICK_VM_BIN` from another compiler revision naming both hashes.
    let fake_rt = dir.join("mismatched-flick-vm");
    let mut fake_rt_bytes = b"FAKE_RUNTIME_HEADER_".to_vec();
    fake_rt_bytes.extend_from_slice(&build_runtime_stamp_with_hashes(
        wrong_comp,
        memory_ir_hash(),
    ));
    fs::write(&fake_rt, &fake_rt_bytes).expect("write fake runtime");
    let mismatch_build = run_clean_env(
        Path::new(env!("CARGO_BIN_EXE_flick")),
        dir,
        &[
            "build",
            "--target",
            "vm",
            "--exe",
            "hello.fl",
            "--out-dir",
            "out-bad",
        ],
        &[
            ("FLICK_VM_BIN", &fake_rt.to_string_lossy()),
            ("FLICK_STD_PATH", env!("FLICK_STD_PATH")),
        ],
    );
    assert!(!mismatch_build.status.success());
    let build_err = stderr(&mismatch_build);
    assert!(
        build_err.contains("FLICK-P012")
            && build_err.contains(expected_comp)
            && build_err.contains(found_comp),
        "expected FLICK-P012 naming both hashes, got:\n{build_err}"
    );

    // Missing sibling `flick-vm` fails cleanly with `FLICK-P013` without searching PATH or downloading.
    let lonely_dir = empty_dir("vm_exe_lonely_flick");
    let lonely_flick = lonely_dir.join(format!("flick{}", env::consts::EXE_SUFFIX));
    copy_executable(Path::new(env!("CARGO_BIN_EXE_flick")), &lonely_flick);
    let missing_rt = run_clean_env(
        &lonely_flick,
        dir,
        &[
            "build",
            "--target",
            "vm",
            "--exe",
            "hello.fl",
            "--out-dir",
            "out-missing",
        ],
        &[("FLICK_STD_PATH", env!("FLICK_STD_PATH"))],
    );
    assert!(!missing_rt.status.success());
    assert!(
        stderr(&missing_rt).contains("FLICK-P013"),
        "expected FLICK-P013 when sibling flick-vm is absent, got:\n{}",
        stderr(&missing_rt)
    );
}

#[test]
fn mismatched_hashes_and_missing_runtime_are_refused_naming_both_hashes() {
    let dir = project(
        "vm_exe_hash_mismatch",
        &[(
            "hello.fl",
            "module Hello exposing (main)\n\nimport Host\nimport Platform\n\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line \"ok\"\n",
        )],
    );
    assert!(
        flick_no_path(
            &dir,
            &["build", "--target", "vm", "hello.fl", "--out-dir", "img"]
        )
        .status
        .success()
    );
    assert!(
        flick_no_path(
            &dir,
            &[
                "build",
                "--target",
                "vm",
                "--exe",
                "hello.fl",
                "--out-dir",
                "bin"
            ]
        )
        .status
        .success()
    );

    let expected_comp = format_hash(&compiler_hash());
    let mut wrong_comp = compiler_hash();
    wrong_comp[0] ^= 0xff;
    let found_comp = format_hash(&wrong_comp);

    // `flick-vm run` rejects an `.fvm` image from another compiler revision naming both hashes.
    let mut bad_fvm = fs::read(dir.join("img/main.fvm")).expect("read main.fvm");
    bad_fvm[8] ^= 0xff;
    let bad_fvm_path = dir.join("img/bad.fvm");
    fs::write(&bad_fvm_path, &bad_fvm).expect("write bad.fvm");
    let vm_out = run_clean_env(
        ensure_flick_vm_bin(),
        &dir,
        &["run", &bad_fvm_path.to_string_lossy()],
        &[],
    );
    assert_eq!(vm_out.status.code(), Some(1));
    let vm_err = stderr(&vm_out);
    assert!(
        vm_err.contains(&expected_comp) && vm_err.contains(&found_comp),
        "expected both hashes ({expected_comp} and {found_comp}) in flick-vm stderr:\n{vm_err}"
    );

    // Self-executing `--exe` Quickbin rejects a tampered trailer hash naming both hashes.
    let mut bad_exe_bytes = fs::read(dir.join("bin").join(exe_name("main"))).expect("read exe");
    let trailer_offset = bad_exe_bytes.len() - QUICKBIN_TRAILER_BYTES;
    bad_exe_bytes[trailer_offset + 64] ^= 0xff;
    let bad_exe = dir.join(exe_name("tampered"));
    write_executable(&bad_exe, &bad_exe_bytes);
    let exe_out = run_clean_env(&bad_exe, &dir, &[], &[]);
    assert_eq!(exe_out.status.code(), Some(1));
    let exe_err = stderr(&exe_out);
    assert!(
        exe_err.contains(&expected_comp) && exe_err.contains(&found_comp),
        "expected both hashes in standalone executable stderr:\n{exe_err}"
    );

    verify_build_time_runtime_errors(&dir, wrong_comp, &expected_comp, &found_comp);
}

fn verify_capability_grants_exe(isolated: &Path) {
    let env_src = "\
module App.Main exposing (main)

import Host
import Platform

main : Unit ->{Host.Console, Host.Environment} Unit
let main () =
  Platform.stdout_line (Option.with_default \"unset\" (Platform.env \"SECRET_TOKEN\"))
";
    let env_dir = project(
        "vm_exe_caps",
        &[("flick.toml", APP), ("src/App/Main.fl", env_src)],
    );
    assert!(
        flick_no_path(
            &env_dir,
            &[
                "build",
                "--target",
                "vm",
                "--exe",
                "--capabilities",
                "pure",
                "--out-dir",
                "pure-bin",
            ],
        )
        .status
        .success()
    );
    let pure_exe = isolated.join(exe_name("pure-env"));
    copy_executable(&env_dir.join("pure-bin").join(exe_name("main")), &pure_exe);
    let pure_run = run_clean_env(&pure_exe, isolated, &[], &[("SECRET_TOKEN", "s3cr3t")]);
    assert_eq!(pure_run.status.code(), Some(1));
    assert!(
        stderr(&pure_run).contains("capability `env` denied"),
        "expected env capability denial, got:\n{}",
        stderr(&pure_run)
    );

    assert!(
        flick_no_path(
            &env_dir,
            &[
                "build",
                "--target",
                "vm",
                "--exe",
                "--capabilities",
                "pure",
                "--allow-capability",
                "env",
                "--out-dir",
                "allow-bin",
            ],
        )
        .status
        .success()
    );
    let allow_exe = isolated.join(exe_name("allow-env"));
    copy_executable(
        &env_dir.join("allow-bin").join(exe_name("main")),
        &allow_exe,
    );
    let allow_run = run_clean_env(&allow_exe, isolated, &[], &[("SECRET_TOKEN", "s3cr3t")]);
    assert!(allow_run.status.success(), "{}", stderr(&allow_run));
    assert_eq!(stdout(&allow_run), "s3cr3t\n");
}

#[test]
fn build_time_capabilities_and_limits_are_enforced_in_standalone_executables() {
    let isolated = empty_dir("vm_exe_sandbox_isolated");
    verify_capability_grants_exe(&isolated);

    // Fuel limit (`--fuel 50000`) unwinds `Scope` finalizers and exits 1.
    let spin_src = "\
module App.Main exposing (main)

import Host
import Platform

spin : Int -> Int
let rec spin n = spin (n + 1)

main : Unit ->{Host.Console, Async} Unit
let main () =
  scope s {
    Scope.add_finalizer (task { Platform.stdout_line \"cleanup:ran\" })
    let _ = spin 0
    ()
  }
";
    let spin_dir = project(
        "vm_exe_fuel_limit",
        &[("flick.toml", APP), ("src/App/Main.fl", spin_src)],
    );
    assert!(
        flick_no_path(
            &spin_dir,
            &[
                "build",
                "--target",
                "vm",
                "--exe",
                "--fuel",
                "50000",
                "--out-dir",
                "fuel-bin",
            ],
        )
        .status
        .success()
    );
    let fuel_exe = isolated.join(exe_name("fuel"));
    copy_executable(&spin_dir.join("fuel-bin").join(exe_name("main")), &fuel_exe);
    let fuel_run = run_clean_env(&fuel_exe, &isolated, &[], &[]);
    assert_eq!(fuel_run.status.code(), Some(1));
    assert_eq!(stdout(&fuel_run), "cleanup:ran\n");
    assert!(
        stderr(&fuel_run).contains("fuel"),
        "expected fuel limit error on stderr, got:\n{}",
        stderr(&fuel_run)
    );

    // Stack depth limit via `[target.vm]` in `flick.toml`.
    let deep_toml = format!("{APP}\n[target.vm]\nexe = true\nmax-stack-depth = \"20\"\n");
    let deep_src = "\
module App.Main exposing (main)

import Host
import Platform

depth : Int -> Int
let rec depth n = if n <= 0 then 0 else 1 + depth (n - 1)

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line (show (depth 500))
";
    let deep_dir = project(
        "vm_exe_stack_limit",
        &[("flick.toml", &deep_toml), ("src/App/Main.fl", deep_src)],
    );
    assert!(
        flick_no_path(
            &deep_dir,
            &["build", "--target", "vm", "--out-dir", "stack-bin"]
        )
        .status
        .success()
    );
    let stack_exe = isolated.join(exe_name("stack"));
    copy_executable(
        &deep_dir.join("stack-bin").join(exe_name("main")),
        &stack_exe,
    );
    let stack_run = run_clean_env(&stack_exe, &isolated, &[], &[]);
    assert_eq!(stack_run.status.code(), Some(1));
    assert!(
        stderr(&stack_run).contains("stack depth"),
        "expected stack depth error on stderr, got:\n{}",
        stderr(&stack_run)
    );
}

#[test]
fn explicit_override_for_a_pure_app_must_match_the_selected_runtime() {
    let dir = project(
        "vm_exe_wrong_distribution",
        &[
            ("flick.toml", APP),
            (
                "src/App/Main.fl",
                "module App.Main exposing (main)\n\nmain : Unit -> Unit\nlet main () = ()\n",
            ),
        ],
    );
    let binary = ensure_flick_vm_bin();
    let result = run_clean_env(
        Path::new(env!("CARGO_BIN_EXE_flick")),
        &dir,
        &[
            "build",
            "--offline",
            "--target",
            "vm",
            "--runtime",
            "client",
            "--exe",
            "--out-dir",
            "out",
        ],
        &[
            ("FLICK_VM_BIN", &binary.to_string_lossy()),
            ("FLICK_STD_PATH", env!("FLICK_STD_PATH")),
        ],
    );
    assert!(!result.status.success());
    for part in ["FLICK-P012", "client", "dev", "FLICK_VM_BIN"] {
        assert!(stderr(&result).contains(part), "{}", stderr(&result));
    }
    assert!(!dir.join("out").join(exe_name("main")).exists());
}
