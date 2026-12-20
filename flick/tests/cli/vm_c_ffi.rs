//! CLI integration tests for native C FFI on `--target vm` (`run`, `test`, `.fvm`, `--deny ffi`, and load-time symbol/library errors).

#[cfg(unix)]
use std::env;
#[cfg(unix)]
use std::path::Path;
#[cfg(unix)]
use std::process::{Command, Output};

#[cfg(unix)]
use crate::common::{APP, project};
#[cfg(unix)]
use crate::vm::VM_TIERS;

#[cfg(unix)]
fn stdout(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

#[cfg(unix)]
fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

#[cfg(unix)]
fn flick_no_path(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(args)
        .current_dir(dir)
        .env("PATH", "")
        .output()
        .expect("flick runs without PATH")
}

#[cfg(unix)]
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "end-to-end CLI test covering run across 3 tiers, test, .fvm build/run, --deny ffi, and load-time error span"
)]
fn run_test_and_fvm_native_c_ffi_with_load_time_and_sandbox_checks() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let c_src = repo.join("vm/flick-vm/tests/fixtures/c_abi_fixture.c");
    let main = r#"module App.Main exposing (main, compute_summary)

import Host
import Platform

@c "struct"
type Vec2 = Vec2 Float Float

@c "struct"
type NonAlpha = NonAlpha { z_first : Int; a_second : Float; m_third : Int8 }

@c from "./libc_abi_fixture" "c_counter_free"
type Counter

c_add_i32 : Int -> Int -> Int
foreign pure c_add_i32 from "./libc_abi_fixture" "c_add_i32"

c_greeting : Bool -> Option String
foreign pure c_greeting from "./libc_abi_fixture" "c_greeting"
  nullable

c_vec2_dot : Vec2 -> Vec2 -> Float
foreign pure c_vec2_dot from "./libc_abi_fixture" "c_vec2_dot"

c_non_alpha_make : Int -> Float -> Int8 -> NonAlpha
foreign pure c_non_alpha_make from "./libc_abi_fixture" "c_non_alpha_make"

c_non_alpha_score : NonAlpha -> Float
foreign pure c_non_alpha_score from "./libc_abi_fixture" "c_non_alpha_score"

c_counter_new : Int ->{IO} Counter
foreign c_counter_new from "./libc_abi_fixture" "c_counter_new"

c_counter_add : Counter -> Int ->{IO} Int
foreign c_counter_add from "./libc_abi_fixture" "c_counter_add"

c_counter_finalizer_runs : Unit ->{IO} Int
foreign c_counter_finalizer_runs from "./libc_abi_fixture" "c_counter_finalizer_runs"
  arity 0

c_fold_range : Int -> Int -> Int -> FuncRef (Int -> Int -> Int) ->{IO} Int
foreign c_fold_range from "./libc_abi_fixture" "c_fold_range"

compute_summary : Unit ->{IO, Async} String
let compute_summary () =
  let sum = c_add_i32 19 23
  let greet = Option.with_default "none" (c_greeting true)
  let dot = c_vec2_dot (Vec2 2.0 3.0) (Vec2 4.0 5.0)
  let na = match c_non_alpha_make 4 0.5 3i8 with
    | NonAlpha r -> c_non_alpha_score (NonAlpha { z_first = r.z_first + 1; a_second = r.a_second; m_third = r.m_third })
  let counted = scope _s {
    let h = c_counter_new 10
    c_counter_add h 7
  }
  let fin_runs = c_counter_finalizer_runs ()
  let folded = c_fold_range 1 4 0 (fun acc x -> acc + x)
  show sum ++ ":" ++ greet ++ ":" ++ show dot ++ ":" ++ show na ++ ":" ++ show counted ++ ":" ++ show fin_runs ++ ":" ++ show folded

main : Unit ->{IO, Async, Host.Console} Unit
let main () =
  Platform.stdout_line (compute_summary ())
"#;
    let test_src = r#"module App.CAbiTest exposing (tests)

import App.Main exposing (compute_summary)
import Test

tests : List Test.Test
let tests = [
  Test.effect_test "c_abi_summary" (task {
    let actual = compute_summary ()
    Test.check (Test.equal "42:hello from C:23:53.5:17:1:10" actual)
  }),
]
"#;
    let dir = project(
        "vm_native_c_ffi_cli",
        &[
            ("flick.toml", APP),
            ("src/App/Main.fl", main),
            ("test/App/CAbiTest.fl", test_src),
        ],
    );

    let dylib_path = dir
        .join("src/App")
        .join(format!("libc_abi_fixture.{}", env::consts::DLL_EXTENSION));
    let cc = env::var("CC").unwrap_or_else(|_| "cc".to_owned());
    let mut cc_cmd = Command::new(&cc);
    cc_cmd
        .args(["-std=c99", "-O2", "-fPIC", "-pthread"])
        .arg(if cfg!(target_os = "macos") {
            "-dynamiclib"
        } else {
            "-shared"
        })
        .arg(&c_src)
        .arg("-o")
        .arg(&dylib_path);
    let cc_out = cc_cmd.output().expect("invoke cc for CLI C fixture");
    assert!(cc_out.status.success(), "cc failed:\n{}", stderr(&cc_out));

    let expected_line = "42:hello from C:23:53.5:17:1:10\n";
    for tier in VM_TIERS {
        let out = flick_no_path(&dir, &[&["run", "--target", "vm"], tier].concat());
        assert!(
            out.status.success(),
            "flick run --target vm {tier:?} failed:\n{}",
            stderr(&out)
        );
        assert_eq!(stdout(&out), expected_line, "{tier:?} stdout mismatch");
    }

    let test_out = flick_no_path(&dir, &["test", "--target", "vm", "--reporter", "json"]);
    assert!(
        test_out.status.success(),
        "flick test --target vm failed:\n{}",
        stderr(&test_out)
    );
    let test_json: serde_json::Value =
        serde_json::from_str(&stdout(&test_out)).expect("valid JSON test output");
    assert_eq!(test_json["passed"], 1);
    assert_eq!(test_json["failed"], 0);

    // Build `.fvm` image and run via `flick-vm`, then verify `--deny ffi` refuses before `dlopen`.
    let flick_vm_bin = super::vm_exe::ensure_flick_vm_bin();
    let build_out = flick_no_path(&dir, &["build", "--target", "vm"]);
    assert!(
        build_out.status.success(),
        "flick build --target vm failed:\n{}",
        stderr(&build_out)
    );
    let fvm_path = dir.join("dist/main.fvm");
    assert!(fvm_path.is_file(), "expected dist/main.fvm");

    let run_fvm = Command::new(flick_vm_bin)
        .arg("run")
        .arg(&fvm_path)
        .current_dir(&dir)
        .env("PATH", "")
        .output()
        .expect("run flick-vm on main.fvm");
    assert!(
        run_fvm.status.success(),
        "flick-vm run main.fvm failed:\n{}",
        stderr(&run_fvm)
    );
    assert_eq!(stdout(&run_fvm), expected_line);

    let deny_fvm = Command::new(flick_vm_bin)
        .args(["run", "--deny", "ffi"])
        .arg(&fvm_path)
        .current_dir(&dir)
        .env("PATH", "")
        .output()
        .expect("run flick-vm --deny ffi");
    assert!(!deny_fvm.status.success(), "expected --deny ffi to fail");
    assert_eq!(stdout(&deny_fvm), "");
    assert!(
        stderr(&deny_fvm).contains("ffi"),
        "expected ffi capability denial in stderr, got:\n{}",
        stderr(&deny_fvm)
    );

    // Missing C library fails at load time (before `main` prints anything) with `FLICK-P012` at binding span.
    let bad_lib_main = r#"module App.Main exposing (main)

import Host
import Platform

missing_lib_fn : Int -> Int
foreign pure missing_lib_fn from "./no_such_library_987" "nope"

main : Unit ->{Host.Console} Unit
let main () =
  Platform.stdout_line "MUST_NOT_PRINT"
  Platform.stdout_line (show (missing_lib_fn 1))
"#;
    let bad_lib_dir = project(
        "vm_native_c_missing_lib",
        &[("flick.toml", APP), ("src/App/Main.fl", bad_lib_main)],
    );
    let bad_lib_out = flick_no_path(&bad_lib_dir, &["run", "--target", "vm"]);
    assert!(!bad_lib_out.status.success());
    assert_eq!(
        stdout(&bad_lib_out),
        "",
        "missing C library must fail at load time before `main` runs"
    );
    let bad_lib_err = stderr(&bad_lib_out);
    assert!(
        bad_lib_err.contains("FLICK-P012")
            && bad_lib_err.contains("missing_lib_fn")
            && bad_lib_err.contains("src/App/Main.fl"),
        "expected FLICK-P012 naming binding and source file, got:\n{bad_lib_err}"
    );
}
