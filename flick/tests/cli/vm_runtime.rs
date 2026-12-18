//! Distribution selection must be checked before executing any program code.
#![cfg(feature = "vm")]

use crate::common::{APP, project};
use crate::vm::{flick_no_path, stderr, stdout};
use std::process::Output;

const LISTENER: &str = r#"module App.Main exposing (main)

import App
import Host
import Platform
import Http.ServerError
import Http.Server
import Http.ServerResponse

main : Unit ->{Host.Console, Async; AppError} Unit
let main () =
  try scope s {
    Platform.stdout_line "entered main"
    let _ = Http.Server.serve { host = "127.0.0.1"; port = 0; gracefulShutdownTimeout = None } (fun _ -> Http.ServerResponse.text "ok" Http.ServerResponse.defaults)
    ()
  } with
  | Http.ServerError.ServeError message -> App.fail message
"#;

fn rejected(out: &Output) {
    let err = stderr(out);
    assert_eq!(out.status.code(), Some(1), "{err}");
    assert_eq!(stdout(out), "");
    for expected in [
        "FLICK-P012",
        "client",
        "http-listener",
        "Http.Server.serve",
        "server",
    ] {
        assert!(err.contains(expected), "missing {expected} in {err}");
    }
}

#[test]
fn mobile_accepts_console_images_and_refuses_native_code_and_listeners() {
    let manifest = format!("{APP}\n[build]\ntarget = \"vm\"\n[target.vm]\nruntime = \"mobile\"\n");
    let dir = project(
        "vm_mobile",
        &[
            ("flick.toml", &manifest),
            (
                "src/App/Main.fl",
                r#"module App.Main exposing (main)
import Host
import Platform

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line "mobile"
"#,
            ),
        ],
    );
    let built = flick_no_path(&dir, &["build", "--out-dir", "out"]);
    assert!(built.status.success(), "{}", stderr(&built));
    for tier in ["engine", "reference"] {
        let run = flick_no_path(
            &dir,
            &["run", "--vm-tier", tier, "--verbose", "out/main.fvm"],
        );
        assert!(run.status.success(), "{}", stderr(&run));
        assert!(stderr(&run).contains("VM runtime: mobile"));
        assert_eq!(stdout(&run), "mobile\n");
    }
    for verb in ["build", "run"] {
        let result = flick_no_path(&dir, &[verb, "--native", "on"]);
        assert!(!result.status.success());
        assert!(
            stderr(&result).contains("mobile") && stderr(&result).contains("--native on"),
            "{}",
            stderr(&result)
        );
    }
    let dir = project(
        "vm_mobile_listener",
        &[("flick.toml", APP), ("src/App/Main.fl", LISTENER)],
    );
    let listener = flick_no_path(&dir, &["run", "--target", "vm", "--runtime", "mobile"]);
    assert!(!listener.status.success());
    assert_eq!(stdout(&listener), "");
    assert!(
        stderr(&listener).contains("http-listener") && stderr(&listener).contains("mobile"),
        "{}",
        stderr(&listener)
    );
}

#[test]
fn runtime_rejects_source_before_main() {
    let dir = project(
        "vm_client_standalone",
        &[("flick.toml", APP), ("src/App/Main.fl", LISTENER)],
    );
    let out = flick_no_path(
        &dir,
        &[
            "run",
            "--target",
            "vm",
            "--runtime",
            "client",
            "src/App/Main.fl",
        ],
    );
    rejected(&out);
    assert!(stderr(&out).contains("Main.fl:"), "{}", stderr(&out));
}

#[test]
fn configured_client_applies_to_build_check_run_and_image_with_cli_precedence() {
    let manifest =
        format!("{APP}\n[build]\ntarget = \"vm\"\n\n[target.vm]\nruntime = \"client\"\n");
    let dir = project(
        "vm_configured_client",
        &[("flick.toml", &manifest), ("src/App/Main.fl", LISTENER)],
    );
    rejected(&flick_no_path(&dir, &["check"]));
    rejected(&flick_no_path(&dir, &["build"]));
    assert!(!dir.join("dist/main.fvm").exists());
    for profile in ["debug", "release"] {
        let built = flick_no_path(
            &dir,
            &[
                "build",
                "--runtime",
                "server",
                "--profile",
                profile,
                "--out-dir",
                "out",
            ],
        );
        assert!(built.status.success(), "{}", stderr(&built));
        for tier in ["reference", "engine"] {
            let args = ["run", "--tier", tier, "--profile", profile];
            rejected(&flick_no_path(&dir, &args));
            rejected(&flick_no_path(
                &dir,
                &[&args[..], &["out/main.fvm"]].concat(),
            ));
            let image = flick_no_path(
                &dir,
                &[&args[..], &["--runtime", "server", "out/main.fvm"]].concat(),
            );
            assert!(image.status.success(), "{}", stderr(&image));
            assert_eq!(stdout(&image), "entered main\n");
            for runtime in ["server", "dev"] {
                let out = flick_no_path(&dir, &[&args[..], &["--runtime", runtime]].concat());
                assert!(out.status.success(), "{profile} {tier}: {}", stderr(&out));
                assert_eq!(stdout(&out), "entered main\n");
            }
        }
    }
    let attach = flick_no_path(&dir, &["run", "--attach", "--attach-token-file", "token"]);
    rejected(&attach);
    assert!(!dir.join("token").exists());
}

#[test]
fn unused_listener_is_not_a_requirement_and_denial_is_separate() {
    let source = LISTENER
        .replace("exposing (main)", "exposing (main, unused)")
        .replace("main :", "unused :")
        .replace("let main ()", "let unused ()")
        + "\nmain : Unit -> Unit\nlet main () = ()\n";
    let dir = project(
        "vm_unreachable_listener",
        &[("flick.toml", APP), ("src/App/Main.fl", &source)],
    );
    let out = flick_no_path(
        &dir,
        &["run", "--target", "vm", "--runtime", "client", "--verbose"],
    );
    assert!(out.status.success(), "{}", stderr(&out));
    assert!(stderr(&out).contains("client"));
    assert_eq!(stdout(&out), "");
    let bad = flick_no_path(&dir, &["run", "--target", "vm", "--runtime", "bogus"]);
    assert_eq!(bad.status.code(), Some(2));
    assert!(stderr(&bad).contains("client"), "{}", stderr(&bad));

    let dir = project(
        "vm_runtime_denied",
        &[("flick.toml", APP), ("src/App/Main.fl", LISTENER)],
    );
    let out = flick_no_path(
        &dir,
        &[
            "run",
            "--target",
            "vm",
            "--runtime",
            "server",
            "--deny-capability",
            "net",
        ],
    );
    assert!(!out.status.success(), "{out:?}");
    assert!(
        stderr(&out).contains("net") && stderr(&out).contains("denied"),
        "{}",
        stderr(&out)
    );
    assert!(!stderr(&out).contains("does not provide"));
}

#[test]
fn configured_client_rejects_an_effectful_test_before_the_suite_starts() {
    let manifest = format!("{APP}\n[build]\ntarget = \"vm\"\n[target.vm]\nruntime = \"client\"\n");
    let suite = r#"module App.ListenerTest exposing (tests)

import Http.ServerError
import Http.Server
import Http.ServerResponse
import Test

tests : List Test.Test
let tests = [
  Test.effect_test "bind" (task {
    try scope s {
      let _ = Http.Server.serve { host = "127.0.0.1"; port = 0; gracefulShutdownTimeout = None } (fun _ -> Http.ServerResponse.text "ok" Http.ServerResponse.defaults)
      ()
    } with
    | Http.ServerError.ServeError _ -> ()
  }),
]
"#;
    let dir = project(
        "vm_client_tests",
        &[
            ("flick.toml", &manifest),
            (
                "src/App/Main.fl",
                "module App.Main exposing (main)\n\nmain : Unit -> Unit\nlet main () = ()\n",
            ),
            ("test/App/ListenerTest.fl", suite),
        ],
    );
    rejected(&flick_no_path(&dir, &["test"]));
    let out = flick_no_path(
        &dir,
        &["test", "--runtime", "server", "--vm-tier", "reference"],
    );
    assert!(out.status.success(), "{}", stderr(&out));
    assert!(stdout(&out).contains("bind"), "{}", stdout(&out));
}

#[test]
fn invalid_vm_setting_and_unsupported_repl_target_explain_the_choice() {
    let manifest = format!("{APP}\n[build]\ntarget = \"vm\"\n[target.vm]\nruntime = \"desktop\"\n");
    let dir = project(
        "vm_bad_distribution",
        &[("flick.toml", &manifest), ("src/App/Main.fl", LISTENER)],
    );
    let bad = flick_no_path(&dir, &["run"]);
    assert!(!bad.status.success());
    assert!(
        stderr(&bad).contains("desktop") && stderr(&bad).contains("client"),
        "{}",
        stderr(&bad)
    );
    let go = flick_no_path(&dir, &["run", "--target", "go", "--runtime", "client"]);
    assert_eq!(go.status.code(), Some(2));
    assert!(stderr(&go).contains("--target vm"), "{}", stderr(&go));
    let other = flick_no_path(
        &dir,
        &[
            "repl",
            "--target",
            "js",
            "--runtime",
            "client",
            "--eval",
            "1",
        ],
    );
    assert!(!other.status.success());
    assert!(stderr(&other).contains("--target vm"), "{}", stderr(&other));
}

#[cfg(all(feature = "http", feature = "window"))]
#[test]
fn graphics_demo_rejects_missing_services_and_grants_before_main() {
    use std::path::Path;

    let vm_host = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/vm-host");
    let manifest = include_str!("../../../examples/vm-window/flick.toml").replace(
        "../../packages/vm-host",
        &vm_host.to_string_lossy().replace('\\', "/"),
    );
    let source = include_str!("../../../examples/vm-window/src/App/Main.fl");
    let dir = project(
        "vm_graphics_policy",
        &[("flick.toml", &manifest), ("src/App/Main.fl", source)],
    );
    let built = flick_no_path(&dir, &["build", "--runtime", "client", "--out-dir", "out"]);
    assert!(built.status.success(), "{}", stderr(&built));
    for path in [&[][..], &["out/main.fvm"][..]] {
        let out = flick_no_path(&dir, &[&["run", "--runtime", "server"][..], path].concat());
        assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
        assert_eq!(stdout(&out), "");
        let err = stderr(&out);
        assert!(
            err.contains("does not provide service")
                && err.contains("server")
                && err.contains("Vm."),
            "{err}"
        );
    }
    for cap in ["graphics", "window", "input"] {
        let args = ["run", "--runtime", "client", "--deny-capability", cap];
        let out = flick_no_path(&dir, &args);
        assert!(!out.status.success());
        let err = stderr(&out);
        assert!(err.contains("denied") && err.contains(cap), "{err}");
        assert_eq!(stdout(&out), "");
    }
}
