//! `flick run --target vm` links the VM plugin a package ships, `[package]
//! vm-plugin`: the apps of `vm/tests/plugin-fixture` and
//! `vm/tests/plugin-bytes` depend on their packages by path. Each run links one instance before `main` starts,
//! with native C FFI denied; a package whose component fails a check is
//! refused before the program prints anything.

use std::fs;
#[cfg(unix)]
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
#[cfg(unix)]
use std::{env, process};

use serde_json::{Value, json};
use sha2::{Digest, Sha256};

use crate::common::flick_in;
use crate::vm::{VM_TIERS, stderr, stdout};

#[path = "vm_extensions/routes.rs"]
mod routes;

const REFERENCE: &str = "unprepared: hello, vm, 159, calls 1 2\n";
const PREPARED: &str = "prepared: hello, vm, 159, calls 1 2\n";

/// A copy of the fixture app and its package at `name`, without the Rust
/// crate that builds the component.
fn fixture(name: &str) -> PathBuf {
    project("plugin-fixture", "VmFixture.fl", name)
}

/// A copy of the app `project` of `vm/tests` and its package, whose
/// bindings are `bindings`, at `name`.
fn project(project: &str, bindings: &str, name: &str) -> PathBuf {
    let from = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../vm/tests")
        .join(project);
    let to = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = fs::remove_dir_all(&to);
    for file in [
        "flick.toml",
        "src/App/Main.fl",
        "plugin/flick.toml",
        &format!("plugin/flick/{bindings}"),
        "plugin/package/component.wasm",
        "plugin/package/vm-plugin.json",
    ] {
        let path = to.join(file);
        fs::create_dir_all(path.parent().expect("a parent")).expect("dir");
        fs::copy(from.join(file), path).expect("copy");
    }
    to
}

fn run(app: &Path, tier: &[&str], extra: &[&str]) -> Output {
    let mut args = vec!["run", "--target", "vm"];
    args.extend_from_slice(tier);
    args.extend_from_slice(&["--deny-capability", "ffi"]);
    args.extend_from_slice(extra);
    flick_in(app, &args)
}

/// Writes `bytes` as the package's component and pins it with `pin`
/// edited by `edit`, as an author who rebuilds it does.
fn ship(app: &Path, bytes: &[u8], edit: impl FnOnce(&mut serde_json::Value)) {
    let package = app.join("plugin/package");
    fs::write(package.join("component.wasm"), bytes).expect("component");
    let pin = package.join("vm-plugin.json");
    let mut value: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&pin).expect("pin")).expect("JSON");
    value["sha256"] = format!("{:x}", Sha256::digest(bytes)).into();
    edit(&mut value);
    fs::write(pin, value.to_string()).expect("pin");
}

/// Asserts that the run failed before the program printed anything, with
/// a diagnostic that names the package and contains `check`.
fn refused(out: &Output, check: &str) {
    let err = stderr(out);
    assert!(!out.status.success(), "the run is refused: {err}");
    assert_eq!(stdout(out), "", "nothing runs before the refusal");
    assert!(err.contains("FLICK-P035"), "{err}");
    assert!(err.contains(check), "{err}");
}

#[test]
fn every_tier_runs_the_component_a_package_ships_with_ffi_denied() {
    let app = fixture("vm-extensions-tiers");
    for (tier, expected) in VM_TIERS.iter().zip([REFERENCE, PREPARED, PREPARED]) {
        let out = run(&app, tier, &[]);
        assert!(out.status.success(), "{tier:?}: {}", stderr(&out));
        assert_eq!(stdout(&out), expected, "{tier:?}");
        // a second session links a fresh instance, whose count starts again
        assert_eq!(stdout(&run(&app, tier, &[])), expected, "{tier:?}");
    }
}

#[test]
fn an_updated_package_and_pin_change_the_next_launch() {
    let app = fixture("vm-extensions-update");
    let component = app.join("plugin/package/component.wasm");
    let original = fs::read(&component).expect("component");
    let at = (original.windows(7))
        .position(|w| w == b"hello, ")
        .expect("the greeting is data of the component");
    let mut updated = original;
    updated[at..at + 7].copy_from_slice(b"howdy, ");

    // the new component under the old pin: its digest differs
    fs::write(&component, &updated).expect("component");
    refused(
        &run(&app, VM_TIERS[1], &[]),
        "package `vm-fixture`: VM plugin `vm_fixture` does not match its pin",
    );

    ship(&app, &updated, |_| {});
    let out = run(&app, VM_TIERS[1], &[]);
    assert_eq!(
        stdout(&out),
        "prepared: howdy, vm, 159, calls 1 2\n",
        "{}",
        stderr(&out)
    );
}

#[test]
fn a_component_for_another_interface_version_is_refused() {
    let app = fixture("vm-extensions-version");
    let bytes = fs::read(app.join("plugin/package/component.wasm")).expect("component");
    ship(&app, &bytes, |pin| {
        pin["vm_plugin_api"]["minimum"] = "0.3.0".into();
        pin["vm_plugin_api"]["maximum_exclusive"] = "0.4.0".into();
    });
    refused(
        &run(&app, VM_TIERS[0], &[]),
        "it speaks flick:vm-plugin [0.3.0, 0.4.0), this VM 0.2.0",
    );
}

#[test]
fn a_component_of_another_world_is_refused() {
    let app = fixture("vm-extensions-world");
    ship(&app, &wat::parse_str("(component)").expect("WAT"), |_| {});
    refused(
        &run(&app, VM_TIERS[0], &[]),
        "package `vm-fixture`: VM plugin `vm_fixture` is not a `flick:vm-plugin` component: \
         it exports no `flick:vm-plugin/runtime@0.2.0`",
    );
}

#[test]
fn a_component_that_imports_anything_is_refused() {
    let app = fixture("vm-extensions-import");
    let wat = r#"(component
      (import "wasi:cli/environment@0.2.0" (instance))
      (instance $runtime)
      (export "flick:vm-plugin/runtime@0.2.0" (instance $runtime)))"#;
    ship(&app, &wat::parse_str(wat).expect("WAT"), |_| {});
    refused(
        &run(&app, VM_TIERS[0], &[]),
        "package `vm-fixture`: VM plugin `vm_fixture` imports `wasi:cli/environment@0.2.0`, \
         which the VM does not grant",
    );
}

#[test]
fn a_component_importing_a_denied_host_interface_is_refused() {
    let app = fixture("vm-extensions-denied-host-import");
    let wat = r#"(component
      (import "flick:vm-plugin/host-window@0.2.0" (instance))
      (instance $runtime)
      (export "flick:vm-plugin/runtime@0.2.0" (instance $runtime)))"#;
    ship(&app, &wat::parse_str(wat).expect("WAT"), |_| {});
    refused(
        &run(&app, VM_TIERS[0], &["--deny-capability", "window"]),
        "package `vm-fixture`: VM plugin `vm_fixture` imports `flick:vm-plugin/host-window@0.2.0`, \
         which requires denied capability `window`",
    );
}

#[test]
fn a_binding_of_another_type_is_refused_naming_it() {
    let app = fixture("vm-extensions-signature");
    let bindings = app.join("plugin/flick/VmFixture.fl");
    let text = fs::read_to_string(&bindings).expect("bindings");
    let text = text.replace(
        "host_count : Unit ->{IO} Int\n",
        "host_count : Unit ->{IO} Int64\n",
    );
    fs::write(&bindings, text).expect("bindings");
    refused(
        &run(&app, VM_TIERS[1], &[]),
        "package `vm-fixture`: VM plugin `vm_fixture`: binding `VmFixture.host_count` has type \
         `Unit ->{IO} Int64`, but the plugin declares `Unit -> Int`",
    );
}

#[test]
fn a_run_without_the_plugins_capability_loads_none() {
    let app = fixture("vm-extensions-denied");
    refused(
        &run(&app, VM_TIERS[0], &["--deny-capability", "plugins"]),
        "package `vm-fixture`: the sandbox does not grant the capability `plugins`",
    );
}

#[test]
fn an_image_bundles_and_runs_package_plugins_with_capability_options() {
    let app = fixture("vm-extensions-image");
    let built = flick_in(&app, &["build", "--target", "vm", "--out-dir", "dist"]);
    assert!(built.status.success(), "{}", stderr(&built));
    let image = fs::read_dir(app.join("dist"))
        .expect("dist")
        .map(|entry| entry.expect("entry").path())
        .find(|path| path.extension().is_some_and(|ext| ext == "fvm"))
        .expect("an image");
    let image_str = image.to_str().expect("UTF-8 path").to_owned();

    // Remove source and plugin directory to prove the `.fvm` image carries the
    // verified plugin component and pin self-contained.
    fs::remove_dir_all(app.join("plugin")).expect("remove plugin dir");
    fs::remove_dir_all(app.join("src")).expect("remove src dir");

    for (tier, expected) in VM_TIERS.iter().zip([REFERENCE, PREPARED, PREPARED]) {
        let mut args = vec!["run", "--target", "vm", &image_str];
        args.extend_from_slice(tier);
        args.extend_from_slice(&["--deny-capability", "ffi"]);
        let out = flick_in(&app, &args);
        assert!(out.status.success(), "{tier:?}: {}", stderr(&out));
        assert_eq!(stdout(&out), expected, "{tier:?}");
    }

    let denied = flick_in(
        &app,
        &[
            "run",
            "--target",
            "vm",
            &image_str,
            "--deny-capability",
            "plugins",
        ],
    );
    refused(
        &denied,
        "package `vm-fixture`: the sandbox does not grant the capability `plugins`",
    );

    let pure = flick_in(
        &app,
        &[
            "run",
            "--target",
            "vm",
            &image_str,
            "--capabilities",
            "pure",
        ],
    );
    assert!(!pure.status.success(), "pure sandbox refuses plugin image");
    assert_eq!(stdout(&pure), "");

    // Build-time pin verification refuses a tampered component before writing an image.
    let tampered = fixture("vm-extensions-image-tampered");
    let component = tampered.join("plugin/package/component.wasm");
    let mut bytes = fs::read(&component).expect("component");
    bytes[0] ^= 0xff;
    fs::write(&component, bytes).expect("tampered component");
    let bad_build = flick_in(&tampered, &["build", "--target", "vm", "--out-dir", "dist"]);
    refused(
        &bad_build,
        "package `vm-fixture`: VM plugin `vm_fixture` does not match its pin",
    );
}

#[test]
fn test_command_links_package_plugins_across_tiers_with_single_instance() {
    let app = fixture("vm-extensions-test");
    fs::create_dir_all(app.join("test/App")).expect("test dir");
    let suite = r#"module App.PluginTest exposing (tests)

import App.Main exposing (mix_twice)
import Test
import VmFixture exposing (host_count, host_greet)

tests : List Test.Test
let tests = [
  Test.effect_test "first plugin call" (task {
    let stage = "unprepared"
    let greeting = host_greet "vm"
    let count = host_count ()
    Test.expect (greeting, mix_twice 4 5, count, stage == "prepared" || stage == "unprepared")
    |> Test.to.equal ("hello, vm", 159, 1, true)
  }),
  Test.effect_test "second test shares the same plugin instance" (task {
    let count = host_count ()
    Test.expect count |> Test.to.equal 2
  }),
]
"#;
    fs::write(app.join("test/App/PluginTest.fl"), suite).expect("write test");

    for tier in VM_TIERS {
        let mut args = vec!["test", "--target", "vm"];
        args.extend_from_slice(tier);
        args.extend_from_slice(&["--deny-capability", "ffi"]);
        let out = flick_in(&app, &args);
        assert!(
            out.status.success(),
            "{tier:?}: stdout={}\nstderr={}",
            stdout(&out),
            stderr(&out)
        );
    }

    let denied = flick_in(
        &app,
        &["test", "--target", "vm", "--deny-capability", "plugins"],
    );
    refused(
        &denied,
        "package `vm-fixture`: the sandbox does not grant the capability `plugins`",
    );
}

#[cfg(unix)]
#[test]
fn repl_links_package_plugins_and_preserves_instance_across_reload() {
    let app = fixture("vm-extensions-repl");
    let mut child = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["repl", "--listen", "stdio"])
        .current_dir(&app)
        .env("NO_COLOR", "1")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn flick repl");
    let mut stdin = child.stdin.take().expect("stdin");
    let mut reader = BufReader::new(child.stdout.take().expect("stdout"));

    let mut rpc = |id: u64, method: &str, params: Value| -> Value {
        let body = json!({
            "jsonrpc": "2.0",
            "id": id,
            "method": method,
            "params": params,
        })
        .to_string();
        write!(stdin, "Content-Length: {}\r\n\r\n{body}", body.len()).expect("write");
        stdin.flush().expect("flush");
        loop {
            let mut len: Option<usize> = None;
            loop {
                let mut line = String::new();
                assert!(reader.read_line(&mut line).expect("read header") > 0, "EOF");
                let trimmed = line.trim_end();
                if trimmed.is_empty() {
                    break;
                }
                if let Some(rest) = trimmed.strip_prefix("Content-Length:") {
                    len = rest.trim().parse().ok();
                }
            }
            let mut buf = vec![0u8; len.expect("Content-Length")];
            reader.read_exact(&mut buf).expect("read body");
            let msg: Value = serde_json::from_slice(&buf).expect("json");
            if msg.get("id").and_then(Value::as_u64) == Some(id) {
                return msg;
            }
        }
    };

    let r1 = rpc(1, "eval", json!({ "text": "App.Main.mix_twice 4 5" }));
    assert_eq!(r1["result"]["ok"], true, "{r1}");
    assert_eq!(r1["result"]["display"], "159 : Int", "{r1}");

    let r2 = rpc(2, "eval", json!({ "text": "VmFixture.host_count ()" }));
    assert_eq!(r2["result"]["ok"], true, "{r2}");
    assert_eq!(r2["result"]["display"], "1 : Int", "{r2}");

    // Edit App.Main and hot-swap with :reload; the same live plugin instance must survive.
    let main_path = app.join("src/App/Main.fl");
    let updated = fs::read_to_string(&main_path)
        .expect("read Main.fl")
        .replace(
            "hot_area { width = 2; height = b - 4 })",
            "hot_area { width = 2; height = b - 4 }) + 1",
        );
    fs::write(&main_path, updated).expect("write Main.fl");

    let r3 = rpc(3, "eval", json!({ "text": ":reload" }));
    assert_eq!(r3["result"]["ok"], true, "{r3}");

    let r4 = rpc(4, "eval", json!({ "text": "App.Main.mix_twice 4 5" }));
    assert_eq!(r4["result"]["ok"], true, "{r4}");
    assert_eq!(r4["result"]["display"], "160 : Int", "{r4}");

    let r5 = rpc(5, "eval", json!({ "text": "VmFixture.host_count ()" }));
    assert_eq!(r5["result"]["ok"], true, "{r5}");
    assert_eq!(r5["result"]["display"], "2 : Int", "{r5}");

    let _ = rpc(6, "shutdown", json!({}));
    let _ = child.wait();
}

#[cfg(unix)]
fn run_attach_plugin_case(cwd: &Path, xdg: &Path, args: &[&str]) {
    let mut child = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(args)
        .current_dir(cwd)
        .env("XDG_RUNTIME_DIR", xdg)
        .env("NO_COLOR", "1")
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn attach server");
    let mut out_reader = BufReader::new(child.stdout.take().expect("stdout"));
    let mut err_reader = BufReader::new(child.stderr.take().expect("stderr"));
    let mut ready = String::new();
    out_reader.read_line(&mut ready).expect("read READY");
    if ready.trim() != "READY 1 159" {
        let mut err_text = String::new();
        let _ = err_reader.read_to_string(&mut err_text);
        panic!("unexpected ready line `{ready}` for {args:?}\nstderr:\n{err_text}");
    }
    let mut listen_line = String::new();
    err_reader.read_line(&mut listen_line).expect("read listen");
    let sock_addr = listen_line
        .split("listening on ")
        .nth(1)
        .unwrap_or_else(|| panic!("expected attach listen line, got `{listen_line}`"))
        .trim()
        .to_owned();

    let attach_out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args([
            "repl",
            "--attach",
            &sock_addr,
            "--eval",
            "App.Main.mix_twice 4 5",
            "--eval",
            "VmFixture.host_count ()",
        ])
        .current_dir(cwd)
        .env("XDG_RUNTIME_DIR", xdg)
        .env("NO_COLOR", "1")
        .output()
        .expect("run repl --attach");
    let _ = child.kill();
    let _ = child.wait();
    assert!(
        attach_out.status.success(),
        "attach failed for {args:?}:\nstdout={}\nstderr={}",
        stdout(&attach_out),
        stderr(&attach_out)
    );
    let text = stdout(&attach_out);
    assert!(text.contains("159 : Int"), "{text}");
    assert!(text.contains("2 : Int"), "{text}");
}

#[cfg(unix)]
#[test]
fn attach_links_package_plugins_for_source_and_image_runs() {
    let app = fixture("vm-extensions-attach");
    let main_src = r#"module App.Main exposing (main, mix_twice)

import Duration
import Effect
import Host
import Platform
import VmFixture exposing (host_count, hot_area, hot_mix)

mix_twice : Int -> Int -> Int
let mix_twice a b = hot_mix (hot_mix a b) (hot_area { width = 2; height = b - 4 })

main : Unit ->{IO, Async, Host.Console} Unit
let main () =
  let first = host_count ()
  let mixed = mix_twice 4 5
  Platform.stdout_line "READY \{show first} \{show mixed}"
  Effect.sleep (Result.with_default Duration.zero (Duration.millis 600000))
"#;
    fs::write(app.join("src/App/Main.fl"), main_src).expect("write attach Main.fl");
    let xdg = env::temp_dir().join(format!("flk-vmp-{}", process::id()));
    let _ = fs::remove_dir_all(&xdg);
    fs::create_dir_all(&xdg).expect("xdg dir");

    // Source `--attach` run with VM plugin and capability narrowing.
    run_attach_plugin_case(
        &app,
        &xdg,
        &[
            "run",
            "--target",
            "vm",
            "--attach",
            "--deny-capability",
            "ffi",
        ],
    );

    // Standalone `.fvm` image `--attach` run after deleting the plugin and source directories.
    let built = flick_in(&app, &["build", "--target", "vm", "--out-dir", "dist"]);
    assert!(built.status.success(), "{}", stderr(&built));
    let image = app.join("dist/main.fvm");
    fs::remove_dir_all(app.join("plugin")).expect("remove plugin dir");
    fs::remove_dir_all(app.join("src")).expect("remove src dir");
    run_attach_plugin_case(
        &xdg,
        &xdg,
        &[
            "run",
            "--target",
            "vm",
            image.to_str().expect("UTF-8 image path"),
            "--attach",
            "--deny-capability",
            "ffi",
        ],
    );
    let _ = fs::remove_dir_all(&xdg);
}

#[test]
fn every_tier_runs_the_bytes_sample_with_its_arguments() {
    let app = project("plugin-bytes", "VmBytes.fl", "vm-extensions-bytes");
    for tier in VM_TIERS {
        let out = run(&app, tier, &[]);
        assert!(out.status.success(), "{tier:?}: {}", stderr(&out));
        // 97 becomes 36, 109 and 72 at even offsets; odd ones stay 97
        assert_eq!(
            stdout(&out),
            "mix 1024 x3: 1024 bytes, Some 72 Some 97\n",
            "{tier:?}"
        );
        let out = run(&app, tier, &["--", "checksum", "65536", "2"]);
        // the FNV-1a hash of 65536 bytes `a`
        assert_eq!(stdout(&out), "checksum 65536 x2: 258055621\n", "{tier:?}");
    }
}
