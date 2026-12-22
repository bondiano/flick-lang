//! The other ways to run a program whose package ships a VM plugin: the
//! test runner and a `.fvm` image link it under the checks of `flick run`,
//! the REPL, `--attach`, `--exe` and `--store` refuse it by the package's
//! name, and `flick.lock` pins its component.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Output;

use super::{PREPARED, REFERENCE, fixture, refused, ship};
use crate::common::flick_in;
use crate::vm::{VM_TIERS, stderr, stdout};
use crate::vm_exe::ensure_flick_vm_bin;

const FIRST: &str = "module App.ATest exposing (tests)

import Test
import VmFixture exposing (hot_mix, host_count, host_greet)

tests : List Test.Test
let tests = [
  Test.test \"intrinsic\" (fun () -> Test.equal (hot_mix 4 5) 48),
  Test.effect_test \"host\" (task {
    let greeting = host_greet \"vm\"
    let first = host_count ()
    let second = host_count ()
    Test.check (Test.equal (greeting, first, second) (\"hello, vm\", 1, 2))
  }),
]
";

const SECOND: &str = "module App.BTest exposing (tests)

import Test
import VmFixture exposing (host_count)

tests : List Test.Test
let tests = [
  Test.effect_test \"same instance\" (task { Test.check (Test.equal (host_count ()) 3) }),
]
";

fn with_tests(name: &str) -> PathBuf {
    let app = fixture(name);
    fs::create_dir_all(app.join("test/App")).expect("dir");
    fs::write(app.join("test/App/ATest.fl"), FIRST).expect("suite");
    fs::write(app.join("test/App/BTest.fl"), SECOND).expect("suite");
    app
}

fn test(app: &Path, tier: &[&str], extra: &[&str]) -> Output {
    let args = [&["test", "--target", "vm", "--seed", "1"], tier, extra].concat();
    flick_in(app, &args)
}

/// Changes a byte of the component and leaves its pin as it was.
fn tamper(app: &Path) {
    let path = app.join("plugin/package/component.wasm");
    let mut bytes = fs::read(&path).expect("component");
    *bytes.last_mut().expect("a byte") ^= 1;
    fs::write(path, bytes).expect("component");
}

/// Builds the app and copies its image to a directory of its own, away
/// from the project and its package.
fn image(app: &Path) -> PathBuf {
    let built = flick_in(app, &["build", "--target", "vm", "--out-dir", "dist"]);
    assert!(built.status.success(), "{}", stderr(&built));
    let away = app.with_extension("away");
    let _ = fs::remove_dir_all(&away);
    fs::create_dir_all(&away).expect("dir");
    let image = away.join("main.fvm");
    fs::copy(app.join("dist/main.fvm"), &image).expect("an image");
    image
}

fn run_image(image: &Path, tier: &[&str], extra: &[&str]) -> Output {
    let args = [&["run", "--target", "vm"], tier, &["main.fvm"], extra].concat();
    flick_in(image.parent().expect("a directory"), &args)
}

/// Asserts that a route without VM plugins failed, printed nothing of the
/// program and named the package.
fn names_the_package(out: &Output) {
    let err = format!("{}{}", stdout(out), stderr(out));
    assert!(!out.status.success(), "{err}");
    assert!(
        err.contains("package `vm-fixture` ships a VM plugin"),
        "{err}"
    );
    assert!(!err.contains("hello, vm"), "nothing runs: {err}");
}

#[test]
fn tests_call_one_instance_of_the_plugin_on_every_tier() {
    let app = with_tests("vm-extensions-test");
    for tier in VM_TIERS {
        let out = test(&app, tier, &["--deny-capability", "ffi"]);
        assert!(
            out.status.success(),
            "{tier:?}: {}{}",
            stdout(&out),
            stderr(&out)
        );
    }
}

#[test]
fn a_test_run_checks_the_pin_and_the_capability() {
    let app = with_tests("vm-extensions-test-refused");
    refused(
        &test(&app, VM_TIERS[0], &["--deny-capability", "plugins"]),
        "package `vm-fixture`: the sandbox does not grant the capability `plugins`",
    );
    tamper(&app);
    for tier in VM_TIERS {
        refused(
            &test(&app, tier, &[]),
            "package `vm-fixture`: VM plugin `vm_fixture` does not match its pin",
        );
    }
}

#[test]
fn a_test_run_without_a_plugin_keeps_to_its_capabilities() {
    let app = fixture("vm-extensions-test-capability");
    let manifest = app.join("flick.toml");
    let text = fs::read_to_string(&manifest).expect("manifest");
    fs::write(
        manifest,
        text.replace("vm-fixture = { path = \"plugin\" }\n", ""),
    )
    .expect("manifest");
    fs::write(
        app.join("src/App/Main.fl"),
        "module App.Main exposing (main)\n\nmain : Unit -> Unit\nlet main () = ()\n",
    )
    .expect("main");
    fs::create_dir_all(app.join("test/App")).expect("dir");
    fs::write(
        app.join("test/App/FileTest.fl"),
        "module App.FileTest exposing (tests)

import File
import Test

tests : List Test.Test
let tests = [
  Test.effect_test \"writes\" (task {
    provide File.node { File.write_text \"marker\" \"ran\" }
  }),
]
",
    )
    .expect("suite");
    for tier in VM_TIERS {
        let out = test(&app, tier, &["--deny-capability", "fs"]);
        assert!(!out.status.success(), "{tier:?}: {}", stdout(&out));
        let err = stderr(&out);
        assert!(err.contains("capability `fs`"), "{tier:?}: {err}");
        assert!(!app.join("marker").exists(), "{tier:?}: the write ran");
    }
    let out = test(&app, VM_TIERS[0], &[]);
    assert!(out.status.success(), "{}{}", stdout(&out), stderr(&out));
}

#[test]
fn an_image_runs_its_plugin_without_the_project() {
    let image = image(&fixture("vm-extensions-image"));
    for (tier, expected) in VM_TIERS.iter().zip([REFERENCE, PREPARED, PREPARED]) {
        let out = run_image(&image, tier, &["--deny-capability", "ffi"]);
        assert!(out.status.success(), "{tier:?}: {}", stderr(&out));
        assert_eq!(stdout(&out), expected, "{tier:?}");
    }
    refused(
        &run_image(&image, VM_TIERS[1], &["--deny-capability", "plugins"]),
        "package `vm-fixture`: the sandbox does not grant the capability `plugins`",
    );
    let pure = &["--capabilities", "pure"];
    refused(
        &run_image(&image, VM_TIERS[1], pure),
        "does not grant the capability `plugins`",
    );
    let allowed = [pure.as_slice(), &["--allow-capability", "plugins"]].concat();
    let out = run_image(&image, VM_TIERS[1], &allowed);
    assert_eq!(stdout(&out), PREPARED, "{}", stderr(&out));
}

#[test]
fn an_image_without_a_plugin_keeps_to_its_capabilities() {
    let app = fixture("vm-extensions-image-capability");
    let manifest = app.join("flick.toml");
    let text = fs::read_to_string(&manifest).expect("manifest");
    let alone = text.replace("vm-fixture = { path = \"plugin\" }\n", "");
    fs::write(manifest, alone).expect("manifest");
    fs::write(
        app.join("src/App/Main.fl"),
        "module App.Main exposing (main)

import File

main : Unit ->{Async} Unit
let main () =
  provide File.node {
    try File.write_text \"marker\" \"ran\" with
    | File.WriteError _ -> ()
  }
",
    )
    .expect("main");
    let image = image(&app);
    let marker = image.with_file_name("marker");
    for tier in VM_TIERS {
        let out = run_image(&image, tier, &["--deny-capability", "fs"]);
        let err = stderr(&out);
        assert!(!out.status.success(), "{tier:?}: {err}");
        assert!(err.contains("capability `fs`"), "{tier:?}: {err}");
        assert!(!marker.exists(), "{tier:?}: the write ran");
        let out = run_image(&image, tier, &[]);
        assert!(out.status.success(), "{tier:?}: {}", stderr(&out));
        fs::remove_file(&marker).expect("the write ran");
    }
}

#[test]
fn an_image_whose_plugin_was_changed_is_refused() {
    let image = image(&fixture("vm-extensions-image-tampered"));
    let mut bytes = fs::read(&image).expect("image");
    let at = (bytes.windows(7))
        .rposition(|w| w == b"hello, ")
        .expect("the component is in the image");
    bytes[at..at + 7].copy_from_slice(b"howdy, ");
    fs::write(&image, bytes).expect("image");
    let out = run_image(&image, VM_TIERS[1], &[]);
    let err = stderr(&out);
    assert!(!out.status.success(), "{err}");
    assert_eq!(stdout(&out), "");
    assert!(
        err.contains("the VM plugin of package `vm-fixture` does not match its pin"),
        "{err}"
    );
}

#[test]
fn an_image_of_an_older_format_asks_for_a_rebuild() {
    let image = image(&fixture("vm-extensions-image-old"));
    let mut bytes = fs::read(&image).expect("image");
    bytes[4..8].copy_from_slice(&2_u32.to_le_bytes());
    fs::write(&image, bytes).expect("image");
    let out = run_image(&image, VM_TIERS[1], &[]);
    let err = stderr(&out);
    assert!(!out.status.success(), "{err}");
    assert!(err.contains("format version 2 (expected 3)"), "{err}");
    assert!(err.contains("Rebuild the image"), "{err}");
}

#[test]
fn a_build_checks_the_component_and_never_reuses_the_image_of_another() {
    let app = fixture("vm-extensions-image-rebuilt");
    image(&app);
    let component = app.join("plugin/package/component.wasm");
    let mut bytes = fs::read(&component).expect("component");
    let at = (bytes.windows(7))
        .position(|w| w == b"hello, ")
        .expect("the greeting is data of the component");
    bytes[at..at + 7].copy_from_slice(b"howdy, ");
    ship(&app, &bytes, |_| {});
    let out = run_image(&image(&app), VM_TIERS[1], &[]);
    assert_eq!(
        stdout(&out),
        PREPARED.replace("hello", "howdy"),
        "{}",
        stderr(&out)
    );

    tamper(&app);
    refused(
        &flick_in(&app, &["build", "--target", "vm", "--out-dir", "dist"]),
        "package `vm-fixture`: VM plugin `vm_fixture` does not match its pin",
    );
}

#[test]
fn routes_without_plugins_refuse_the_package() {
    let app = fixture("vm-extensions-session");
    names_the_package(&flick_in(&app, &["repl", "--eval", "1 + 1"]));
    names_the_package(&flick_in(&app, &["run", "--target", "vm", "--attach"]));
    names_the_package(&run_image(&image(&app), &[], &["--attach"]));
    names_the_package(&flick_in(
        &app,
        &["build", "--target", "vm", "--runtime", "mobile"],
    ));
    names_the_package(&flick_in(
        &app,
        &["build", "--target", "vm", "--store", "store"],
    ));
    ensure_flick_vm_bin();
    names_the_package(&flick_in(&app, &["build", "--target", "vm", "--exe"]));
    assert!(!app.join("store").exists(), "nothing is pinned");
}

#[test]
fn a_locked_install_reports_a_rebuilt_component() {
    let app = fixture("vm-extensions-lock");
    // a compiler plugin of the same package has an entry of its own
    let manifest = app.join("plugin/flick.toml");
    let text = fs::read_to_string(&manifest).expect("manifest");
    let both = "vm-plugin = \"package\"\nplugin = \"compiler.wasm\"";
    fs::write(manifest, text.replace("vm-plugin = \"package\"", both)).expect("manifest");
    fs::write(app.join("plugin/compiler.wasm"), b"\0asm").expect("component");

    let installed = flick_in(&app, &["install"]);
    assert!(installed.status.success(), "{}", stderr(&installed));
    let lock = fs::read_to_string(app.join("flick.lock")).expect("lock");
    assert!(lock.contains("[[plugin]]"), "{lock}");
    assert!(lock.contains("[[vm-plugin]]"), "{lock}");
    let locked = || flick_in(&app, &["install", "--locked"]);
    assert!(locked().status.success(), "{}", stderr(&locked()));

    let bytes = fs::read(app.join("plugin/package/component.wasm")).expect("component");
    ship(&app, &[&bytes[..], b"\0\x02\x01x"].concat(), |_| {});
    let out = locked();
    assert!(!out.status.success());
    assert!(
        stderr(&out).contains("the component of the VM plugin of `vm-fixture` is not the one"),
        "{}",
        stderr(&out)
    );
    assert_eq!(
        fs::read_to_string(app.join("flick.lock")).expect("lock"),
        lock,
        "`--locked` writes nothing"
    );
    assert!(flick_in(&app, &["install"]).status.success());
    assert!(locked().status.success(), "{}", stderr(&locked()));
}
