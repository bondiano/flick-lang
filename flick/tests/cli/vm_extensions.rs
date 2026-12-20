//! `flick run --target vm` links the VM plugin a package ships, `[package]
//! vm-plugin`: the apps of `vm/tests/plugin-fixture` and
//! `vm/tests/plugin-bytes` depend on their packages by path. Each run links one instance before `main` starts,
//! with native C FFI denied; a package whose component fails a check is
//! refused before the program prints anything.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Output;

use sha2::{Digest, Sha256};

use crate::common::flick_in;
use crate::vm::{VM_TIERS, stderr, stdout};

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
        pin["vm_plugin_api"]["minimum"] = "0.2.0".into();
        pin["vm_plugin_api"]["maximum_exclusive"] = "0.3.0".into();
    });
    refused(
        &run(&app, VM_TIERS[0], &[]),
        "it speaks flick:vm-plugin [0.2.0, 0.3.0), this VM 0.1.0",
    );
}

#[test]
fn a_component_of_another_world_is_refused() {
    let app = fixture("vm-extensions-world");
    ship(&app, &wat::parse_str("(component)").expect("WAT"), |_| {});
    refused(
        &run(&app, VM_TIERS[0], &[]),
        "package `vm-fixture`: VM plugin `vm_fixture` is not a `flick:vm-plugin` component: \
         it exports no `flick:vm-plugin/runtime@0.1.0`",
    );
}

#[test]
fn a_component_that_imports_anything_is_refused() {
    let app = fixture("vm-extensions-import");
    let wat = r#"(component
      (import "wasi:cli/environment@0.2.0" (instance))
      (instance $runtime)
      (export "flick:vm-plugin/runtime@0.1.0" (instance $runtime)))"#;
    ship(&app, &wat::parse_str(wat).expect("WAT"), |_| {});
    refused(
        &run(&app, VM_TIERS[0], &[]),
        "package `vm-fixture`: VM plugin `vm_fixture` imports `wasi:cli/environment@0.2.0`, \
         which the VM does not grant",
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
fn an_image_run_refuses_capability_options_it_cannot_apply() {
    let app = fixture("vm-extensions-image");
    let built = flick_in(&app, &["build", "--target", "vm", "--out-dir", "dist"]);
    assert!(built.status.success(), "{}", stderr(&built));
    let image = fs::read_dir(app.join("dist"))
        .expect("dist")
        .map(|entry| entry.expect("entry").path())
        .find(|path| path.extension().is_some_and(|ext| ext == "fvm"))
        .expect("an image");
    let image = image.to_str().expect("UTF-8 path");
    let out = flick_in(
        &app,
        &["run", "--target", "vm", image, "--deny-capability", "ffi"],
    );
    assert!(!out.status.success());
    let err = stderr(&out);
    assert!(err.contains("FLICK-P012"), "{err}");
    assert!(err.contains("do not apply to a `.fvm` image yet"), "{err}");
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
