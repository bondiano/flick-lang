use std::fs;
use std::path::Path;
use std::process::Command;

use flick_backend::BackendPin;
use flick_core::project::lock::{Lock, LockedBackend};
use serde_json::Value;
use sha2::{Digest, Sha256};

use crate::common::{APP, project};

fn write_lock(app: &Path, installation: &Path) {
    let backends = ["js", "go"].map(|target| {
        let package = installation.join(target).join("package");
        let pin: BackendPin = serde_json::from_slice(
            &fs::read(package.join("backend.json")).expect("read installed pin"),
        )
        .expect("decode installed pin");
        LockedBackend {
            id: pin.identity.id,
            version: pin.identity.version,
            sha256: pin.sha256,
            url: package
                .join("component.wasm")
                .to_str()
                .expect("UTF-8 component path")
                .to_owned(),
        }
    });
    let lock = Lock {
        backends: backends.to_vec(),
        ..Default::default()
    };
    fs::write(app.join("flick.lock"), lock.render()).expect("write project lock");
}

#[test]
#[ignore = "needs Go"]
fn a_js_component_revision_invalidates_only_js_builds() {
    let source = "module App.Main exposing (main)\n\nimport Host\nimport Platform\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line \"hello\"\n";
    let app = project(
        "component_revision_app",
        &[("flick.toml", APP), ("src/App/Main.fl", source)],
    );
    let installation = project("component_revision_backends", &[]);
    let official = Path::new(env!("CARGO_MANIFEST_DIR")).join("../backends");
    for id in ["js", "go"] {
        let package = installation.join(id).join("package");
        fs::create_dir_all(&package).expect("backend installation");
        for file in ["backend.json", "component.wasm"] {
            fs::copy(
                official.join(id).join("package").join(file),
                package.join(file),
            )
            .expect("copy installed component");
        }
    }
    write_lock(&app, &installation);
    let build = |target: &str| {
        let output = Command::new(env!("CARGO_BIN_EXE_flick"))
            .args([
                "build",
                "--target",
                target,
                "--out-dir",
                &format!("dist-{target}"),
                "--timings",
            ])
            .current_dir(&app)
            .env("FLICK_BACKENDS_INDEX", installation.join("offline-index"))
            .env("FLICK_STORE", installation.join("store"))
            .output()
            .expect("build");
        let log = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{log}");
        log.contains("backend generate #1: guest call") || log.contains("backend units: generate")
    };
    assert!(build("js"));
    assert!(build("go"));
    assert!(!build("js"));
    assert!(!build("go"));
    let go_mod = app.join("dist-go/go/main/go.mod");
    let original = fs::read(&go_mod).expect("compiled Go module");
    let package = installation.join("js/package");
    let mut component = fs::read(package.join("component.wasm")).expect("JS component");
    // A named WebAssembly custom section changes the real component digest
    // while preserving its declared backend version, contract and behavior.
    component.extend_from_slice(b"\x00\x09\x08revision");
    let mut pin: Value =
        serde_json::from_slice(&fs::read(package.join("backend.json")).expect("read JS pin"))
            .expect("parse JS pin");
    pin["sha256"] = format!("{:x}", Sha256::digest(&component)).into();
    fs::write(package.join("component.wasm"), component).expect("update JS component");
    fs::write(
        package.join("backend.json"),
        serde_json::to_vec(&pin).expect("serialize pin"),
    )
    .expect("update JS pin");

    write_lock(&app, &installation);
    assert!(build("js"), "a different component must emit again");
    assert!(!build("js"));
    fs::remove_file(&go_mod).expect("require restoration of an independent artifact");
    assert!(
        !build("go"),
        "the compatible Go unit must restore without emission"
    );
    assert_eq!(fs::read(go_mod).expect("restored Go module"), original);

    fs::write(
        app.join("flick.toml"),
        format!("{APP}\n[plugins.pairs]\nfs-read = [\"flick.lock\"]\n"),
    )
    .expect("grant access to the lockfile");
    assert!(build("go"));
    assert!(!build("go"));
    let lock = app.join("flick.lock");
    let mut raw = fs::read(&lock).expect("raw project lock");
    raw.extend_from_slice(b"# observed by the plugin\n");
    fs::write(lock, raw).expect("edit observed lockfile");
    assert!(
        build("go"),
        "a plugin may observe the actual lockfile bytes"
    );
}
