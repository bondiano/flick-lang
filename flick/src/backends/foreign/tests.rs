#[cfg(unix)]
use std::env;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt as _;
use std::path::Path;
use std::{fs, process};

use flick_backend::host::runtime::Cancellation;
use flick_backend::host::{Budget, WasmBackend};
use flick_backend::{BackendPin, sha256};
#[cfg(unix)]
use flick_core::project::{Foreign, Project, config};
#[cfg(unix)]
use flick_core::source::SourceMap;

use super::{cached, package_patterns, patterns_path};
#[cfg(unix)]
use super::{check_runtime_with, doctor_packages, foreign};
use crate::component;

fn js_pin() -> (BackendPin, Vec<u8>) {
    let package = Path::new(env!("CARGO_MANIFEST_DIR")).join("../backends/js/package");
    let pin = serde_json::from_slice(&fs::read(package.join("backend.json")).expect("pin"))
        .expect("JSON");
    (
        pin,
        fs::read(package.join("component.wasm")).expect("component"),
    )
}

fn js(cancel: Cancellation) -> WasmBackend {
    let (pin, bytes) = js_pin();
    let engine = component::engine().expect("an engine");
    WasmBackend::load_with_cancellation(engine, pin, &bytes, Budget::default(), cancel)
        .expect("the JS component loads")
}

/// A `package-files` call that fails, here by cancellation, leaves no cached
/// answer behind, so the next run asks the backend again and sees its packages.
#[test]
fn a_failed_package_files_call_is_not_kept() {
    let engine = component::engine().expect("an engine");
    let mut pin = js_pin().0;
    // a digest of its own keeps this test's entry apart from the real store's
    pin.sha256 = sha256(format!("failed package files {}", process::id()).as_bytes());
    let path = patterns_path(&pin.sha256).expect("a store");
    let _ = fs::remove_file(&path);

    let cancel = Cancellation::new(engine);
    let cancelled = js(cancel.clone());
    cancel.cancel();
    assert!(cancelled.try_package_files().is_err());
    assert_eq!(package_patterns(&pin, &cancelled), None);
    assert!(
        !path.exists(),
        "a failed call was cached as the backend's answer"
    );

    let live = js(Cancellation::new(engine));
    let patterns = package_patterns(&pin, &live).expect("the JS backend answers");
    assert!(!patterns.is_empty(), "the JS backend reads package.json");
    assert_eq!(cached(&pin.sha256), Some(patterns));
    fs::remove_file(path).expect("cleanup");
}

/// A file that cannot be read is no missing one: the project is told, also by
/// a process that read the file before, and the next analysis reads it again.
/// Its length and time stay what they were.
#[cfg(unix)]
#[test]
fn a_package_file_that_cannot_be_read_is_not_a_missing_one() {
    let at = env::temp_dir().join(format!("flick-unread-package-{}", process::id()));
    let _ = fs::remove_dir_all(&at);
    let toml = "schema-version = 1\n[project]\nkind = \"lib\"\n[build]\ntarget = \"js\"\n";
    let config_file = SourceMap::default().add("flick.toml", toml);
    let said = |foreign: &Foreign| -> Vec<String> {
        (foreign.diagnostics.iter())
            .map(|d| d.message.clone())
            .collect()
    };
    // the manifest, a package's, the directory of the packages, and one of a
    // scope, which has none and may still be entered
    let unread = [
        ("package.json", 0o000),
        ("node_modules/left/package.json", 0o000),
        ("node_modules", 0o000),
        ("node_modules/@scope", 0o100),
    ];
    let cases = (unread.into_iter()).flat_map(|path| [(path, false), (path, true)]);
    for (case, ((path, mode), read_before)) in cases.enumerate() {
        // what an earlier analysis of a project read is kept
        let root = at.join(case.to_string());
        let left = root.join("node_modules/left");
        fs::create_dir_all(&left).expect("dir");
        fs::create_dir(root.join("node_modules/@scope")).expect("dir");
        let manifest = r#"{"name":"demo","dependencies":{"left":"1"}}"#;
        fs::write(root.join("package.json"), manifest).expect("write");
        let manifest = r#"{"name":"left","version":"1.0.0","flick":{"source-dir":"src"}}"#;
        fs::write(left.join("package.json"), manifest).expect("write");
        let path = root.join(path);
        let project = Project {
            root,
            config: config::parse(toml, config_file).expect("valid config"),
            config_file,
            workspace: None,
        };
        let shown = format!("{} {read_before}", path.display());
        let readable = || {
            let read = foreign(&project);
            assert_eq!(read.name.as_deref(), Some("demo"), "{shown}");
            assert_eq!(said(&read), Vec::<String>::new(), "{shown}");
            let installed: Vec<_> = (read.packages.iter().map(|p| &p.version)).collect();
            assert_eq!(installed, [&Some("1.0.0".to_owned())], "{shown}");
        };
        if read_before {
            readable();
        }
        let usual = fs::metadata(&path).expect("made").permissions();
        fs::set_permissions(&path, fs::Permissions::from_mode(mode)).expect("mode");
        // the super-user reads everything
        let refused = fs::File::open(&path).is_err();
        let unread = said(&foreign(&project));
        fs::set_permissions(&path, usual).expect("mode");
        if refused {
            assert!(
                matches!(&unread[..], [one] if one.contains("cannot read")),
                "{shown}: {unread:?}"
            );
        }
        readable();
    }
    fs::remove_dir_all(at).expect("cleanup");
}

/// `flick doctor` and the check of the runtime say it too, instead of finding
/// nothing wrong.
#[cfg(unix)]
#[test]
fn a_package_file_that_cannot_be_read_is_a_problem_of_the_runtime_and_the_doctor() {
    let root = env::temp_dir().join(format!("flick-unread-doctor-{}", process::id()));
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(&root).expect("dir");
    let manifest = root.join("package.json");
    fs::write(&manifest, r#"{"name":"demo"}"#).expect("write");
    fs::set_permissions(&manifest, fs::Permissions::from_mode(0o000)).expect("mode");
    // the super-user reads everything
    if fs::File::open(&manifest).is_err() {
        let backend = js(Cancellation::new(component::engine().expect("an engine")));
        let lines = doctor_packages(&backend, &root);
        assert!(
            matches!(&lines[..], [(Some(false), _, why)] if why.contains("cannot read")),
            "{lines:?}"
        );
        let problem = check_runtime_with(&backend, &root, &[]).map(|d| d.message);
        assert!(
            (problem.as_deref()).is_some_and(|why| why.contains("cannot read")),
            "{problem:?}"
        );
    }
    fs::remove_dir_all(root).expect("cleanup");
}
