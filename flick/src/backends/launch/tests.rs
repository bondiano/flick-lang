use crate::static_areas::StaticAreas;

use super::{FILE, artifact, command, seal, validate};
use crate::artifact::Artifact;
use crate::backends::{packages, runtimes};
use flick_backend::{
    ArtifactKind, BackendId, BackendPin, BuildResult, Environment, Launch, LaunchKind, Mode,
    OptionValue, Profile, TargetRequest, sha256,
};
use std::collections::BTreeSet;
use std::path::Path;
use std::{env, fs, process};

/// The record of a debug build of `result`.
fn record(pin: &BackendPin, result: &BuildResult) -> Result<Artifact, String> {
    let target = TargetRequest {
        backend_api: flick_backend::VERSION.into(),
        ir_version: flick_ir::VERSION.into(),
        language_version: "test".into(),
        runtime_abis: vec![],
        environment: Environment {
            backend: "test".into(),
            platform: "default".into(),
        },
        tags: vec![],
        host_package: None,
        profile: Profile::Debug,
        mode: Mode::WholeProgram,
        required_capabilities: vec![],
        options: vec![],
    };
    let none = BTreeSet::new();
    artifact(pin, ("program", &target), result, &none, StaticAreas::new())
}

#[test]
fn a_kept_build_is_taken_only_with_every_file_of_its_record() {
    let pin = BackendPin {
        identity: BackendId {
            id: "test/files".into(),
            version: "1.0.0".into(),
        },
        sha256: sha256(b"component"),
    };
    let result = BuildResult {
        artifacts: vec![],
        steps: vec![],
        runtime_dependencies: vec![],
        launches: vec![],
        diagnostics: vec![],
    };
    let file = |path: &str, text: &str| Artifact::source(path.into(), text.into());
    let mut files = vec![
        file("b.js", "two"),
        record(&pin, &result).expect("a record"),
        file("a.js", "one"),
    ];
    let accepted = |files: &[Artifact]| validate(files, &pin, &[], &[]).is_ok();
    assert!(!accepted(&files), "a record without its files");
    seal(&mut files).expect("sealed");
    assert!(accepted(&files));
    let changed = |change: &dyn Fn(&mut Vec<Artifact>)| {
        let mut files = files.clone();
        change(&mut files);
        files
    };
    assert!(!accepted(&changed(&|files| files[0].contents[0] ^= 1)));
    assert!(!accepted(&changed(&|files| files[0].path = "c.js".into())));
    let kind = ArtifactKind::Executable;
    assert!(!accepted(&changed(&|files| files[0].kind = kind)));
    assert!(!accepted(&changed(&|files| drop(files.pop()))));
    assert!(!accepted(&changed(&|files| files.push(file("c.js", "")))));
    assert!(accepted(&changed(&|files| files.reverse())), "no order");
}

fn installed_rt(root: &Path) -> Vec<flick_backend::RuntimeDependency> {
    let backend = packages::tests::js();
    let options = [
        OptionValue {
            key: "option.runtime".into(),
            value: "rt".into(),
        },
        OptionValue {
            key: "root".into(),
            value: packages::canonical_slashed(root),
        },
    ];
    packages::report(&*backend, root, &[], &options)
        .expect("runtime pin")
        .runtime
}

#[test]
fn a_launch_rechecks_the_content_pin_of_its_runtime_dependencies() {
    let root = env::temp_dir().join(format!("flick-launch-runtime-{}", process::id()));
    let _ = fs::remove_dir_all(&root);
    let kernel = root.join("node_modules/@flick-lang/runtime");
    fs::create_dir_all(kernel.join("dist")).expect("runtime");
    fs::write(
        kernel.join("package.json"),
        r#"{"name":"@flick-lang/runtime","version":"0.1.0"}"#,
    )
    .expect("manifest");
    fs::write(kernel.join("dist/index.js"), "first").expect("original runtime");
    let runtimes = installed_rt(&root);
    let pin = BackendPin {
        identity: BackendId {
            id: "test/executable".into(),
            version: "1.0.0".into(),
        },
        sha256: sha256(b"component"),
    };
    runtimes::loaded(&pin, &packages::tests::js());
    let result = BuildResult {
        artifacts: vec![flick_backend::Artifact {
            id: "main".into(),
            path: "entry".into(),
            kind: flick_backend::ArtifactKind::Executable,
            bytes: vec![],
        }],
        steps: vec![],
        runtime_dependencies: runtimes,
        launches: vec![Launch {
            name: "main".into(),
            kind: LaunchKind::Run,
            artifact: "main".into(),
            runtime: None,
            runtime_arguments: vec![],
            arguments: vec![],
            environment: vec![],
        }],
        diagnostics: vec![],
    };
    let manifest = record(&pin, &result).expect("manifest");
    fs::write(root.join(FILE), manifest.contents).expect("launch metadata");
    command(&root, &pin, LaunchKind::Run, "main").expect("matching runtime");
    fs::write(kernel.join("dist/index.js"), "changed")
        .expect("change runtime without changing version");
    let error = command(&root, &pin, LaunchKind::Run, "main").expect_err("a stale runtime pin");
    assert!(error.contains("runtime dependency"), "{error}");
    fs::remove_dir_all(root).expect("cleanup");
}

#[test]
fn a_launch_may_run_the_output_of_a_step() {
    let pin = BackendPin {
        identity: BackendId {
            id: "test/steps".into(),
            version: "1.0.0".into(),
        },
        sha256: sha256(b"component"),
    };
    let result = BuildResult {
        artifacts: vec![],
        steps: vec![flick_backend::ToolchainStep {
            id: "link".into(),
            dependencies: vec![],
            toolchain: flick_backend::Toolchain {
                id: "go".into(),
                version: "1.23.0".into(),
                sha256: "0".repeat(64),
            },
            arguments: vec![],
            environment: vec![],
            inputs: vec![],
            outputs: vec![flick_backend::StepOutput {
                id: "exe:main".into(),
                path: "flick-main".into(),
                kind: flick_backend::ArtifactKind::Executable,
            }],
        }],
        runtime_dependencies: vec![],
        launches: vec![Launch {
            name: "main".into(),
            kind: LaunchKind::Run,
            artifact: "exe:main".into(),
            runtime: None,
            runtime_arguments: vec![],
            arguments: vec![],
            environment: vec![],
        }],
        diagnostics: vec![],
    };
    let manifest = record(&pin, &result).expect("a launch of a step output");
    assert_eq!(
        super::run_paths(&[manifest], &pin),
        [("main".to_owned(), "flick-main".to_owned())]
    );
}

#[test]
fn runtime_pins_are_checked_from_nested_importers() {
    let root = env::temp_dir().join(format!("flick-launch-shadow-{}", process::id()));
    let _ = fs::remove_dir_all(&root);
    let kernel = root.join("node_modules/@flick-lang/runtime");
    fs::create_dir_all(kernel.join("dist")).expect("kernel");
    fs::create_dir_all(root.join("Suite")).expect("module directory");
    fs::write(
        kernel.join("package.json"),
        r#"{"name":"@flick-lang/runtime","version":"0.1.0"}"#,
    )
    .expect("manifest");
    fs::write(kernel.join("dist/index.js"), "pinned runtime").expect("runtime");
    let pin = BackendPin {
        identity: BackendId {
            id: "test/shadow".into(),
            version: "1.0.0".into(),
        },
        sha256: sha256(b"component"),
    };
    runtimes::loaded(&pin, &packages::tests::js());
    let result = BuildResult {
        artifacts: vec![flick_backend::Artifact {
            id: "entry".into(),
            path: "Suite/Entry.js".into(),
            kind: flick_backend::ArtifactKind::Executable,
            bytes: vec![],
        }],
        steps: vec![],
        runtime_dependencies: installed_rt(&root),
        launches: vec![Launch {
            name: "main".into(),
            kind: LaunchKind::Run,
            artifact: "entry".into(),
            runtime: None,
            runtime_arguments: vec![],
            arguments: vec![],
            environment: vec![],
        }],
        diagnostics: vec![],
    };
    fs::write(
        root.join(FILE),
        record(&pin, &result).expect("manifest").contents,
    )
    .expect("launch metadata");
    command(&root, &pin, LaunchKind::Run, "main").expect("matching resolution");
    let shadow = root.join("Suite/node_modules/@flick-lang/runtime");
    fs::create_dir_all(shadow.join("dist")).expect("shadow runtime");
    fs::copy(kernel.join("package.json"), shadow.join("package.json")).expect("same version");
    fs::write(shadow.join("dist/index.js"), "unapproved runtime").expect("shadow bytes");
    let error = command(&root, &pin, LaunchKind::Run, "main")
        .expect_err("nested importer resolves a different runtime");
    assert!(error.contains("runtime dependency"), "{error}");
    fs::remove_dir_all(root).expect("cleanup");
}

/// `flick run` and `flick test` launch from a directory under `.flick` of
/// a project with no `.git` ancestor: its runtime is still found in the
/// project's own `node_modules`.
#[test]
fn a_launch_below_a_standalone_project_finds_its_runtime() {
    let project = env::temp_dir().join(format!("flick-launch-standalone-{}", process::id()));
    let _ = fs::remove_dir_all(&project);
    fs::create_dir_all(&project).expect("project");
    fs::write(project.join("flick.toml"), "[package]\nname = \"app\"\n").expect("manifest");
    let kernel = project.join("node_modules/@flick-lang/runtime");
    fs::create_dir_all(kernel.join("dist")).expect("runtime");
    fs::write(
        kernel.join("package.json"),
        r#"{"name":"@flick-lang/runtime","version":"0.1.0"}"#,
    )
    .expect("runtime manifest");
    fs::write(kernel.join("dist/index.js"), "runtime").expect("runtime");
    let pin = BackendPin {
        identity: BackendId {
            id: "test/standalone".into(),
            version: "1.0.0".into(),
        },
        sha256: sha256(b"component"),
    };
    runtimes::loaded(&pin, &packages::tests::js());
    let result = BuildResult {
        artifacts: vec![flick_backend::Artifact {
            id: "main".into(),
            path: "entry".into(),
            kind: flick_backend::ArtifactKind::Executable,
            bytes: vec![],
        }],
        steps: vec![],
        runtime_dependencies: installed_rt(&project),
        launches: vec![Launch {
            name: "main".into(),
            kind: LaunchKind::Run,
            artifact: "main".into(),
            runtime: None,
            runtime_arguments: vec![],
            arguments: vec![],
            environment: vec![],
        }],
        diagnostics: vec![],
    };
    let manifest = record(&pin, &result).expect("manifest");
    for generation in [project.join(".flick/run/1-1"), project.join(".flick/test")] {
        fs::create_dir_all(&generation).expect("generation");
        fs::write(generation.join(FILE), &manifest.contents).expect("launch metadata");
        if let Err(error) = command(&generation, &pin, LaunchKind::Run, "main") {
            panic!("{}: {error}", generation.display());
        }
    }
    fs::remove_dir_all(project).expect("cleanup");
}
