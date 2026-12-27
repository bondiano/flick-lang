use std::collections::BTreeMap;
use std::path::Path;
use std::{env, fs, process};

use flick_backend::host::runtime::Cancellation;
use flick_backend::{
    Artifact, ArtifactKind, BuildResult, InputRef, OptionValue, StepOutput, Toolchain,
    ToolchainStep, sha256,
};

use super::tests::script;
use super::{Tool, adapter_by_id, authorize, authorize_launch_parts};
use crate::backends::execute::{self, Reads};
use crate::component;

#[test]
fn llvm_version_parsers_handle_upstream_and_vendor_banners() {
    let opt = adapter_by_id("opt").expect("opt adapter");
    let llc = adapter_by_id("llc").expect("llc adapter");
    let ar = adapter_by_id("llvm-ar").expect("llvm-ar adapter");
    let profdata = adapter_by_id("llvm-profdata").expect("llvm-profdata adapter");
    let clang = adapter_by_id("clang").expect("clang adapter");
    let wasm_ld = adapter_by_id("wasm-ld").expect("wasm-ld adapter");

    let llvm_banner = "LLVM (http://llvm.org/):\n  LLVM version 23.1.3\n  Optimized build.\n";
    assert_eq!((opt.parse)(llvm_banner).as_deref(), Some("23.1.3"));
    assert_eq!((llc.parse)(llvm_banner).as_deref(), Some("23.1.3"));
    assert_eq!((ar.parse)(llvm_banner).as_deref(), Some("23.1.3"));
    assert_eq!((profdata.parse)(llvm_banner).as_deref(), Some("23.1.3"));
    assert_eq!(
        (opt.parse)("  LLVM version 21.1.8git\n").as_deref(),
        Some("21.1.8")
    );
    assert_eq!((opt.parse)("not llvm\n"), None);

    assert_eq!(
        (clang.parse)("clang version 23.1.3\nTarget: x86_64-unknown-linux-gnu\n").as_deref(),
        Some("23.1.3")
    );
    assert_eq!(
        (clang.parse)("Ubuntu clang version 21.1.8-1ubuntu1\n").as_deref(),
        Some("21.1.8")
    );
    assert_eq!(
        (clang.parse)("Apple clang version 17.0.0 (clang-1700.0.13.3)\n").as_deref(),
        Some("17.0.0")
    );
    assert_eq!((clang.parse)("gcc (GCC) 14.2.0\n"), None);

    assert_eq!((wasm_ld.parse)("LLD 23.1.3\n").as_deref(), Some("23.1.3"));
    assert_eq!(
        (wasm_ld.parse)("LLD 21.1.8 (compatible with GNU linkers)\n").as_deref(),
        Some("21.1.8")
    );
    assert_eq!((wasm_ld.parse)("GNU ld 2.42\n"), None);
}

#[test]
fn llvm_step_and_launch_authorization_restricts_env_and_args() {
    let make_step = |id: &str, key: &str, value: &str| ToolchainStep {
        id: "compile".into(),
        dependencies: vec![],
        toolchain: Toolchain {
            id: id.into(),
            version: "23.1.3".into(),
            sha256: "0".repeat(64),
        },
        arguments: vec![],
        environment: vec![OptionValue {
            key: key.into(),
            value: value.into(),
        }],
        inputs: vec![],
        outputs: vec![],
    };

    assert!(authorize(&make_step("clang", "NIX_HARDENING_ENABLE", "")).is_ok());
    assert!(authorize(&make_step("clang", "LD_PRELOAD", "/tmp/evil.so")).is_err());
    for id in ["opt", "llc", "wasm-ld", "llvm-ar", "llvm-profdata"] {
        assert!(authorize(&make_step(id, "NIX_HARDENING_ENABLE", "")).is_err());
        assert!(authorize(&make_step(id, "LD_PRELOAD", "/tmp/evil.so")).is_err());
        let pin = Toolchain {
            id: id.into(),
            version: "23.1.3".into(),
            sha256: "0".repeat(64),
        };
        assert!(authorize_launch_parts(Some(&pin), &["-O2".into()], &[]).is_err());
    }
}

#[test]
fn llvm_mismatched_pin_is_rejected_before_execution() {
    let root = env::temp_dir().join(format!("flick-llvm-pin-{}", process::id()));
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(&root).expect("directory");
    for (id, body, ver) in [
        ("opt", "printf '  LLVM version 23.1.3\\n'", "23.1.3"),
        ("llc", "printf '  LLVM version 23.1.3\\n'", "23.1.3"),
        ("clang", "printf 'clang version 23.1.3\\n'", "23.1.3"),
        ("wasm-ld", "printf 'LLD 23.1.3\\n'", "23.1.3"),
    ] {
        let path = root.join(id);
        let text = format!("#!/bin/sh\nprintf x > \"$0.ran\"\n{body}\n");
        script(&path, text.as_bytes(), 0o755);
        let mut pin = Toolchain {
            id: id.into(),
            version: ver.into(),
            sha256: sha256(b"wrong"),
        };
        let adapter = adapter_by_id(id).expect("adapter");
        assert!(Tool::at(&path, adapter, Some(&pin)).is_err());
        assert!(
            !root.join(format!("{id}.ran")).exists(),
            "unpinned {id} must not execute"
        );
        pin.sha256 = sha256(text.as_bytes());
        let tool = Tool::at(&path, adapter, Some(&pin)).expect("matching pin");
        assert_eq!(tool.pin, pin);
    }
    fs::remove_dir_all(root).expect("cleanup");
}

fn llvm_step(
    id: &str,
    deps: &[&str],
    pin: &Toolchain,
    args: &[&str],
    input: &str,
    out: (&str, &str, ArtifactKind),
) -> ToolchainStep {
    ToolchainStep {
        id: id.into(),
        dependencies: deps.iter().map(|&d| d.to_owned()).collect(),
        toolchain: pin.clone(),
        arguments: args.iter().map(|&a| a.to_owned()).collect(),
        environment: vec![],
        inputs: vec![InputRef::Artifact(input.into())],
        outputs: vec![StepOutput {
            id: out.0.into(),
            path: out.1.into(),
            kind: out.2,
        }],
    }
}

fn run_native_elf_dag(tools: &[Tool; 4], out: &Path, cancel: &Cancellation) {
    let ir = b"define dso_local i32 @main() {\nentry:\n  ret i32 42\n}\n".to_vec();
    let result = BuildResult {
        artifacts: vec![Artifact {
            id: "ir".into(),
            path: "main.ll".into(),
            kind: ArtifactKind::Source,
            bytes: ir,
        }],
        steps: vec![
            llvm_step(
                "verify-opt",
                &[],
                &tools[0].pin,
                &["-passes=verify,default<O2>", "main.ll", "-o", "main.bc"],
                "ir",
                ("bc", "main.bc", ArtifactKind::Object),
            ),
            llvm_step(
                "codegen",
                &["verify-opt"],
                &tools[1].pin,
                &[
                    "-relocation-model=pic",
                    "-O2",
                    "-filetype=obj",
                    "main.bc",
                    "-o",
                    "main.o",
                ],
                "bc",
                ("obj", "main.o", ArtifactKind::Object),
            ),
            llvm_step(
                "link",
                &["codegen"],
                &tools[2].pin,
                &["main.o", "-o", "app"],
                "obj",
                ("exe", "app", ArtifactKind::Executable),
            ),
        ],
        runtime_dependencies: vec![],
        launches: vec![],
        diagnostics: vec![],
    };
    let outputs = match execute::run(
        &result,
        &[0, 1, 2],
        &BTreeMap::new(),
        &Reads::new(),
        tools,
        out,
        cancel,
    ) {
        Ok(outputs) => outputs,
        Err(execute::Failure::Step(why) | execute::Failure::Toolchain { message: why, .. }) => {
            panic!("native LLVM DAG failed: {why}")
        }
        Err(execute::Failure::Cancelled) => panic!("native LLVM DAG unexpectedly cancelled"),
    };
    let exe_art = outputs.last().expect("executable artifact");
    assert_eq!(exe_art.kind, ArtifactKind::Executable);
    let exe_path = out.join("app");
    fs::write(&exe_path, &exe_art.contents).expect("write exe");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&exe_path, fs::Permissions::from_mode(0o755)).expect("chmod");
    }
    let status = process::Command::new(&exe_path)
        .status()
        .expect("run built native executable");
    assert_eq!(status.code(), Some(42));
}

fn run_wasm32_dag(tools: &[Tool; 4], out: &Path, cancel: &Cancellation) {
    let ir = b"target triple = \"wasm32-unknown-unknown\"\ndefine i32 @add(i32 %a, i32 %b) {\nentry:\n  %r = add i32 %a, %b\n  ret i32 %r\n}\n".to_vec();
    let result = BuildResult {
        artifacts: vec![Artifact {
            id: "ir".into(),
            path: "mod.ll".into(),
            kind: ArtifactKind::Source,
            bytes: ir,
        }],
        steps: vec![
            llvm_step(
                "opt",
                &[],
                &tools[0].pin,
                &["-passes=verify,default<O2>", "mod.ll", "-o", "mod.bc"],
                "ir",
                ("bc", "mod.bc", ArtifactKind::Object),
            ),
            llvm_step(
                "llc",
                &["opt"],
                &tools[1].pin,
                &[
                    "-mtriple=wasm32-unknown-unknown",
                    "-O2",
                    "-filetype=obj",
                    "mod.bc",
                    "-o",
                    "mod.o",
                ],
                "bc",
                ("obj", "mod.o", ArtifactKind::Object),
            ),
            llvm_step(
                "link-wasm",
                &["llc"],
                &tools[3].pin,
                &[
                    "--no-entry",
                    "--export=add",
                    "--strip-all",
                    "mod.o",
                    "-o",
                    "mod.wasm",
                ],
                "obj",
                ("wasm", "mod.wasm", ArtifactKind::Resource),
            ),
        ],
        runtime_dependencies: vec![],
        launches: vec![],
        diagnostics: vec![],
    };
    let wasm_out = match execute::run(
        &result,
        &[0, 1, 2],
        &BTreeMap::new(),
        &Reads::new(),
        tools,
        out,
        cancel,
    ) {
        Ok(outputs) => outputs,
        Err(execute::Failure::Step(why) | execute::Failure::Toolchain { message: why, .. }) => {
            panic!("wasm32 LLVM DAG failed: {why}")
        }
        Err(execute::Failure::Cancelled) => panic!("wasm32 LLVM DAG unexpectedly cancelled"),
    };
    assert_eq!(
        &wasm_out.last().expect("wasm").contents[..8],
        b"\0asm\x01\0\0\0"
    );
}

fn verify_bad_ir_rejection(tools: &[Tool; 4], root: &Path, out: &Path, cancel: &Cancellation) {
    let bad = BuildResult {
        artifacts: vec![Artifact {
            id: "bad".into(),
            path: "bad.ll".into(),
            kind: ArtifactKind::Source,
            bytes: b"define i32 @bad() {\nentry:\n  ret i64 0\n}\n".to_vec(),
        }],
        steps: vec![llvm_step(
            "verify",
            &[],
            &tools[0].pin,
            &["-passes=verify", "bad.ll", "-o", "bad.bc"],
            "bad",
            ("bc", "bad.bc", ArtifactKind::Object),
        )],
        runtime_dependencies: vec![],
        launches: vec![],
        diagnostics: vec![],
    };
    assert!(
        execute::run(
            &bad,
            &[0],
            &BTreeMap::new(),
            &Reads::new(),
            tools,
            out,
            cancel,
        )
        .is_err()
    );
    assert!(
        out.join("app").is_file(),
        "prior published executable preserved"
    );
    assert!(
        fs::read_dir(root)
            .expect("root")
            .flatten()
            .all(|e| !e.file_name().to_string_lossy().contains("flick-work")),
        "no leftover staging directory after verifier failure"
    );
}

/// Runs a real end-to-end LLVM DAG (`opt` -> `llc` -> `clang` and `wasm-ld`)
/// plus verifier fault-injection through `execute::run` when LLVM tools are
/// present on `PATH` (for example inside `nix develop .#llvm`).
#[test]
fn llvm_toolchain_dag_executes_native_wasm32_and_rejects_bad_ir_when_available() {
    let (Ok(opt), Ok(llc), Ok(clang), Ok(wasm_ld)) = (
        Tool::find("opt", None),
        Tool::find("llc", None),
        Tool::find("clang", None),
        Tool::find("wasm-ld", None),
    ) else {
        return;
    };
    let tools = [opt, llc, clang, wasm_ld];
    let root = env::temp_dir().join(format!("flick-llvm-dag-{}", process::id()));
    let _ = fs::remove_dir_all(&root);
    let out = root.join("out");
    fs::create_dir_all(&out).expect("out dir");
    let cancel = Cancellation::new(component::engine().expect("engine"));

    run_native_elf_dag(&tools, &out, &cancel);
    run_wasm32_dag(&tools, &out, &cancel);
    verify_bad_ir_rejection(&tools, &root, &out, &cancel);
    fs::remove_dir_all(root).expect("cleanup");
}
