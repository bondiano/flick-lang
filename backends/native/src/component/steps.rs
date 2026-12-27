//! Builds explicit host `ToolchainStep` DAGs (`opt -> llc -> clang / wasm-ld`)
//! and `BuildResult` outputs from an [`EmittedModule`].

use std::path::Path;

use flick_backend::{
    Artifact, ArtifactKind, BuildRequest, BuildResult, Diagnostic, InputRef, Launch, LaunchKind,
    OptionValue, Severity, StepOutput, Toolchain, ToolchainStep,
};

use super::policy::{BuildPolicy, DebugInfoPolicy, LtoPolicy};
use crate::codegen::EmittedModule;
use crate::codegen::target::TargetKind;

fn missing_tool(id: &str) -> Vec<Diagnostic> {
    vec![Diagnostic {
        code: "P012".into(),
        severity: Severity::Error,
        message: format!(
            "native backend requires pinned host tool `{id}`; enable it in `[tools]` or pass `--allow-tool {id}` (e.g. inside `nix develop .#llvm`)"
        ),
        span: None,
        notes: Vec::new(),
    }]
}

fn find_tool(request: &BuildRequest, id: &str) -> Result<Toolchain, Vec<Diagnostic>> {
    request
        .toolchains
        .iter()
        .find(|t| t.id == id)
        .cloned()
        .ok_or_else(|| missing_tool(id))
}

/// Assembles emitted IR, exports metadata, source map, optional embedded C99 runtime slices,
/// and the verified LLVM host toolchain step DAG.
pub fn build_result(
    request: &BuildRequest,
    emitted: &EmittedModule,
    policy: &BuildPolicy,
    ir_only: bool,
) -> Result<BuildResult, Vec<Diagnostic>> {
    let mut artifacts = vec![
        Artifact {
            id: "ir".into(),
            path: "module.ll".into(),
            kind: ArtifactKind::Source,
            bytes: emitted.llvm_ir.as_bytes().to_vec(),
        },
        Artifact {
            id: "exports".into(),
            path: "exports.json".into(),
            kind: ArtifactKind::Metadata,
            bytes: serialize_exports(emitted, policy),
        },
        Artifact {
            id: "sourcemap".into(),
            path: "sourcemap.json".into(),
            kind: ArtifactKind::SourceMap,
            bytes: serialize_sourcemap(emitted),
        },
    ];

    if ir_only {
        return Ok(BuildResult {
            artifacts,
            steps: Vec::new(),
            launches: Vec::new(),
            runtime_dependencies: Vec::new(),
            diagnostics: Vec::new(),
        });
    }

    let direct_lto =
        emitted.profile.kind == TargetKind::LinuxX86_64 && policy.lto != LtoPolicy::None;
    let mut steps = build_ir_and_obj_steps(request, emitted, policy, direct_lto)?;

    let mut launches = Vec::new();
    match emitted.profile.kind {
        TargetKind::LinuxX86_64 => {
            append_native_link(
                request,
                emitted,
                policy,
                direct_lto,
                &mut artifacts,
                &mut steps,
                &mut launches,
            )?;
        }
        TargetKind::Wasm32 => {
            append_wasm_link(request, emitted, policy, &mut artifacts, &mut steps)?;
        }
    }

    Ok(BuildResult {
        artifacts,
        steps,
        launches,
        runtime_dependencies: Vec::new(),
        diagnostics: Vec::new(),
    })
}

fn append_native_link(
    request: &BuildRequest,
    emitted: &EmittedModule,
    policy: &BuildPolicy,
    direct_lto: bool,
    artifacts: &mut Vec<Artifact>,
    steps: &mut Vec<ToolchainStep>,
    launches: &mut Vec<Launch>,
) -> Result<(), Vec<Diagnostic>> {
    let mut runtime_c_paths = Vec::new();
    let mut runtime_inputs = Vec::new();
    for (idx, (rel_path, contents)) in emitted
        .runtime_usage
        .selected_files()
        .into_iter()
        .enumerate()
    {
        let art_id = format!("rt-{idx}");
        artifacts.push(Artifact {
            id: art_id.clone(),
            path: rel_path.into(),
            kind: ArtifactKind::Source,
            bytes: contents.as_bytes().to_vec(),
        });
        runtime_inputs.push(InputRef::Artifact(art_id));
        if Path::new(rel_path)
            .extension()
            .is_some_and(|ext| ext.eq_ignore_ascii_case("c"))
        {
            runtime_c_paths.push(rel_path.to_owned());
        }
    }
    if !emitted.has_main_entry {
        return Ok(());
    }
    let clang_tool = find_tool(request, "clang")?;
    let mut args = vec![
        policy.llvm_opt.clang_flag().into(),
        "-std=c99".into(),
        "-Wno-unused-command-line-argument".into(),
    ];
    match policy.debug_info {
        DebugInfoPolicy::Full => args.push("-g".into()),
        DebugInfoPolicy::LineTables => args.push("-gline-tables-only".into()),
        DebugInfoPolicy::None => {}
    }
    match policy.lto {
        LtoPolicy::None => {}
        LtoPolicy::Thin => {
            args.push("-flto=thin".into());
            args.push("-fuse-ld=lld".into());
        }
        LtoPolicy::Full => {
            args.push("-flto=full".into());
            args.push("-fuse-ld=lld".into());
        }
    }
    if let Some(pgo) = &policy.pgo_profile {
        args.push(format!("-fprofile-instr-use={pgo}"));
    }
    if !runtime_c_paths.is_empty() {
        args.push("-Iruntime/include".into());
    }
    let (primary_input, primary_dep, primary_arg) = if direct_lto {
        ("bc", "llvm-opt", "module.bc")
    } else {
        ("obj", "llvm-llc", "module.o")
    };
    args.push(primary_arg.into());
    args.extend(runtime_c_paths);
    args.push("-o".into());
    args.push("app".into());

    let mut inputs = vec![InputRef::Artifact(primary_input.into())];
    inputs.extend(runtime_inputs);
    steps.push(ToolchainStep {
        id: "native-link".into(),
        dependencies: vec![primary_dep.into()],
        toolchain: clang_tool,
        arguments: args,
        environment: vec![OptionValue {
            key: "NIX_HARDENING_ENABLE".into(),
            value: String::new(),
        }],
        inputs,
        outputs: vec![StepOutput {
            id: "exe".into(),
            path: "app".into(),
            kind: ArtifactKind::Executable,
        }],
    });
    launches.push(Launch {
        name: "main".into(),
        kind: LaunchKind::Run,
        artifact: "exe".into(),
        runtime: None,
        runtime_arguments: Vec::new(),
        arguments: Vec::new(),
        environment: Vec::new(),
    });
    Ok(())
}

fn append_wasm_link(
    request: &BuildRequest,
    emitted: &EmittedModule,
    policy: &BuildPolicy,
    artifacts: &mut Vec<Artifact>,
    steps: &mut Vec<ToolchainStep>,
) -> Result<(), Vec<Diagnostic>> {
    let linker_tool = find_tool(request, "wasm-ld")?;
    let mut link_inputs = vec![InputRef::Artifact("obj".into())];
    let mut link_objs = vec!["module.o".to_owned()];
    let mut link_deps = vec!["llvm-llc".to_owned()];

    // Freestanding wasm32 modules that use RC or selective CPS compile only the
    // freestanding C99 slices (`rc.c`, `cps_frame.c`) with zero libc/WASI imports.
    if !emitted.runtime_usage.is_empty() {
        let clang_tool = find_tool(request, "clang")?;
        let mut header_inputs = Vec::new();
        let mut c_files: Vec<(String, String)> = Vec::new();
        for (idx, (rel_path, contents)) in emitted
            .runtime_usage
            .selected_files()
            .into_iter()
            .enumerate()
        {
            if rel_path.ends_with("effects.c")
                || rel_path.ends_with("arena.c")
                || rel_path.ends_with("host_posix.c")
                || rel_path.ends_with("string_utf16.c")
            {
                continue;
            }
            let art_id = format!("wasm-rt-{idx}");
            artifacts.push(Artifact {
                id: art_id.clone(),
                path: rel_path.into(),
                kind: ArtifactKind::Source,
                bytes: contents.as_bytes().to_vec(),
            });
            if Path::new(rel_path)
                .extension()
                .is_some_and(|ext| ext.eq_ignore_ascii_case("c"))
            {
                c_files.push((art_id, rel_path.to_owned()));
            } else {
                header_inputs.push(InputRef::Artifact(art_id));
            }
        }
        for (idx, (art_id, rel_path)) in c_files.into_iter().enumerate() {
            let step_id = format!("wasm-rt-cc-{idx}");
            let obj_id = format!("wasm-rt-obj-{idx}");
            let obj_path = format!("rt_{idx}.o");
            let mut inputs = vec![InputRef::Artifact(art_id)];
            inputs.extend(header_inputs.iter().cloned());
            steps.push(ToolchainStep {
                id: step_id.clone(),
                dependencies: Vec::new(),
                toolchain: clang_tool.clone(),
                arguments: vec![
                    "--target=wasm32-unknown-unknown".into(),
                    "-std=c99".into(),
                    "-ffreestanding".into(),
                    "-fno-builtin".into(),
                    "-Wno-unused-command-line-argument".into(),
                    policy.llvm_opt.clang_flag().into(),
                    "-Iruntime/include".into(),
                    "-c".into(),
                    rel_path,
                    "-o".into(),
                    obj_path.clone(),
                ],
                environment: vec![OptionValue {
                    key: "NIX_HARDENING_ENABLE".into(),
                    value: String::new(),
                }],
                inputs,
                outputs: vec![StepOutput {
                    id: obj_id.clone(),
                    path: obj_path.clone(),
                    kind: ArtifactKind::Object,
                }],
            });
            link_deps.push(step_id);
            link_inputs.push(InputRef::Artifact(obj_id));
            link_objs.push(obj_path);
        }
    }

    let mut args = vec!["--no-entry".into(), "--export-dynamic".into()];
    for exp in &emitted.exports {
        args.push(format!("--export={}", exp.export_name));
    }
    if policy.debug_info != DebugInfoPolicy::Full {
        args.push("--strip-all".into());
    }
    args.extend(link_objs);
    args.push("-o".into());
    args.push("module.wasm".into());

    steps.push(ToolchainStep {
        id: "wasm-link".into(),
        dependencies: link_deps,
        toolchain: linker_tool,
        arguments: args,
        environment: Vec::new(),
        inputs: link_inputs,
        outputs: vec![StepOutput {
            id: "wasm".into(),
            path: "module.wasm".into(),
            kind: ArtifactKind::Object,
        }],
    });
    Ok(())
}

fn build_ir_and_obj_steps(
    request: &BuildRequest,
    emitted: &EmittedModule,
    policy: &BuildPolicy,
    skip_llc: bool,
) -> Result<Vec<ToolchainStep>, Vec<Diagnostic>> {
    let opt_tool = find_tool(request, "opt")?;
    let opt_passes = policy.llvm_opt.opt_passes(policy.lto);
    let mut steps = vec![ToolchainStep {
        id: "llvm-opt".into(),
        dependencies: Vec::new(),
        toolchain: opt_tool,
        arguments: vec![
            format!("-passes={opt_passes}"),
            "module.ll".into(),
            "-o".into(),
            "module.bc".into(),
        ],
        environment: Vec::new(),
        inputs: vec![InputRef::Artifact("ir".into())],
        outputs: vec![StepOutput {
            id: "bc".into(),
            path: "module.bc".into(),
            kind: ArtifactKind::Object,
        }],
    }];
    if skip_llc {
        return Ok(steps);
    }
    let llc_tool = find_tool(request, "llc")?;
    let mut llc_args = vec![
        format!("-mtriple={}", emitted.profile.triple),
        "-filetype=obj".into(),
        policy.llc_opt.llc_flag().into(),
    ];
    if emitted.profile.kind == TargetKind::LinuxX86_64 {
        llc_args.push("-relocation-model=pic".into());
    }
    llc_args.extend(["module.bc".into(), "-o".into(), "module.o".into()]);
    steps.push(ToolchainStep {
        id: "llvm-llc".into(),
        dependencies: vec!["llvm-opt".into()],
        toolchain: llc_tool,
        arguments: llc_args,
        environment: Vec::new(),
        inputs: vec![InputRef::Artifact("bc".into())],
        outputs: vec![StepOutput {
            id: "obj".into(),
            path: "module.o".into(),
            kind: ArtifactKind::Object,
        }],
    });
    Ok(steps)
}

fn serialize_exports(emitted: &EmittedModule, policy: &BuildPolicy) -> Vec<u8> {
    let entries: Vec<serde_json::Value> = emitted
        .exports
        .iter()
        .map(|e| {
            serde_json::json!({
                "export_name": e.export_name,
                "module": e.flick_module,
                "name": e.flick_name,
                "llvm_symbol": e.llvm_symbol,
                "params": e.params,
                "ret": e.ret,
            })
        })
        .collect();
    let doc = serde_json::json!({
        "triple": emitted.profile.triple,
        "datalayout": emitted.profile.datalayout,
        "has_main_entry": emitted.has_main_entry,
        "build_policy": policy.to_json(),
        "runtime_slices": {
            "rc": emitted.runtime_usage.has_rc(),
            "utf16": emitted.runtime_usage.has_utf16(),
            "effects": emitted.runtime_usage.has_effects(),
            "arena": emitted.runtime_usage.has_arena(),
            "numeric": emitted.runtime_usage.has_numeric(),
            "posix": emitted.runtime_usage.has_posix(),
        },
        "exports": entries,
    });
    serde_json::to_vec_pretty(&doc).unwrap_or_default()
}

fn serialize_sourcemap(emitted: &EmittedModule) -> Vec<u8> {
    let entries: Vec<serde_json::Value> = emitted
        .source_map
        .iter()
        .map(|e| {
            serde_json::json!({
                "symbol": e.symbol,
                "file": e.file,
                "line": e.line,
                "column": e.column,
            })
        })
        .collect();
    serde_json::to_vec_pretty(&serde_json::json!({ "mappings": entries })).unwrap_or_default()
}
