//! Builds explicit host `ToolchainStep` DAGs (`opt -> llc -> clang / wasm-ld`)
//! and `BuildResult` outputs from an [`EmittedModule`] across one or more CGUs.

use std::path::Path;

use flick_backend::{
    Artifact, ArtifactKind, BuildRequest, BuildResult, Diagnostic, InputRef, Launch, LaunchKind,
    OptionValue, Severity, StepOutput, Toolchain, ToolchainStep,
};

use super::policy::{BuildPolicy, DebugInfoPolicy, LtoPolicy};
use crate::codegen::EmittedModule;
use crate::codegen::cgu::cgu_manifest_json;
use crate::codegen::target::TargetKind;

/// Bounded linker / `ThinLTO` thread pool size to prevent nested oversubscription.
const BOUNDED_LINKER_THREADS: &str = "4";

struct UnitLinkInput {
    artifact_id: String,
    step_id: String,
    path: String,
}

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

/// Assembles emitted per-CGU IR, exports/CGU metadata, source map, optional
/// embedded C99 runtime slices, and the verified LLVM host toolchain step DAG.
pub fn build_result(
    request: &BuildRequest,
    emitted: &EmittedModule,
    policy: &BuildPolicy,
    ir_only: bool,
    strip: bool,
) -> Result<BuildResult, Vec<Diagnostic>> {
    let mut artifacts = Vec::with_capacity(emitted.cgus.len() + 2);
    let single = emitted.cgus.len() == 1;
    for unit in &emitted.cgus {
        let id = if single {
            "ir".into()
        } else {
            format!("ir-{}", unit.id)
        };
        artifacts.push(Artifact {
            id,
            path: unit.filename.clone(),
            kind: ArtifactKind::Source,
            bytes: unit.llvm_ir.as_bytes().to_vec(),
        });
    }
    artifacts.push(Artifact {
        id: "exports".into(),
        path: "exports.json".into(),
        kind: ArtifactKind::Metadata,
        bytes: serialize_exports(emitted, policy),
    });
    artifacts.push(Artifact {
        id: "sourcemap".into(),
        path: "sourcemap.json".into(),
        kind: ArtifactKind::SourceMap,
        bytes: serialize_sourcemap(emitted),
    });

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
    let (mut steps, unit_inputs) = build_ir_and_obj_steps(request, emitted, policy, direct_lto)?;

    let mut launches = Vec::new();
    match emitted.profile.kind {
        TargetKind::LinuxX86_64 => {
            append_native_link(
                request,
                emitted,
                policy,
                strip,
                &unit_inputs,
                &mut artifacts,
                &mut steps,
                &mut launches,
            )?;
        }
        TargetKind::LinuxAarch64 => {
            // Cross-codegen profile (#494): emit verified AArch64 ELF64 PIC object (`module.o`)
            // and embedded runtime sources without claiming host-executable launch on non-aarch64 hosts.
            append_runtime_sources(emitted, &mut artifacts);
        }
        TargetKind::Wasm32 => {
            append_wasm_link(
                request,
                emitted,
                policy,
                strip,
                &unit_inputs,
                &mut artifacts,
                &mut steps,
            )?;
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

fn append_runtime_sources(emitted: &EmittedModule, artifacts: &mut Vec<Artifact>) {
    for (idx, (rel_path, contents)) in emitted
        .runtime_usage
        .selected_files()
        .into_iter()
        .enumerate()
    {
        artifacts.push(Artifact {
            id: format!("rt-{idx}"),
            path: rel_path.into(),
            kind: ArtifactKind::Source,
            bytes: contents.as_bytes().to_vec(),
        });
    }
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "wires per-CGU objects, cached C99 runtime object steps, and final native link step"
)]
fn append_native_link(
    request: &BuildRequest,
    emitted: &EmittedModule,
    policy: &BuildPolicy,
    strip: bool,
    unit_inputs: &[UnitLinkInput],
    artifacts: &mut Vec<Artifact>,
    steps: &mut Vec<ToolchainStep>,
    launches: &mut Vec<Launch>,
) -> Result<(), Vec<Diagnostic>> {
    let mut header_inputs = Vec::new();
    let mut runtime_c_files = Vec::new();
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
        if Path::new(rel_path)
            .extension()
            .is_some_and(|ext| ext.eq_ignore_ascii_case("c"))
        {
            runtime_c_files.push((art_id, rel_path.to_owned()));
        } else {
            header_inputs.push(InputRef::Artifact(art_id));
        }
    }
    if !emitted.has_main_entry {
        return Ok(());
    }

    let clang_tool = find_tool(request, "clang")?;
    let mut link_deps: Vec<String> = unit_inputs.iter().map(|u| u.step_id.clone()).collect();
    let mut link_inputs: Vec<InputRef> = unit_inputs
        .iter()
        .map(|u| InputRef::Artifact(u.artifact_id.clone()))
        .collect();
    let mut link_objs: Vec<String> = unit_inputs.iter().map(|u| u.path.clone()).collect();

    // Compile each C99 runtime slice into its own cacheable object step so
    // incremental Flick edits reuse prebuilt runtime objects without recompiling C.
    for (idx, (art_id, rel_path)) in runtime_c_files.into_iter().enumerate() {
        let step_id = format!("native-rt-cc-{idx}");
        let obj_id = format!("native-rt-obj-{idx}");
        let obj_path = format!("rt_{idx}.o");
        let mut cc_args = vec![
            policy.llvm_opt.clang_flag().into(),
            "-std=c99".into(),
            "-fPIC".into(),
            "-Wno-unused-command-line-argument".into(),
        ];
        push_debug_flag(&mut cc_args, policy.debug_info);
        match policy.lto {
            LtoPolicy::None => {}
            LtoPolicy::Thin => cc_args.push("-flto=thin".into()),
            LtoPolicy::Full => cc_args.push("-flto=full".into()),
        }
        cc_args.extend([
            "-Iruntime/include".into(),
            "-c".into(),
            rel_path,
            "-o".into(),
            obj_path.clone(),
        ]);
        let mut cc_inputs = vec![InputRef::Artifact(art_id)];
        cc_inputs.extend(header_inputs.iter().cloned());
        steps.push(ToolchainStep {
            id: step_id.clone(),
            dependencies: Vec::new(),
            toolchain: clang_tool.clone(),
            arguments: cc_args,
            environment: vec![OptionValue {
                key: "NIX_HARDENING_ENABLE".into(),
                value: String::new(),
            }],
            inputs: cc_inputs,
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

    let mut args = vec![
        policy.llvm_opt.clang_flag().into(),
        "-Wno-unused-command-line-argument".into(),
    ];
    match policy.lto {
        LtoPolicy::None => {}
        LtoPolicy::Thin => {
            args.push("-flto=thin".into());
            args.push("-fuse-ld=lld".into());
            args.push(format!("-Wl,--threads={BOUNDED_LINKER_THREADS}"));
            args.push(format!("-Wl,--thinlto-jobs={BOUNDED_LINKER_THREADS}"));
        }
        LtoPolicy::Full => {
            args.push("-flto=full".into());
            args.push("-fuse-ld=lld".into());
            args.push(format!("-Wl,--threads={BOUNDED_LINKER_THREADS}"));
        }
    }
    if strip {
        args.push("-Wl,-s".into());
    }
    if let Some(pgo) = &policy.pgo_profile {
        args.push(format!("-fprofile-instr-use={pgo}"));
    }
    args.extend(link_objs);
    args.push("-o".into());
    args.push("app".into());

    steps.push(ToolchainStep {
        id: "native-link".into(),
        dependencies: link_deps,
        toolchain: clang_tool,
        arguments: args,
        environment: vec![OptionValue {
            key: "NIX_HARDENING_ENABLE".into(),
            value: String::new(),
        }],
        inputs: link_inputs,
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

#[expect(
    clippy::too_many_lines,
    reason = "wires freestanding wasm32 C99 runtime object steps and wasm-ld link step"
)]
fn append_wasm_link(
    request: &BuildRequest,
    emitted: &EmittedModule,
    policy: &BuildPolicy,
    strip: bool,
    unit_inputs: &[UnitLinkInput],
    artifacts: &mut Vec<Artifact>,
    steps: &mut Vec<ToolchainStep>,
) -> Result<(), Vec<Diagnostic>> {
    let linker_tool = find_tool(request, "wasm-ld")?;
    let mut link_inputs: Vec<InputRef> = unit_inputs
        .iter()
        .map(|u| InputRef::Artifact(u.artifact_id.clone()))
        .collect();
    let mut link_objs: Vec<String> = unit_inputs.iter().map(|u| u.path.clone()).collect();
    let mut link_deps: Vec<String> = unit_inputs.iter().map(|u| u.step_id.clone()).collect();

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

    let mut args = vec![
        "--no-entry".into(),
        "--export-dynamic".into(),
        format!("--threads={BOUNDED_LINKER_THREADS}"),
    ];
    for exp in &emitted.exports {
        args.push(format!("--export={}", exp.export_name));
    }
    if strip || policy.debug_info != DebugInfoPolicy::Full {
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

fn push_debug_flag(args: &mut Vec<String>, debug_info: DebugInfoPolicy) {
    match debug_info {
        DebugInfoPolicy::Full => args.push("-g".into()),
        DebugInfoPolicy::LineTables => args.push("-gline-tables-only".into()),
        DebugInfoPolicy::None => {}
    }
}

fn build_ir_and_obj_steps(
    request: &BuildRequest,
    emitted: &EmittedModule,
    policy: &BuildPolicy,
    skip_llc: bool,
) -> Result<(Vec<ToolchainStep>, Vec<UnitLinkInput>), Vec<Diagnostic>> {
    let opt_tool = find_tool(request, "opt")?;
    let llc_tool = if skip_llc {
        None
    } else {
        Some(find_tool(request, "llc")?)
    };
    let opt_passes = policy.llvm_opt.opt_passes(policy.lto);
    let single = emitted.cgus.len() == 1;
    let mut steps = Vec::with_capacity(emitted.cgus.len() * if skip_llc { 1 } else { 2 });
    let mut link_inputs = Vec::with_capacity(emitted.cgus.len());

    for unit in &emitted.cgus {
        let (ir_id, opt_id, bc_id, bc_path, llc_id, obj_id, obj_path) = if single {
            (
                "ir".to_owned(),
                "llvm-opt".to_owned(),
                "bc".to_owned(),
                "module.bc".to_owned(),
                "llvm-llc".to_owned(),
                "obj".to_owned(),
                "module.o".to_owned(),
            )
        } else {
            (
                format!("ir-{}", unit.id),
                format!("llvm-opt-{}", unit.id),
                format!("bc-{}", unit.id),
                format!("{}.bc", unit.id),
                format!("llvm-llc-{}", unit.id),
                format!("obj-{}", unit.id),
                format!("{}.o", unit.id),
            )
        };

        steps.push(ToolchainStep {
            id: opt_id.clone(),
            dependencies: Vec::new(),
            toolchain: opt_tool.clone(),
            arguments: vec![
                format!("-passes={opt_passes}"),
                unit.filename.clone(),
                "-o".into(),
                bc_path.clone(),
            ],
            environment: Vec::new(),
            inputs: vec![InputRef::Artifact(ir_id)],
            outputs: vec![StepOutput {
                id: bc_id.clone(),
                path: bc_path.clone(),
                kind: ArtifactKind::Object,
            }],
        });

        if let Some(llc) = &llc_tool {
            let mut llc_args = vec![
                format!("-mtriple={}", emitted.profile.triple),
                "-filetype=obj".into(),
                policy.llc_opt.llc_flag().into(),
            ];
            if matches!(
                emitted.profile.kind,
                TargetKind::LinuxX86_64 | TargetKind::LinuxAarch64
            ) {
                llc_args.push("-relocation-model=pic".into());
            }
            llc_args.extend([bc_path, "-o".into(), obj_path.clone()]);
            steps.push(ToolchainStep {
                id: llc_id.clone(),
                dependencies: vec![opt_id],
                toolchain: llc.clone(),
                arguments: llc_args,
                environment: Vec::new(),
                inputs: vec![InputRef::Artifact(bc_id)],
                outputs: vec![StepOutput {
                    id: obj_id.clone(),
                    path: obj_path.clone(),
                    kind: ArtifactKind::Object,
                }],
            });
            link_inputs.push(UnitLinkInput {
                artifact_id: obj_id,
                step_id: llc_id,
                path: obj_path,
            });
        } else {
            link_inputs.push(UnitLinkInput {
                artifact_id: bc_id,
                step_id: opt_id,
                path: bc_path,
            });
        }
    }

    Ok((steps, link_inputs))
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
        "cgu_plan": cgu_manifest_json(emitted.cgu_mode, &emitted.cgus),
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
