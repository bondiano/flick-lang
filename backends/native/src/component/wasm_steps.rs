//! Freestanding `wasm32` C99 runtime slicing, `wasm-ld` link steps, Canonical ABI
//! exports, and explicit Node/Browser loader emission (`#2537` + `#2556`).

use std::path::Path;

use flick_backend::{
    Artifact, ArtifactKind, BuildRequest, Diagnostic, InputRef, Launch, LaunchKind, OptionValue,
    StepOutput, ToolchainStep,
};

use super::policy::{BuildPolicy, DebugInfoPolicy};
use super::steps::{BOUNDED_LINKER_THREADS, UnitLinkInput, find_tool};
use crate::codegen::EmittedModule;

const WASM_LOADER_MJS: &str = r"export async function instantiate(source, imports = {}) {
    const bytes = source instanceof URL
        ? await (await fetch(source)).arrayBuffer()
        : source;
    if (bytes instanceof WebAssembly.Module) {
        return (await WebAssembly.instantiate(bytes, imports)).exports;
    }
    const { instance } = await WebAssembly.instantiate(bytes, imports);
    return instance.exports;
}
";

const WASM_CABI_EXPORTS: &[&str] = &[
    "cabi_realloc",
    "flick_arena_mark",
    "flick_arena_reset",
    "flick_retain",
    "flick_release",
    "flick_rc_unique",
    "flick_heap_live_objects",
    "flick_heap_live_bytes",
    "flick_heap_peak_live_bytes",
    "flick_heap_allocations",
    "flick_heap_reuses",
    "flick_heap_in_place_reuses",
    "flick_memory_grown_pages",
    "flick_cabi_lift_utf16",
    "flick_cabi_lower_utf16",
    "flick_cabi_lift_str_list",
    "flick_cabi_lower_str_list",
    "flick_cabi_handle_new",
    "flick_cabi_handle_borrow",
    "flick_cabi_handle_drop",
    "flick_cabi_live_handles",
    "flick_cabi_finalizer_count",
    "flick_cabi_finalizer_at",
    "flick_cabi_finalizer_reset",
];

/// The counters of arenas, pools and static areas, in a module that has them.
const WASM_STORAGE_EXPORTS: &[&str] = &[
    "flick_storage_payload_bytes",
    "flick_storage_payload_peak_bytes",
    "flick_storage_record_bytes",
    "flick_storage_record_peak_bytes",
];

const WASM_ASYNC_CALLBACK_EXPORTS: &[&str] = &[
    "flick_cabi_cb_start",
    "flick_cabi_cb_finish",
    "flick_cabi_cb_cancel",
    "flick_cabi_cb_closes",
];

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "links freestanding wasm32 runtime slices, canonical exports, and explicit JS loaders"
)]
pub(super) fn append_wasm_link(
    request: &BuildRequest,
    emitted: &EmittedModule,
    policy: &BuildPolicy,
    strip: bool,
    wasm_async_callbacks: bool,
    prebuilt_runtime: Option<String>,
    unit_inputs: &[UnitLinkInput],
    artifacts: &mut Vec<Artifact>,
    steps: &mut Vec<ToolchainStep>,
    launches: &mut Vec<Launch>,
) -> Result<(), Vec<Diagnostic>> {
    let linker_tool = find_tool(request, "wasm-ld")?;
    let mut link_inputs: Vec<InputRef> = unit_inputs
        .iter()
        .map(|u| InputRef::Artifact(u.artifact_id.clone()))
        .collect();
    let mut link_objs: Vec<String> = unit_inputs.iter().map(|u| u.path.clone()).collect();
    let mut link_deps: Vec<String> = unit_inputs.iter().map(|u| u.step_id.clone()).collect();

    // Freestanding wasm32 modules link a verified prebuilt archive when supplied
    // by the host (unless `+simd128` requests SIMD-enabled runtime codegen),
    // otherwise compile only the needed freestanding C99 slices.
    if !emitted.runtime_usage.is_empty() {
        let use_prebuilt = emitted.profile.llvm_mattr() != Some("+simd128");
        if use_prebuilt && let Some(archive_id) = prebuilt_runtime {
            link_objs.push(format!(".flick-inputs/{archive_id}"));
            link_inputs.push(InputRef::Source(archive_id));
        } else {
            let clang_tool = find_tool(request, "clang")?;
            let mut header_inputs = Vec::new();
            let mut c_files: Vec<(String, String)> = Vec::new();
            for (idx, (rel_path, contents)) in emitted
                .runtime_usage
                .selected_files()
                .into_iter()
                .enumerate()
            {
                if rel_path.ends_with("/effects.c")
                    || rel_path.ends_with("/arena.c")
                    || rel_path.ends_with("/host_posix.c")
                    || rel_path.contains("/par_")
                    || rel_path.contains("/host_http")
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
                let mut cc_args = vec![
                    "--target=wasm32-unknown-unknown".into(),
                    "-std=c99".into(),
                    "-ffreestanding".into(),
                    "-fno-builtin".into(),
                    "-Wno-unused-command-line-argument".into(),
                    policy.llvm_opt.clang_flag().into(),
                ];
                if emitted.profile.llvm_mattr() == Some("+simd128") {
                    cc_args.push("-msimd128".into());
                }
                cc_args.extend([
                    "-Iruntime/include".into(),
                    "-c".into(),
                    rel_path,
                    "-o".into(),
                    obj_path.clone(),
                ]);
                steps.push(ToolchainStep {
                    id: step_id.clone(),
                    dependencies: Vec::new(),
                    toolchain: clang_tool.clone(),
                    arguments: cc_args,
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
    }

    let mut args = vec![
        "--no-entry".into(),
        // below the data, so a stack that is too deep traps and writes over nothing
        "--stack-first".into(),
        format!("--threads={BOUNDED_LINKER_THREADS}"),
    ];
    let (step_out_id, step_out_path, step_out_kind) =
        if let Some(pack) = &emitted.wit_component_pack {
            args.push("--export-memory".into());
            if !emitted.wasm_imports.is_empty() {
                args.push("--allow-undefined".into());
            }
            for sym in &emitted.wit_exports {
                args.push(format!("--export={sym}"));
            }
            (
                pack.output_id.clone(),
                pack.output_path.clone(),
                if pack.wasi_command {
                    ArtifactKind::Executable
                } else {
                    ArtifactKind::Object
                },
            )
        } else {
            args.push("--export-dynamic".into());
            if !emitted.wasm_imports.is_empty() {
                args.push("--allow-undefined".into());
            }
            for exp in &emitted.exports {
                args.push(format!("--export={}", exp.export_name));
            }
            if emitted.runtime_usage.has_wasm_cabi() {
                for sym in WASM_CABI_EXPORTS {
                    args.push(format!("--export={sym}"));
                }
                for sym in WASM_STORAGE_EXPORTS {
                    args.push(format!("--export-if-defined={sym}"));
                }
                if wasm_async_callbacks {
                    for sym in WASM_ASYNC_CALLBACK_EXPORTS {
                        args.push(format!("--export={sym}"));
                    }
                }
            }
            ("wasm".into(), "module.wasm".into(), ArtifactKind::Object)
        };
    if strip || policy.debug_info != DebugInfoPolicy::Full {
        args.push("--strip-all".into());
    }
    args.extend(link_objs);
    args.push("-o".into());
    args.push(step_out_path.clone());

    steps.push(ToolchainStep {
        id: "wasm-link".into(),
        dependencies: link_deps,
        toolchain: linker_tool,
        arguments: args,
        environment: Vec::new(),
        inputs: link_inputs,
        outputs: vec![StepOutput {
            id: step_out_id,
            path: step_out_path,
            kind: step_out_kind,
        }],
    });

    if let Some(pack) = &emitted.wit_component_pack {
        let mut pack_bytes = Vec::new();
        ciborium::into_writer(
            &(
                pack.output_path.as_str(),
                ciborium::Value::Bytes(pack.metadata_bytes.clone()),
            ),
            &mut pack_bytes,
        )
        .map_err(|e| {
            super::failure(format!("cannot serialize WIT component pack metadata: {e}"))
        })?;
        artifacts.push(Artifact {
            id: "wit-component-pack".into(),
            path: ".flick-wit-component-pack.cbor".into(),
            kind: ArtifactKind::Metadata,
            bytes: pack_bytes,
        });
        if pack.wasi_command {
            let wasmtime = request.toolchains.iter().find(|t| t.id == "wasmtime");
            if let (Some(entry), Some(runtime)) = (request.entries.first(), wasmtime) {
                launches.push(Launch {
                    name: entry.name.clone(),
                    kind: LaunchKind::Run,
                    artifact: pack.output_id.clone(),
                    runtime: Some(runtime.clone()),
                    runtime_arguments: Vec::new(),
                    arguments: Vec::new(),
                    environment: Vec::new(),
                });
            }
        }
        return Ok(());
    }

    if matches!(emitted.profile.platform, "wasm32-node" | "wasm32-browser") {
        artifacts.push(Artifact {
            id: "loader".into(),
            path: "program.mjs".into(),
            kind: ArtifactKind::Source,
            bytes: WASM_LOADER_MJS.as_bytes().to_vec(),
        });
    }
    if emitted.profile.platform == "wasm32-node" {
        let node = request.toolchains.iter().find(|t| t.id == "node");
        for entry in &request.entries {
            let name = format!("{}.{}", entry.symbol.module, entry.symbol.name);
            let key = serde_json::to_string(&name).unwrap_or_else(|_| format!("\"{name}\""));
            let entry_script = format!(
                "import {{ readFile }} from 'node:fs/promises';\nimport {{ instantiate }} from './program.mjs';\nconst api = await instantiate(await readFile(new URL('./module.wasm', import.meta.url)));\napi[{key}](0);\n"
            );
            let id = format!("launch:{}", entry.name);
            artifacts.push(Artifact {
                id: id.clone(),
                path: format!("run-{}.mjs", entry.name),
                kind: ArtifactKind::Source,
                bytes: entry_script.into_bytes(),
            });
            if let Some(node) = node {
                launches.push(Launch {
                    name: entry.name.clone(),
                    kind: LaunchKind::Run,
                    artifact: id,
                    runtime: Some(node.clone()),
                    runtime_arguments: Vec::new(),
                    arguments: Vec::new(),
                    environment: Vec::new(),
                });
            }
        }
    }
    Ok(())
}
