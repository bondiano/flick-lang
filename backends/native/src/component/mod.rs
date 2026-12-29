//! Official `flick/native` R3 backend component over LLVM IR for native
//! (`x86_64-unknown-linux-gnu`) and freestanding core `wasm32`.

mod doctor;
mod options;
pub mod policy;
mod steps;
mod wasm_steps;
pub(crate) mod world;

use std::collections::BTreeSet;
use std::result;

use flick_backend::{
    Abi, Artifact, ArtifactKind, Backend, BackendId, BuildRequest, BuildResult,
    CHECK_TARGET_CAPABILITY, Capability, Descriptor, Diagnostic, Environment, InputKind, Inputs,
    Mode, ModuleRole, NamedRange, Profile, Severity, Span, TargetSupport, VersionRange, command,
};
use flick_backend_support::specialize::templates::{
    ARTIFACT_PREFIX, CAPABILITY as TEMPLATE_CAPABILITY, INPUT_PREFIX, MAX_TEMPLATE_BYTES, Templates,
};
use flick_ir::memory::{
    TYPED_MEMORY_IR_SCHEMA, TYPED_MEMORY_IR_VERSION, TypedMemoryProgram,
    validate_typed_memory_program,
};
use flick_ir::{ItemKind, Program};

use crate::codegen::cgu::CguMode;
use crate::codegen::ir_writer::SourceIndex;
use crate::codegen::pgo::CodegenProfile;
use crate::codegen::target::{TargetKind, TargetProfile};
use crate::codegen::{self, CodegenError};
use crate::runtime_assets::archive_guest_key;

#[derive(Debug, Default)]
pub struct Native;

type Result<T> = result::Result<T, Vec<Diagnostic>>;

fn failure(message: impl Into<String>) -> Vec<Diagnostic> {
    vec![Diagnostic {
        code: "P012".into(),
        severity: Severity::Error,
        message: message.into(),
        span: None,
        notes: Vec::new(),
    }]
}

fn codegen_err(error: CodegenError) -> Vec<Diagnostic> {
    vec![Diagnostic {
        code: error.code.into(),
        severity: Severity::Error,
        message: error.message,
        span: error.span.map(|s| Span {
            file: s.file.index(),
            start: s.start,
            end: s.end,
        }),
        notes: Vec::new(),
    }]
}

fn range(min: &str, max: &str) -> VersionRange {
    VersionRange {
        minimum: min.into(),
        maximum_exclusive: max.into(),
    }
}

fn option<'a>(request: &'a BuildRequest, key: &str) -> Option<&'a str> {
    let prefixed = format!("option.{key}");
    request
        .target
        .options
        .iter()
        .find(|o| o.key == key || o.key == prefixed)
        .map(|o| o.value.as_str())
}

fn flag(request: &BuildRequest, key: &str) -> bool {
    matches!(option(request, key), Some("true" | "1"))
}

impl Backend for Native {
    fn commands(&self) -> Vec<command::Descriptor> {
        vec![doctor::descriptor()]
    }

    fn run(
        &self,
        invocation: &command::Invocation,
    ) -> result::Result<command::Plan, Vec<command::Diagnostic>> {
        if invocation.name == "doctor" {
            doctor::run(invocation)
        } else {
            Err(command::unknown(&invocation.name))
        }
    }

    fn describe(&self) -> Descriptor {
        Descriptor {
            identity: BackendId {
                id: "flick/native".into(),
                version: env!("CARGO_PKG_VERSION").into(),
            },
            backend_api: range("0.1.0", "0.2.0"),
            ir: range("0.35.0", "0.36.0"),
            language: range("0.5.0", "0.6.0"),
            runtime_abis: vec![
                NamedRange {
                    name: "flickrt".into(),
                    versions: range("0.5.0", "0.6.0"),
                },
                NamedRange {
                    name: "flick.kernel".into(),
                    versions: range("0.1.0", "0.2.0"),
                },
            ],
            environments: [
                "linux-x86_64",
                "linux-aarch64",
                "wasm32",
                "wasm32-node",
                "wasm32-browser",
                "wasm32-wasi",
                "wasm32-component",
            ]
            .map(|platform| Environment {
                backend: "native".into(),
                platform: platform.into(),
            })
            .into(),
            tags: vec!["native".into()],
            axes: Vec::new(),
            profiles: vec![Profile::Debug, Profile::Release],
            modes: vec![Mode::WholeProgram],
            capabilities: {
                let mut caps: Vec<Capability> = [
                    CHECK_TARGET_CAPABILITY,
                    "storage.local",
                    "memory.no-alloc",
                    "flick.build-only.wasm32",
                    "flick.build-only.linux-aarch64",
                    "flick.build-only.wasm32-browser",
                    "flick.build-only.wasm32-component",
                    "flick.launch-runtime.wasm32-node.node",
                    "flick.launch-runtime.wasm32-wasi.wasmtime",
                ]
                .map(|name| Capability {
                    name: name.into(),
                    version: "0.1.0".into(),
                })
                .into();
                caps.push(Capability {
                    name: TEMPLATE_CAPABILITY.into(),
                    version: "1.0.0".into(),
                });
                caps
            },
            options: options::native_options(),
            launch_runtimes: vec!["node".into(), "wasmtime".into()],
            host_tools: [
                "opt",
                "llc",
                "clang",
                "wasm-ld",
                "llvm-ar",
                "llvm-profdata",
                "node",
            ]
            .map(str::to_owned)
            .into(),
            projections: vec![Abi {
                name: TYPED_MEMORY_IR_SCHEMA.into(),
                version: TYPED_MEMORY_IR_VERSION.into(),
            }],
            stages_by_class_option: None,
            foreign_extension: None,
            foreign_suffixes: Vec::new(),
            handled_services: Vec::new(),
            foreign_adapters: Vec::new(),
            type_form_attributes: Vec::new(),
            value_abi: None,
        }
    }

    fn check_target(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
    ) -> Result<TargetSupport> {
        let (program, typed_memory, profile, sources) = prepare(request, inputs)?;
        let build_policy = policy::BuildPolicy::resolve(request, profile.kind)?;
        let cgu_mode = resolve_cgu_mode(request)?;
        let wit_world = world::WitWorld::requested(request, inputs)?;
        if let Some(world) = &wit_world {
            world.check_contract(&program, request)?;
        }
        let roots = collect_roots(request, &program, profile)?;
        let options = emit_options(request, &build_policy).with_cgu_mode(cgu_mode);
        codegen::check_with_wit_world(
            &program,
            typed_memory.as_ref(),
            &roots,
            profile,
            &sources,
            options,
            wit_world.as_ref().map(|w| (w, request)),
        )
        .map_err(codegen_err)?;
        Ok(TargetSupport {
            capabilities: self.describe().capabilities,
        })
    }

    fn generate(&self, request: &BuildRequest, inputs: &mut dyn Inputs) -> Result<BuildResult> {
        let (program, typed_memory, profile, sources) = prepare(request, inputs)?;
        let build_policy = policy::BuildPolicy::resolve(request, profile.kind)?;
        let cgu_mode = resolve_cgu_mode(request)?;
        let strip = flag(request, "strip");
        let wasm_cabi = flag(request, "wasm-cabi");
        let wasm_async_callbacks = flag(request, "wasm-async-callbacks");
        if (wasm_cabi || wasm_async_callbacks) && profile.kind != TargetKind::Wasm32 {
            return Err(failure(
                "`--wasm-cabi` and `--wasm-async-callbacks` require a wasm32 target profile",
            ));
        }
        let wit_world = world::WitWorld::requested(request, inputs)?;
        if let Some(world) = &wit_world {
            world.check_contract(&program, request)?;
        }
        let templates = read_templates(request, inputs, &program);
        let vm_profile = read_vm_profile(request, inputs, &program, &build_policy);
        let roots = collect_roots(request, &program, profile)?;
        let options = emit_options(request, &build_policy).with_cgu_mode(cgu_mode);
        let mut emitted = codegen::emit_with_wit_world(
            &program,
            typed_memory.as_ref(),
            Some(&templates),
            vm_profile.as_ref(),
            &roots,
            profile,
            &sources,
            options,
            wit_world.as_ref().map(|w| (w, request)),
        )
        .map_err(codegen_err)?;
        if profile.kind == TargetKind::Wasm32
            && (wasm_cabi
                || wasm_async_callbacks
                || !emitted.wasm_imports.is_empty()
                || emitted.wit_component_pack.is_some())
        {
            emitted.runtime_usage.mark_wasm_cabi();
        }
        let prebuilt_runtime =
            read_prebuilt_runtime_archive(request, inputs, &profile, &build_policy);
        let mut result = steps::build_result(
            request,
            &emitted,
            &build_policy,
            flag(request, "ir-only"),
            strip,
            wasm_async_callbacks,
            prebuilt_runtime,
        )?;
        if let Some(prof) = &vm_profile {
            for diag in prof.rejection_diagnostics() {
                result.diagnostics.push(Diagnostic {
                    code: "P012".into(),
                    severity: Severity::Note,
                    message: format!("vm-profile fallback ({:?}): {}", diag.kind, diag.message),
                    span: None,
                    notes: Vec::new(),
                });
            }
        }
        for page in templates.pages() {
            let mut bytes = Vec::new();
            ciborium::into_writer(&(ciborium::Value::Bytes(page.bytes), page.uses), &mut bytes)
                .map_err(|e| failure(format!("cannot serialize specialization page: {e}")))?;
            result.artifacts.push(Artifact {
                id: format!("{ARTIFACT_PREFIX}{}", page.module),
                path: format!(".flick-templates/{}.cbor", page.module),
                kind: ArtifactKind::Metadata,
                bytes,
            });
        }
        Ok(result)
    }
}

fn emit_options(request: &BuildRequest, policy: &policy::BuildPolicy) -> codegen::EmitOptions {
    let emit_debug = policy.debug_info.emit_llvm_debug();
    let range_opt = !matches!(option(request, "range-opt"), Some("false" | "0"));
    let dense_simd = if matches!(option(request, "dense-simd"), Some("false" | "0")) {
        codegen::DenseSimdMode::Disabled
    } else {
        codegen::DenseSimdMode::Enabled
    };
    let auto_arenas = match option(request, "auto-arenas") {
        Some("false" | "0") => false,
        Some("true" | "1") => true,
        _ => request.target.profile == Profile::Release,
    };
    codegen::EmitOptions::new(emit_debug, range_opt)
        .with_dense_simd(dense_simd)
        .with_optimize_ir(policy.flick_opt)
        .with_fuse_pipelines(policy.flick_opt)
        .with_auto_arenas(auto_arenas)
}

fn resolve_cgu_mode(request: &BuildRequest) -> Result<CguMode> {
    match option(request, "cgu-mode") {
        None => Ok(CguMode::Auto),
        Some(raw) => CguMode::parse(raw).ok_or_else(|| {
            failure(format!(
                "invalid `--cgu-mode {raw}`; expected auto, module, or whole-program"
            ))
        }),
    }
}

fn read_prebuilt_runtime_archive(
    request: &BuildRequest,
    inputs: &mut dyn Inputs,
    profile: &TargetProfile,
    policy: &policy::BuildPolicy,
) -> Option<Vec<u8>> {
    let is_wasm = profile.kind == TargetKind::Wasm32;
    let lto = if is_wasm { "none" } else { policy.lto.as_str() };
    let debug = if is_wasm {
        "none"
    } else {
        policy.debug_info.as_str()
    };
    let key = archive_guest_key(
        profile.triple,
        policy.llvm_opt.clang_flag(),
        lto,
        debug,
        is_wasm,
    );
    let expected_id = format!("runtime-archive/{key}/libflick_rt.a");
    let present = request
        .inputs
        .iter()
        .any(|i| i.kind == InputKind::Resource && i.id == expected_id);
    if !present {
        return None;
    }
    let bytes = inputs.read(&expected_id).ok()?;
    (bytes.len() >= 8 && &bytes[..8] == b"!<arch>\n").then_some(bytes)
}

fn read_vm_profile(
    request: &BuildRequest,
    inputs: &mut dyn Inputs,
    program: &Program,
    policy: &policy::BuildPolicy,
) -> Option<CodegenProfile> {
    const VM_PROFILE_PREFIX: &str = "resource/vm-profile/";
    let resource = request
        .inputs
        .iter()
        .find(|i| i.kind == InputKind::Resource && i.id.starts_with(VM_PROFILE_PREFIX));
    if let Some(input) = resource {
        let bytes = inputs.read(&input.id).unwrap_or_default();
        return Some(CodegenProfile::from_cbor(&bytes, program));
    }
    policy
        .vm_profile
        .as_ref()
        .map(|_| CodegenProfile::from_cbor(&[], program))
}

fn read_templates(request: &BuildRequest, inputs: &mut dyn Inputs, program: &Program) -> Templates {
    let mut templates = Templates::new(&program.lang);
    for input in &request.inputs {
        if input.kind == InputKind::Resource
            && input.size <= MAX_TEMPLATE_BYTES as u64
            && let Some((namespace, module)) = input
                .id
                .strip_prefix(INPUT_PREFIX)
                .and_then(|id| id.split_once('/'))
            && let Ok(bytes) = inputs.read(&input.id)
        {
            templates.open(module.to_owned(), namespace.to_owned(), &bytes);
        }
    }
    templates
}

fn prepare(
    request: &BuildRequest,
    inputs: &mut dyn Inputs,
) -> Result<(
    Program,
    Option<TypedMemoryProgram>,
    TargetProfile,
    SourceIndex,
)> {
    let mut profile = TargetProfile::resolve(
        &request.target.environment.platform,
        option(request, "triple"),
    )
    .map_err(codegen_err)?;
    if let Some(features) = option(request, "target-features") {
        profile = profile
            .with_target_features(features)
            .map_err(codegen_err)?;
    }

    let program = Program::from_cbor(&request.program).map_err(|e| failure(e.to_string()))?;
    flick_backend::check_storage(request, &program, &["storage.local", "memory.no-alloc"])?;

    // Validate and forward the typed Memory IR projection whenever attached by the host (#2526/#2529).
    let mut typed_memory = None;
    if let Some(proj) = request
        .projections
        .iter()
        .find(|p| p.schema.name == TYPED_MEMORY_IR_SCHEMA)
    {
        let bytes = inputs
            .read(&proj.input)
            .map_err(|e| failure(format!("cannot read typed memory IR projection: {e:?}")))?;
        let typed = TypedMemoryProgram::from_cbor(&bytes)
            .map_err(|e| failure(format!("invalid typed memory IR projection: {e}")))?;
        validate_typed_memory_program(&typed)
            .map_err(|e| failure(format!("typed memory IR validation failed: {e}")))?;
        typed_memory = Some(typed);
    }

    let mut source_texts = Vec::with_capacity(request.sources.len());
    for src in &request.sources {
        let text = inputs
            .read(&src.input)
            .ok()
            .and_then(|b| String::from_utf8(b).ok())
            .unwrap_or_default();
        source_texts.push((src.name.clone(), text));
    }
    Ok((
        program,
        typed_memory,
        profile,
        SourceIndex::new(&source_texts),
    ))
}

fn collect_roots(
    request: &BuildRequest,
    program: &Program,
    profile: TargetProfile,
) -> Result<Vec<(String, String)>> {
    if request.entries.iter().any(|e| e.runner.is_some()) {
        return Err(failure(
            "the native LLVM target does not support custom root runners",
        ));
    }
    let mut names = BTreeSet::new();
    for symbol in request
        .exports
        .iter()
        .map(|e| &e.symbol)
        .chain(request.entries.iter().map(|e| &e.symbol))
    {
        names.insert((symbol.module.clone(), symbol.name.clone()));
    }
    let is_wit_component = matches!(profile.platform, "wasm32-component" | "wasm32-wasi");
    if is_wit_component {
        return Ok(names.into_iter().collect());
    }
    let own_modules: BTreeSet<&str> = request
        .modules
        .iter()
        .filter(|m| m.role == ModuleRole::Own)
        .map(|m| m.name.as_str())
        .collect();
    for module in &program.modules {
        if !own_modules.is_empty() && !own_modules.contains(module.name.as_str()) {
            continue;
        }
        for host_exp in &module.exports.host {
            names.insert((module.name.clone(), host_exp.name.clone()));
        }
        if profile.kind == TargetKind::Wasm32 || request.entries.is_empty() {
            for exp in &module.exports.values {
                let is_value = module.items.iter().any(
                    |it| matches!(&it.kind, ItemKind::Value { name, .. } if name == &exp.name),
                );
                if is_value {
                    names.insert((module.name.clone(), exp.name.clone()));
                }
            }
        }
    }
    Ok(names.into_iter().collect())
}
