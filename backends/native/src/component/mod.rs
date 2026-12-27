//! Official `flick/native` R3 backend component over LLVM IR for native
//! (`x86_64-unknown-linux-gnu`) and freestanding core `wasm32`.

mod doctor;
pub mod policy;
mod steps;

use std::collections::BTreeSet;
use std::result;

use flick_backend::{
    Abi, Backend, BackendId, BuildRequest, BuildResult, CHECK_TARGET_CAPABILITY, Capability,
    Descriptor, Diagnostic, Environment, Inputs, Mode, ModuleRole, NamedRange, OptionDescriptor,
    Parameter, Profile, Severity, Span, TargetSupport, ValueKind, Verb, VersionRange, command,
};
use flick_ir::memory::{
    TYPED_MEMORY_IR_SCHEMA, TYPED_MEMORY_IR_VERSION, TypedMemoryProgram,
    validate_typed_memory_program,
};
use flick_ir::{ItemKind, Program};

use crate::codegen::ir_writer::SourceIndex;
use crate::codegen::target::{TargetKind, TargetProfile};
use crate::codegen::{self, CodegenError};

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
            environments: ["linux-x86_64", "wasm32"]
                .map(|platform| Environment {
                    backend: "native".into(),
                    platform: platform.into(),
                })
                .into(),
            tags: vec!["native".into()],
            axes: Vec::new(),
            profiles: vec![Profile::Debug, Profile::Release],
            modes: vec![Mode::WholeProgram],
            capabilities: [
                CHECK_TARGET_CAPABILITY,
                "storage.local",
                "memory.no-alloc",
                "flick.build-only.wasm32",
            ]
            .map(|name| Capability {
                name: name.into(),
                version: "0.1.0".into(),
            })
            .into(),
            options: {
                let mut opts = vec![
                    OptionDescriptor {
                        parameter: Parameter {
                            name: "triple".into(),
                            kind: ValueKind::Text,
                            help: "Explicit LLVM target triple (x86_64-unknown-linux-gnu or wasm32-unknown-unknown).".into(),
                            required: false,
                            multiple: false,
                        },
                        default: None,
                        implicit_value: None,
                        choices: Vec::new(),
                        verbs: vec![Verb::Build, Verb::Run],
                    },
                    OptionDescriptor {
                        parameter: Parameter {
                            name: "ir-only".into(),
                            kind: ValueKind::Flag,
                            help: "Emit verified LLVM IR, export metadata, and source map without invoking host linkers.".into(),
                            required: false,
                            multiple: false,
                        },
                        default: Some("false".into()),
                        implicit_value: None,
                        choices: Vec::new(),
                        verbs: vec![Verb::Build],
                    },
                    OptionDescriptor {
                        parameter: Parameter {
                            name: "range-opt".into(),
                            kind: ValueKind::Text,
                            help: "Enable proved bounded-Int loop specialization (urem + justified no-wrap) with signed fallback.".into(),
                            required: false,
                            multiple: false,
                        },
                        default: Some("true".into()),
                        implicit_value: None,
                        choices: vec!["true".into(), "false".into()],
                        verbs: vec![Verb::Build, Verb::Run],
                    },
                ];
                opts.extend(policy::option_descriptors());
                opts
            },
            launch_runtimes: Vec::new(),
            host_tools: ["opt", "llc", "clang", "wasm-ld", "llvm-ar"]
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
        let roots = collect_roots(request, &program, profile)?;
        let options = emit_options(request, &build_policy);
        codegen::check_with_options(
            &program,
            typed_memory.as_ref(),
            &roots,
            profile,
            &sources,
            options,
        )
        .map_err(codegen_err)?;
        Ok(TargetSupport {
            capabilities: self.describe().capabilities,
        })
    }

    fn generate(&self, request: &BuildRequest, inputs: &mut dyn Inputs) -> Result<BuildResult> {
        let (program, typed_memory, profile, sources) = prepare(request, inputs)?;
        let build_policy = policy::BuildPolicy::resolve(request, profile.kind)?;
        let roots = collect_roots(request, &program, profile)?;
        let options = emit_options(request, &build_policy);
        let emitted = codegen::emit_with_options(
            &program,
            typed_memory.as_ref(),
            &roots,
            profile,
            &sources,
            options,
        )
        .map_err(codegen_err)?;
        steps::build_result(request, &emitted, &build_policy, flag(request, "ir-only"))
    }
}

fn emit_options(request: &BuildRequest, policy: &policy::BuildPolicy) -> codegen::EmitOptions {
    let emit_debug = policy.debug_info.emit_llvm_debug();
    let range_opt = !matches!(option(request, "range-opt"), Some("false" | "0"));
    codegen::EmitOptions::new(emit_debug, range_opt)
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
    let profile = TargetProfile::resolve(
        &request.target.environment.platform,
        option(request, "triple"),
    )
    .map_err(codegen_err)?;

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
