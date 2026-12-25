//! The versioned Wasm backend reads portable IR and explicitly declared WIT inputs.

mod abi;
mod outputs;
mod world;

use std::collections::BTreeSet;
use std::result;

use flick_backend::{
    Backend, BackendId, BuildRequest, BuildResult, CHECK_TARGET_CAPABILITY, Capability, Descriptor,
    Diagnostic, Environment, Inputs, Mode, NamedRange, OptionDescriptor, Parameter, Profile,
    Severity, Span, TargetSupport, ValueKind, Verb, VersionRange,
};
use flick_ir::Program;

use crate::codegen;
use crate::codegen::CodegenError;
use world::World;

#[derive(Debug, Default)]
pub struct Wasm;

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

fn unsupported(error: CodegenError) -> Vec<Diagnostic> {
    let mut diagnostics = failure(error.message);
    diagnostics[0].code = error.code.into();
    diagnostics[0].span = error.span.map(|s| Span {
        file: s.file.index(),
        start: s.start,
        end: s.end,
    });
    diagnostics
}

fn option<'a>(request: &'a BuildRequest, key: &str) -> Option<&'a str> {
    request
        .target
        .options
        .iter()
        .find(|o| o.key == key)
        .map(|o| o.value.as_str())
}

fn range(min: &str, max: &str) -> VersionRange {
    VersionRange {
        minimum: min.into(),
        maximum_exclusive: max.into(),
    }
}

fn descriptor_option(name: &str, kind: ValueKind, help: &str) -> OptionDescriptor {
    OptionDescriptor {
        parameter: Parameter {
            name: name.into(),
            kind,
            help: help.into(),
            required: false,
            multiple: false,
        },
        default: None,
        implicit_value: None,
        choices: Vec::new(),
        verbs: vec![Verb::Build, Verb::Run],
    }
}

impl Backend for Wasm {
    fn describe(&self) -> Descriptor {
        Descriptor {
            identity: BackendId {
                id: "flick/wasm".into(),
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
            environments: ["wasi", "component", "node", "browser"]
                .map(|platform| Environment {
                    backend: "wasm".into(),
                    platform: platform.into(),
                })
                .into(),
            tags: vec!["wasm".into()],
            axes: Vec::new(),
            profiles: vec![Profile::Debug, Profile::Release],
            modes: vec![Mode::WholeProgram],
            capabilities: [
                CHECK_TARGET_CAPABILITY,
                "storage.local",
                "memory.no-alloc",
                "flick.build-only.browser",
                "flick.build-only.component",
                "flick.launch-runtime.node.node",
                "flick.launch-runtime.wasi.wasmtime",
            ]
            .map(|name| Capability {
                name: name.into(),
                version: "0.1.0".into(),
            })
            .into(),
            options: vec![
                descriptor_option(
                    "wit",
                    ValueKind::Path,
                    "WIT file or package directory describing the component.",
                ),
                descriptor_option(
                    "world",
                    ValueKind::Text,
                    "World exported by this component. Built-in worlds include plugin and backend.",
                ),
            ],
            launch_runtimes: vec!["wasmtime".into(), "node".into()],
            host_tools: Vec::new(),
            projections: Vec::new(),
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
        let program = prepare(request)?;
        let roots = roots(request)?;
        if let Some(world) = World::requested(request, inputs)? {
            world.check(&program, request)?;
            let core = codegen::emit(&program, &roots).map_err(unsupported)?;
            abi::check_imports(&world, request, &program, &core)?;
        } else {
            codegen::check(&program, &roots).map_err(unsupported)?;
        }
        Ok(TargetSupport {
            capabilities: self.describe().capabilities,
        })
    }

    fn generate(&self, request: &BuildRequest, inputs: &mut dyn Inputs) -> Result<BuildResult> {
        let program = prepare(request)?;
        let core = codegen::emit(&program, &roots(request)?).map_err(unsupported)?;
        let world = World::requested(request, inputs)?;
        outputs::generate(request, &program, core, world.as_ref())
    }
}

fn roots(request: &BuildRequest) -> Result<Vec<(String, String)>> {
    if request.entries.iter().any(|e| e.runner.is_some()) {
        return Err(failure(
            "the Wasm seed target does not provide custom root runners",
        ));
    }
    if !request.test_roots.is_empty() {
        return Err(failure(
            "the Wasm seed target does not provide a test runner",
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
    Ok(names.into_iter().collect())
}

fn prepare(request: &BuildRequest) -> Result<Program> {
    let mut program = Program::from_cbor(&request.program).map_err(|e| failure(e.to_string()))?;
    flick_backend::check_storage(request, &program, &["storage.local", "memory.no-alloc"])?;
    apply_profile(&mut program, request.target.profile)?;
    Ok(program)
}

pub(crate) fn apply_profile(program: &mut Program, profile: Profile) -> Result<()> {
    if profile == Profile::Release {
        codegen::optimize(program).map_err(unsupported)?;
    }
    Ok(())
}
