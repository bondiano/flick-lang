//! Browser-side `flick:backend@0.1.0` preparation for isolated Wasm export (`#2538`).
//!
//! Emits the real typed Flick IR `Program` plus a validated `#2526`
//! `TypedMemoryProgram` projection (`flick.memory-ir@0.1.0`) targeting
//! `native/wasm32` (`wasm32-unknown-unknown`, `ir-only = true`) so downstream
//! LLVM compilation never infers signatures from JS-oriented payloads.

use std::collections::{BTreeMap, BTreeSet};

use flick_backend::{
    Abi, BuildRequest, Capability, Entry, Environment, InputKind, Mode, ModuleInput, ModuleRole,
    OptionValue, Profile, Projection, Source, Symbol, TargetRequest, storage_requirements,
};
#[cfg(not(target_arch = "wasm32"))]
use flick_backend::{DeclaredInputs, Limits, validate_request};
use flick_backend_support::kernel;
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::ir::ItemKind;
use flick_core::ir::memory::{
    Name as MemoryName, TYPED_MEMORY_IR_SCHEMA, TYPED_MEMORY_IR_VERSION, TargetMemoryProfile,
};
use flick_core::project::Analysis;
use flick_core::repl::memory_lower;
use flick_core::source::SourceMap;
use flick_core::types;
use flick_ir::STORAGE_CAPABILITY_VERSION;

use super::PreparedEmit;
use super::reply::native_backend_pin;
use super::support::{
    build_program, collect_inline_foreign, collect_own_host_exports, declare_input,
};
use crate::path;

/// Build a typed `flick/native` (`wasm32`) `BuildRequest` carrying both full
/// Flick IR and a validated `flick.memory-ir@0.1.0` `TypedMemoryProgram`.
#[allow(clippy::too_many_lines)]
pub(crate) fn prepare_wasm_export(
    profile: &str,
    analysis: &Analysis,
    sources: &mut SourceMap,
) -> Result<PreparedEmit, Vec<Diagnostic>> {
    let diagnostics = analysis.diagnostics.clone();
    if diagnostics.iter().any(|d| d.severity == Severity::Error) {
        return Err(diagnostics);
    }

    let compilation = &analysis.compilation;
    let release = profile == "release";
    let builtin_names: Vec<&str> = types::builtin_sources().iter().map(|(n, _)| *n).collect();
    let (program, files, reachable_builtins) = build_program(sources, compilation, &builtin_names);
    let inline_foreign = collect_inline_foreign(&program);
    let host_exports = collect_own_host_exports(&program, compilation);

    let option = |key: &str, value: &str| OptionValue {
        key: key.into(),
        value: value.into(),
    };
    let options = vec![
        option("command", "build"),
        option("host.os", "browser"),
        option("labels", "all"),
        option("option.triple", "wasm32-unknown-unknown"),
        option("option.ir-only", "true"),
    ];

    let target = TargetRequest {
        backend_api: flick_backend::VERSION.into(),
        ir_version: flick_ir::VERSION.into(),
        language_version: flick_core::VERSION.into(),
        runtime_abis: vec![
            Abi {
                name: "flickrt".into(),
                version: flick_core::VERSION.into(),
            },
            Abi {
                name: kernel::ABI.into(),
                version: kernel::VERSION.into(),
            },
        ],
        environment: Environment {
            backend: "native".into(),
            platform: "wasm32".into(),
        },
        tags: vec!["native".into(), "wasm32".into()],
        host_package: None,
        profile: if release {
            Profile::Release
        } else {
            Profile::Debug
        },
        mode: Mode::WholeProgram,
        required_capabilities: Vec::new(),
        options,
    };

    let own_module = compilation.modules.iter().find(|m| m.path == path());
    let entries: Vec<Entry> = own_module
        .filter(|m| m.interface.exports_value("main"))
        .map(|m| Entry {
            name: "main".into(),
            symbol: Symbol {
                module: m.name.clone(),
                name: "main".into(),
            },
            runner: None,
        })
        .into_iter()
        .collect();

    let mut request = BuildRequest {
        target,
        backend: native_backend_pin(),
        program: program.to_cbor(),
        module_root: None,
        modules: Vec::new(),
        sources: Vec::new(),
        entries,
        test_roots: Vec::new(),
        foreign: Vec::new(),
        inline_foreign,
        projections: Vec::new(),
        package_targets: Vec::new(),
        root_handlers: Vec::new(),
        inputs: Vec::new(),
        toolchains: Vec::new(),
        runtime_dependencies: Vec::new(),
        declared_dependencies: None,
        exports: host_exports,
        headers: None,
    };
    let mut input_bytes: BTreeMap<String, Vec<u8>> = BTreeMap::new();

    for (i, name) in program.files.iter().enumerate() {
        let file = sources.get(files[i]);
        let id = declare_input(
            &mut request.inputs,
            &mut input_bytes,
            format!("source/{i}"),
            InputKind::Source,
            file.text.as_bytes().to_vec(),
        );
        request.sources.push(Source {
            name: name.clone(),
            input: id,
            line_starts: file.line_starts().to_vec(),
        });
    }

    for m in &compilation.modules {
        let package = m.ir.package.clone().or_else(|| m.package.clone());
        request.modules.push(ModuleInput {
            name: m.name.clone(),
            role: ModuleRole::Own,
            package,
            output: format!("{}.ll", m.name.replace('.', "/")),
            interface: None,
        });
    }
    for &name in &reachable_builtins {
        if request.modules.iter().any(|m| m.name == name) {
            continue;
        }
        request.modules.push(ModuleInput {
            name: name.to_owned(),
            role: ModuleRole::Builtin,
            package: None,
            output: format!("builtin/{}.ll", name.replace('.', "/")),
            interface: None,
        });
    }

    // Build and attach the versioned `#2526` TypedMemoryProgram projection.
    let mut roots = BTreeSet::new();
    for entry in &request.entries {
        roots.insert(MemoryName::new(&entry.symbol.module, &entry.symbol.name));
    }
    for export in &request.exports {
        roots.insert(MemoryName::new(&export.symbol.module, &export.symbol.name));
    }
    for m in &compilation.modules {
        for exp in &m.ir.exports.values {
            if m.ir
                .items
                .iter()
                .any(|i| matches!(&i.kind, ItemKind::Value { name, .. } if name == &exp.name))
            {
                roots.insert(MemoryName::new(&m.name, &exp.name));
            }
        }
    }
    if let Some(anchor) = own_module
        .map(|m| m.name.clone())
        .or_else(|| request.modules.first().map(|m| m.name.clone()))
        && !roots.is_empty()
    {
        let root_list: Vec<MemoryName> = roots.into_iter().collect();
        let lowered = memory_lower::lower_compilation_typed(
            compilation,
            &root_list,
            release,
            TargetMemoryProfile::target_32(),
        )
        .map_err(|err| {
            let mut diags = diagnostics.clone();
            diags.push(Diagnostic::new(
                codes::P056,
                Severity::Error,
                format!("cannot build `{TYPED_MEMORY_IR_SCHEMA}` projection: {err}"),
            ));
            diags
        })?;
        let cbor = lowered.typed.to_cbor().map_err(|err| {
            let mut diags = diagnostics.clone();
            diags.push(Diagnostic::new(
                codes::P056,
                Severity::Error,
                format!("cannot encode `{TYPED_MEMORY_IR_SCHEMA}` projection: {err}"),
            ));
            diags
        })?;
        let id = declare_input(
            &mut request.inputs,
            &mut input_bytes,
            format!("projection/{TYPED_MEMORY_IR_SCHEMA}/{TYPED_MEMORY_IR_VERSION}"),
            InputKind::TargetFacts,
            cbor,
        );
        request.projections.push(Projection {
            module: anchor,
            schema: Abi {
                name: TYPED_MEMORY_IR_SCHEMA.into(),
                version: TYPED_MEMORY_IR_VERSION.into(),
            },
            input: id,
        });
    }

    request.target.required_capabilities = storage_requirements(&request, &program)
        .into_keys()
        .map(|name| Capability {
            name: name.into(),
            version: STORAGE_CAPABILITY_VERSION.into(),
        })
        .collect();

    #[cfg(not(target_arch = "wasm32"))]
    {
        let mut declared = DeclaredInputs::new(&request.inputs, |id| input_bytes.get(id).cloned())
            .map_err(|why| {
                let mut diags = diagnostics.clone();
                diags.push(Diagnostic::new(codes::P013, Severity::Error, why));
                diags
            })?;
        if let Err(why) = validate_request(&request, &mut declared, Limits::default()) {
            let mut diags = diagnostics;
            diags.push(Diagnostic::new(codes::P013, Severity::Error, why));
            return Err(diags);
        }
    }

    Ok(PreparedEmit {
        profile: profile.to_owned(),
        include_declarations: false,
        request,
        inputs: input_bytes,
        files,
        shared_dts: Vec::new(),
        diagnostics,
        dts_diagnostics: Vec::new(),
    })
}

/// Packs [`prepare_wasm_export`] into the worker-ready JSON envelope and blob.
pub(crate) fn prepare_wasm_export_json(
    profile: &str,
    analysis: &mut Analysis,
    sources: &mut SourceMap,
    encode_diags: impl FnOnce(&SourceMap, &[Diagnostic]) -> serde_json::Value,
) -> (String, Option<(PreparedEmit, Vec<u8>)>) {
    match prepare_wasm_export(profile, analysis, sources) {
        Ok(prepared) => {
            let mut wire_request = prepared.request.clone();
            let program_len = wire_request.program.len();
            let total_input_len: usize = prepared.inputs.values().map(Vec::len).sum();
            let mut blob = Vec::with_capacity(program_len + total_input_len);
            blob.extend_from_slice(&wire_request.program);
            wire_request.program.clear();
            let mut input_ranges = BTreeMap::new();
            for (id, bytes) in &prepared.inputs {
                let offset = blob.len();
                blob.extend_from_slice(bytes);
                input_ranges.insert(id.clone(), [offset, bytes.len()]);
            }
            let reply = super::PrepareReply::Ready {
                pin: prepared.request.backend.clone(),
                request: Box::new(wire_request),
                program_range: [0, program_len],
                input_ranges,
            };
            let json = serde_json::to_string(&reply).expect("prepare wasm reply serializes");
            (json, Some((prepared, blob)))
        }
        Err(diagnostics) => {
            let out = serde_json::json!({
                "llvm_ir": null,
                "exports_json": null,
                "sourcemap_json": null,
                "wasm_b64": null,
                "wasm_bytes": 0,
                "diagnostics": encode_diags(sources, &diagnostics),
            });
            let json = serde_json::to_string(&super::PrepareReply::Done { emitted: out })
                .expect("prepare wasm error reply serializes");
            (json, None)
        }
    }
}
