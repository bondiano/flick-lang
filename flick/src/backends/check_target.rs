//! Backend `check-target` execution during `flick check` and LSP analysis so
//! non-official/pinned backends validate their own foreign adapter words at
//! exact source spans without waiting for `flick build`. A backend that
//! declares `CHECK_TARGET_CAPABILITY` checks every project this way.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashSet};

use flick_backend::{
    Backend, BackendPin, BuildRequest, CHECK_TARGET_CAPABILITY, Capability, DeclaredInputs,
    Descriptor, Entry, Environment, HostExport, Input, InputKind, Mode, ModuleInput, ModuleRole,
    OptionValue, Profile, Source, Symbol, TargetRequest, TargetSupport, sha256,
};
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::ir;
use flick_core::project::{Compilation, Project, ResolvedEnvironment};
use flick_core::source::{FileId, SourceMap, Span};
use flick_ir::{ItemKind, Program, ProgramView, STORAGE_CAPABILITY_VERSION};

use super::foreign::{load, selected_bytes};
use super::{options, request};
use crate::toolchain;

/// Runs a non-official/pinned backend component's `check-target` export during
/// `flick check` and IDE analysis so backend-declared foreign adapter words are
/// validated at their exact source spans without waiting for `flick build`.
///
/// Official `flick/js` and `flick/go` foreign adapters are validated in-process
/// by `flick-core` to keep `flick check` and LSP latency free of WASM startup.
/// A project without foreign items loads its backend only when the cached
/// descriptor declares `CHECK_TARGET_CAPABILITY`.
pub(crate) fn check_target_for_project(
    project: &Project,
    compilation: &Compilation,
    sources: &mut SourceMap,
    environment: &ResolvedEnvironment,
    stages_by_class: bool,
) -> Vec<Diagnostic> {
    if matches!(
        environment.backend_id.as_str(),
        options::OFFICIAL_JS | options::OFFICIAL_GO
    ) {
        return Vec::new();
    }
    let descriptor = options::descriptor_for_target(project, Some(&environment.backend_id));
    let has_foreign_or_exports = compilation.modules.iter().any(|m| {
        m.package.is_none()
            && compilation.module_available(&m.name)
            && (!m.ir.preambles.is_empty()
                || !m.ir.exports.host.is_empty()
                || m.ir
                    .items
                    .iter()
                    .any(|item| matches!(item.kind, ItemKind::Foreign(_))))
    });
    let has_matching_projections = descriptor.as_ref().is_some_and(|desc| {
        !desc.projections.is_empty()
            && compilation.modules.iter().any(|m| {
                compilation.module_available(&m.name)
                    && m.projections.iter().any(|fact| {
                        desc.projections
                            .iter()
                            .any(|p| p.name == fact.schema && p.version == fact.version)
                    })
            })
    });
    if !has_foreign_or_exports
        && !has_matching_projections
        && !checks_every_program(descriptor.as_ref())
    {
        return Vec::new();
    }
    let Some((pin, bytes)) = selected_bytes(project, Some(&environment.backend_id)) else {
        return Vec::new();
    };
    let Some(backend) = load(&pin, &bytes) else {
        return Vec::new();
    };
    let (mut request, files, mut input_bytes) = build_check_request(
        project,
        compilation,
        sources,
        environment,
        stages_by_class,
        &pin,
        descriptor.as_ref(),
    );
    if request
        .target
        .options
        .iter()
        .any(|o| o.key.starts_with("option."))
        && let Some(desc) = descriptor.as_ref()
    {
        match request::resource_inputs(project, desc, &request.target.options) {
            Ok(resources) => {
                for (id, bytes) in resources {
                    request.inputs.push(Input {
                        id: id.clone(),
                        kind: InputKind::Resource,
                        sha256: sha256(&bytes),
                        size: u64::try_from(bytes.len()).expect("host input length fits u64"),
                    });
                    input_bytes.insert(id, bytes);
                }
            }
            Err(error) => return vec![Diagnostic::new(codes::P012, Severity::Error, error)],
        }
    }
    let Ok(mut declared) = DeclaredInputs::new(&request.inputs, |id| input_bytes.get(id).cloned())
    else {
        return Vec::new();
    };
    match backend.check_target(&request, &mut declared) {
        Ok(support) => {
            validate_target_support(&pin.identity.id, &request, descriptor.as_ref(), &support)
        }
        Err(diagnostics) => diagnostics
            .into_iter()
            .map(|d| map_check_diagnostic(d, &pin.identity.id, &files, sources))
            .collect(),
    }
}

/// Validates that the capabilities returned by `check-target` cover every
/// capability requested in `request.target.required_capabilities`.
fn validate_target_support(
    backend_id: &str,
    request: &BuildRequest,
    descriptor: Option<&Descriptor>,
    support: &TargetSupport,
) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    for required in &request.target.required_capabilities {
        let supported = support
            .capabilities
            .iter()
            .any(|c| c.name == required.name && c.version == required.version);
        if !supported {
            diagnostics.push(Diagnostic::new(
                codes::P012,
                Severity::Error,
                format!(
                    "target `{backend_id}` does not support required capability `{}@{}` in environment `{}/{}`",
                    required.name,
                    required.version,
                    request.target.environment.backend,
                    request.target.environment.platform
                ),
            ));
            continue;
        }
        if let Some(desc) = descriptor
            && !desc
                .capabilities
                .iter()
                .any(|c| c.name == required.name && c.version == required.version)
        {
            diagnostics.push(Diagnostic::new(
                codes::P012,
                Severity::Error,
                format!(
                    "target `{backend_id}` descriptor does not declare capability `{}@{}`",
                    required.name, required.version
                ),
            ));
        }
    }
    diagnostics
}

/// Whether the selected backend's descriptor asks for `check-target` on
/// every program; the descriptor comes from the store's cache by digest.
fn checks_every_program(descriptor: Option<&Descriptor>) -> bool {
    descriptor.is_some_and(|d| {
        d.capabilities
            .iter()
            .any(|c| c.name == CHECK_TARGET_CAPABILITY && c.version == "0.1.0")
    })
}

/// The entries of the project whose modules the check compiled.
fn entries(project: &Project, compiled: &Compilation) -> Vec<Entry> {
    (project.config.entries.iter())
        .filter(|e| compiled.modules.iter().any(|m| m.name == e.module))
        .map(|e| Entry {
            name: e.name.clone(),
            symbol: Symbol {
                module: e.module.clone(),
                name: "main".into(),
            },
            runner: e.runner.as_ref().map(|r| r.0.clone()),
        })
        .collect()
}

#[allow(clippy::too_many_lines)]
fn build_check_request(
    project: &Project,
    compilation: &Compilation,
    sources: &mut SourceMap,
    environment: &ResolvedEnvironment,
    stages_by_class: bool,
    pin: &BackendPin,
    descriptor: Option<&Descriptor>,
) -> (BuildRequest, Vec<FileId>, BTreeMap<String, Vec<u8>>) {
    let pruned = compilation.prune_for_environment(sources, stages_by_class);
    let req_entries = entries(project, &pruned);
    let env_wire = Environment {
        backend: environment.backend.clone(),
        platform: environment.platform.clone(),
    };
    let modules: Vec<ModuleInput> = pruned
        .modules
        .iter()
        .map(|m| ModuleInput {
            name: m.name.clone(),
            role: ModuleRole::Own,
            package: m.ir.package.clone().or_else(|| m.package.clone()),
            output: format!("{}.out", m.name.replace('.', "/")),
            interface: None,
        })
        .collect();
    let (
        program_cbor,
        inline_foreign,
        exports,
        required_capabilities,
        mut inputs,
        req_sources,
        mut input_bytes,
        files,
    ) = if matches!(
        environment.backend_id.as_str(),
        options::OFFICIAL_WASM | options::OFFICIAL_NATIVE
    ) {
        let (program, files) = request::check_program(
            sources,
            &pruned,
            stages_by_class,
            &req_entries,
            &env_wire,
            descriptor,
        );
        let view = program.as_view();
        let inline_foreign = super::request::collect_inline_foreign(&view);
        let exports = super::request::collect_own_host_exports(&view, &pruned);
        let required_capabilities =
            collect_storage_capabilities(&modules, &req_entries, &exports, &view);
        let (inputs, req_sources, input_bytes) = source_inputs(&program.files, &files, sources);
        (
            view.to_cbor(),
            inline_foreign,
            exports,
            required_capabilities,
            inputs,
            req_sources,
            input_bytes,
            files,
        )
    } else {
        let files = RefCell::new(Vec::new());
        let ir_modules: Vec<_> = pruned.modules.iter().map(|m| (*m.ir).clone()).collect();
        let own: Vec<&str> = pruned.modules.iter().map(|m| m.name.as_str()).collect();
        let program = Program::new(
            &format!("flick {}", toolchain::COMPILER),
            ir_modules,
            ir::lang_items_of(&own),
            &|file| {
                files.borrow_mut().push(file);
                sources.get(file).path.clone()
            },
        );
        let files = files.into_inner();
        let view = program.as_view();
        let inline_foreign = super::request::collect_inline_foreign(&view);
        let exports = super::request::collect_own_host_exports(&view, &pruned);
        let required_capabilities =
            collect_storage_capabilities(&modules, &req_entries, &exports, &view);
        let (inputs, req_sources, input_bytes) = source_inputs(&program.files, &files, sources);
        (
            program.to_cbor(),
            inline_foreign,
            exports,
            required_capabilities,
            inputs,
            req_sources,
            input_bytes,
            files,
        )
    };
    let mut req_options = vec![
        OptionValue {
            key: "command".into(),
            value: "check".into(),
        },
        OptionValue {
            key: "labels".into(),
            value: "none".into(),
        },
    ];
    req_options.extend(options::project_wire_options(
        project,
        Some(&environment.backend_id),
    ));
    if matches!(
        environment.backend_id.as_str(),
        options::OFFICIAL_WASM | options::OFFICIAL_NATIVE
    ) {
        req_options.extend(request::plugin_effects(Some(project), compilation));
    }
    let headers = super::request::check_header_request(&req_options, &environment.backend_id);
    let mut projections = Vec::new();
    if let Some(desc) = descriptor {
        let program_modules: HashSet<&str> =
            pruned.modules.iter().map(|m| m.name.as_str()).collect();
        request::attach_plugin_projections_into(
            compilation,
            |name| program_modules.contains(name),
            desc,
            &mut projections,
            &mut inputs,
            &mut input_bytes,
        );
    }
    let request = BuildRequest {
        target: TargetRequest {
            backend_api: flick_backend::VERSION.into(),
            ir_version: flick_ir::VERSION.into(),
            language_version: "0.1.0".into(),
            runtime_abis: request::runtime_abis("0.1.0"),
            environment: env_wire,
            tags: environment.tags.iter().cloned().collect(),
            host_package: environment.host_package.clone(),
            profile: Profile::Debug,
            mode: Mode::WholeProgram,
            required_capabilities,
            options: req_options,
        },
        backend: pin.clone(),
        program: program_cbor,
        module_root: None,
        modules,
        sources: req_sources,
        entries: req_entries,
        test_roots: Vec::new(),
        foreign: Vec::new(),
        inline_foreign,
        projections,
        package_targets: Vec::new(),
        root_handlers: Vec::new(),
        inputs,
        toolchains: Vec::new(),
        runtime_dependencies: Vec::new(),
        declared_dependencies: None,
        exports,
        headers,
    };
    (request, files, input_bytes)
}

fn collect_storage_capabilities(
    modules: &[ModuleInput],
    entries: &[Entry],
    exports: &[HostExport],
    view: &ProgramView<'_>,
) -> Vec<Capability> {
    let own = modules
        .iter()
        .filter(|m| m.role == ModuleRole::Own)
        .map(|m| m.name.as_str());
    let roots = view
        .lang
        .iter()
        .map(|l| (l.module.as_str(), l.name.as_str()))
        .chain(
            entries
                .iter()
                .map(|e| (e.symbol.module.as_str(), e.symbol.name.as_str())),
        )
        .chain(
            exports
                .iter()
                .map(|e| (e.symbol.module.as_str(), e.symbol.name.as_str())),
        );
    let reached = view.reached_items_from(own, roots);
    let mut names = BTreeSet::new();
    for (module_view, items) in view.modules.iter().zip(reached) {
        module_view
            .module
            .each_storage_requirement_in(&items, |name, _| {
                names.insert(name);
            });
    }
    names
        .into_iter()
        .map(|name| Capability {
            name: name.into(),
            version: STORAGE_CAPABILITY_VERSION.into(),
        })
        .collect()
}

fn source_inputs(
    program_files: &[String],
    files: &[FileId],
    sources: &SourceMap,
) -> (Vec<Input>, Vec<Source>, BTreeMap<String, Vec<u8>>) {
    let mut input_bytes = BTreeMap::new();
    let mut inputs = Vec::new();
    let mut req_sources = Vec::new();
    for (i, name) in program_files.iter().enumerate() {
        let file = sources.get(files[i]);
        let id = format!("source/{i}");
        let raw = file.text.as_bytes().to_vec();
        inputs.push(Input {
            id: id.clone(),
            kind: InputKind::Source,
            sha256: sha256(&raw),
            size: u64::try_from(raw.len()).unwrap_or(u64::MAX),
        });
        input_bytes.insert(id.clone(), raw);
        req_sources.push(Source {
            name: name.clone(),
            input: id,
            line_starts: file.line_starts().to_vec(),
        });
    }
    (inputs, req_sources, input_bytes)
}

fn map_check_diagnostic(
    d: flick_backend::Diagnostic,
    backend_id: &str,
    files: &[FileId],
    sources: &SourceMap,
) -> Diagnostic {
    let code = codes::lookup(&format!("FLICK-{}", d.code))
        .map(|info| info.code)
        .or_else(|| codes::plugin(backend_id, &d.code))
        .unwrap_or(codes::P013);
    let severity = match d.severity {
        flick_backend::Severity::Error => Severity::Error,
        flick_backend::Severity::Warning => Severity::Warning,
        flick_backend::Severity::Note => Severity::Note,
    };
    let mut message = d.message;
    for note in &d.notes {
        message.push_str("\nnote: ");
        message.push_str(note);
    }
    let mut mapped = Diagnostic::new(code, severity, message);
    if let Some(span) = d.span
        && let Some(&file_id) = files.get(span.file as usize)
    {
        let text = &sources.get(file_id).text;
        let start = span.start as usize;
        let end = span.end as usize;
        if start <= end
            && end <= text.len()
            && text.is_char_boundary(start)
            && text.is_char_boundary(end)
        {
            mapped.span = Some(Span::new(file_id, span.start, span.end));
        }
    }
    mapped
}

#[cfg(test)]
#[path = "check_target_tests.rs"]
mod tests;
