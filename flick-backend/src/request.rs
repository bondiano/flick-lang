use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{FileId, Program, ProgramView};

use crate::storage;
use crate::validate::{Budget, Limits, id, runtime_dependency, string};
use crate::{BuildRequest, InputKind, Inputs, Mode, ModuleInput, ModuleRole, VERSION};

mod graph;
mod sources;

pub use sources::{validate_source_spans, validate_source_spans_view};

/// Validate the closed graph and all referenced side inputs before target
/// preflight. This is structural validation, not a proof of IR semantics.
pub fn validate_request(
    request: &BuildRequest,
    inputs: &mut dyn Inputs,
    limits: Limits,
) -> Result<Program, String> {
    validate_size(request, limits)?;
    validate_request_sized(request, inputs, limits)
}

/// Same structural validation as [`validate_request`], checking a host-built
/// [`ProgramView`] directly before encoding it into `request.program`.
pub fn validate_request_program(
    request: &BuildRequest,
    program: &ProgramView<'_>,
    inputs: &mut dyn Inputs,
    limits: Limits,
) -> Result<(), String> {
    validate_size(request, limits)?;
    validate_request_program_sized(request, program, inputs, limits)
}

fn validate_header(request: &BuildRequest) -> Result<(), String> {
    if request.target.backend_api != VERSION {
        return Err("request is for another backend API".into());
    }
    if request.backend.sha256.len() != 64
        || !request
            .backend
            .sha256
            .bytes()
            .all(|b| b.is_ascii_digit() || matches!(b, b'a'..=b'f'))
    {
        return Err("backend component needs a lowercase SHA-256 pin".into());
    }
    Ok(())
}

/// [`validate_request`] when the caller has already verified the request's
/// serialized size against `limits`.
pub(crate) fn validate_request_sized(
    request: &BuildRequest,
    inputs: &mut dyn Inputs,
    limits: Limits,
) -> Result<Program, String> {
    validate_header(request)?;
    let program = Program::from_cbor(&request.program).map_err(|e| e.to_string())?;
    validate_request_program_body(request, &program.as_view(), inputs, limits)?;
    Ok(program)
}

/// [`validate_request_program`] when the caller handles the serialized request
/// size check (for example, right after encoding `program` in the driver).
pub(crate) fn validate_request_program_sized(
    request: &BuildRequest,
    program: &ProgramView<'_>,
    inputs: &mut dyn Inputs,
    limits: Limits,
) -> Result<(), String> {
    validate_request_program_body(request, program, inputs, limits)
}

fn validate_request_program_body(
    request: &BuildRequest,
    program: &ProgramView<'_>,
    inputs: &mut dyn Inputs,
    limits: Limits,
) -> Result<(), String> {
    validate_around(request, program, inputs, limits, |modules, texts| {
        if let Some(reason) = storage::undeclared_view(request, program) {
            return Err(reason);
        }
        let external = |name: &str| {
            modules
                .get(name)
                .is_some_and(|m| m.role == ModuleRole::External && m.interface.is_some())
        };
        let problems = flick_ir::validate_view(program, &external, &program_files(program)?);
        if !problems.is_empty() {
            return Err(invalid_ir(&problems));
        }
        validate_source_spans_view(program, texts)
    })
}

pub(crate) fn invalid_ir(problems: &[String]) -> String {
    format!("invalid backend IR: {}", problems.join("; "))
}

/// The files the spans of `program` may name.
pub(crate) fn program_files(program: &ProgramView<'_>) -> Result<BTreeSet<FileId>, String> {
    (0..program.files.len())
        .map(|i| u32::try_from(i).map(FileId::new))
        .collect::<Result<_, _>>()
        .map_err(|_| "too many program source files".into())
}

/// Validates everything of a request but the code of its modules, which it
/// leaves to `code` with the metadata of the modules and the source texts.
pub(crate) fn validate_around(
    request: &BuildRequest,
    program: &ProgramView<'_>,
    inputs: &mut dyn Inputs,
    limits: Limits,
    code: impl FnOnce(&BTreeMap<&str, &ModuleInput>, &[&str]) -> Result<(), String>,
) -> Result<(), String> {
    validate_header(request)?;
    if request.target.ir_version != program.ir_version {
        return Err("request IR version differs from its program".into());
    }
    let mut ids = BTreeSet::new();
    let mut manifest = BTreeMap::new();
    let mut size = 0_u64;
    for input in &request.inputs {
        id(&input.id, &mut ids, limits)?;
        size = size
            .checked_add(input.size)
            .ok_or("side input size overflow")?;
        if size > u64::try_from(limits.request_bytes).unwrap_or(u64::MAX) {
            return Err("backend side inputs exceed their total input limit".into());
        }
        manifest.insert(input.id.as_str(), input.kind);
    }
    let declared = inputs.declared().cloned();
    let owned_texts;
    let text_refs: Vec<&str> = if let Some(declared) = &declared {
        sources::validate_declared(request, &program.files, &manifest, declared)?
    } else {
        owned_texts = sources::validate(request, &program.files, &manifest, inputs)?;
        owned_texts.iter().map(|s| s.as_str()).collect()
    };
    let modules = graph::modules(request, program, &manifest, limits)?;
    code(&modules, &text_refs)?;
    sources::validate_inline_spans(request, &text_refs)?;
    sources::validate_export_spans(request, &text_refs)?;
    match (&request.target.mode, &request.module_root) {
        (Mode::WholeProgram, None) => {}
        (Mode::PerModule, Some(root))
            if modules
                .get(root.as_str())
                .is_some_and(|m| m.role == ModuleRole::Own) => {}
        (Mode::WholeProgram, Some(_)) => {
            return Err("whole-program mode cannot set a module root".into());
        }
        (Mode::PerModule, None) => {
            return Err("per-module mode requires a module root".into());
        }
        (Mode::PerModule, Some(root)) => {
            return Err(format!(
                "per-module root `{root}` must name an own module in the graph"
            ));
        }
    }
    graph::roots(request, &modules)?;
    side_data(request, &manifest, &modules, limits)?;
    Ok(())
}

/// Serializes all metadata of a [`BuildRequest`] while accounting for the raw
/// `program` byte slice in O(1), avoiding byte-by-byte CBOR integer encoding.
#[derive(serde::Serialize)]
pub(crate) struct RequestMetadata<'a> {
    target: &'a crate::TargetRequest,
    backend: &'a crate::BackendPin,
    program_len: usize,
    module_root: &'a Option<String>,
    modules: &'a [ModuleInput],
    sources: &'a [crate::Source],
    entries: &'a [crate::Entry],
    test_roots: &'a [crate::Symbol],
    foreign: &'a [crate::ForeignBinding],
    inline_foreign: &'a [crate::InlineForeign],
    projections: &'a [crate::Projection],
    package_targets: &'a [crate::PackageTarget],
    root_handlers: &'a [crate::RootHandler],
    inputs: &'a [crate::Input],
    toolchains: &'a [crate::Toolchain],
    runtime_dependencies: &'a [crate::RuntimeDependency],
    declared_dependencies: &'a Option<Vec<String>>,
    exports: &'a [crate::HostExport],
    headers: &'a Option<crate::HeaderRequest>,
}

impl<'a> RequestMetadata<'a> {
    pub(crate) fn of(request: &'a BuildRequest) -> Self {
        Self {
            target: &request.target,
            backend: &request.backend,
            program_len: request.program.len(),
            module_root: &request.module_root,
            modules: &request.modules,
            sources: &request.sources,
            entries: &request.entries,
            test_roots: &request.test_roots,
            foreign: &request.foreign,
            inline_foreign: &request.inline_foreign,
            projections: &request.projections,
            package_targets: &request.package_targets,
            root_handlers: &request.root_handlers,
            inputs: &request.inputs,
            toolchains: &request.toolchains,
            runtime_dependencies: &request.runtime_dependencies,
            declared_dependencies: &request.declared_dependencies,
            exports: &request.exports,
            headers: &request.headers,
        }
    }
}

pub(crate) fn measure_size(request: &BuildRequest, limits: Limits) -> Result<usize, String> {
    let remaining = limits
        .request_bytes
        .checked_sub(request.program.len())
        .ok_or_else(|| "backend request exceeds its total input limit".to_owned())?;
    let mut budget = Budget(remaining);
    ciborium::into_writer(&RequestMetadata::of(request), &mut budget)
        .map_err(|_| "backend request exceeds its total input limit".to_owned())?;
    Ok(request.program.len() + (remaining - budget.0))
}

pub(super) fn validate_size(request: &BuildRequest, limits: Limits) -> Result<(), String> {
    measure_size(request, limits).map(|_| ())
}

fn side_data(
    request: &BuildRequest,
    manifest: &BTreeMap<&str, InputKind>,
    modules: &BTreeMap<&str, &ModuleInput>,
    limits: Limits,
) -> Result<(), String> {
    let mut projections = BTreeSet::new();
    for projection in &request.projections {
        if !modules.contains_key(projection.module.as_str())
            || manifest.get(projection.input.as_str()) != Some(&InputKind::TargetFacts)
            || !projections.insert((&projection.module, &projection.schema.name))
        {
            return Err("invalid or duplicate compiler projection input".into());
        }
    }
    for foreign in &request.foreign {
        if !modules.contains_key(foreign.module.as_str())
            || foreign
                .inputs
                .iter()
                .any(|i| manifest.get(i.as_str()) != Some(&InputKind::Foreign))
        {
            return Err("foreign binding references an undeclared foreign input".into());
        }
    }
    for inline in &request.inline_foreign {
        if !modules.contains_key(inline.module.as_str()) {
            return Err("inline foreign entry references an unknown module".into());
        }
        if let Some(name) = &inline.name {
            string(name, limits)?;
            if name.is_empty() {
                return Err("empty inline foreign binding name".into());
            }
        }
        if inline.code.contains('\0') {
            return Err("inline foreign code contains NUL".into());
        }
    }
    let mut runtimes = BTreeSet::new();
    for dependency in &request.runtime_dependencies {
        runtime_dependency(dependency, limits)?;
        if !runtimes.insert(&dependency.package) {
            return Err("duplicate backend runtime dependency".into());
        }
    }
    for export in &request.exports {
        if !modules.contains_key(export.symbol.module.as_str()) {
            return Err("host export references an unknown module".into());
        }
        string(&export.name, limits)?;
        string(&export.symbol.name, limits)?;
        if export.symbol.name.is_empty() {
            return Err("empty host export symbol name".into());
        }
    }
    if let Some(headers) = &request.headers
        && let Some(format) = &headers.format
    {
        string(format, limits)?;
        if format.is_empty() {
            return Err("empty header projection format".into());
        }
    }
    if let Some(declared) = &request.declared_dependencies {
        if declared.len() > limits.files {
            return Err("declared dependency count exceeds its limit".into());
        }
        for name in declared {
            string(name, limits)?;
            if name.is_empty() {
                return Err("empty declared dependency name".into());
            }
        }
    }
    Ok(())
}
