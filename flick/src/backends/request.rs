//! Plain frontend data supplied to an isolated code generator. Compiler
//! objects and callbacks stop at this host boundary.

use std::collections::{BTreeMap, HashSet};
use std::time::Instant;

use flick_backend::{
    Abi, BackendPin, BuildRequest, Descriptor, Entry, ForeignBinding, Input, InputKind,
    ModuleInput, ModuleRole, PackageTarget, Projection, RootHandler, Source, Symbol,
};
#[cfg(test)]
use flick_backend::{Mode, Profile};

use flick_core::build;
use flick_core::codegen;
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::iface::{self, Target};
use flick_core::project::{self, Compilation, Host, Project};
use flick_core::source::{FileId, SourceMap};
use flick_core::types;

use crate::artifact::Artifact;
use crate::commands::build::BuildPlan;
#[cfg(test)]
use crate::commands::build::Purpose;
use crate::commands::build::settings::with_settings;
use crate::sources::FsHost;
use crate::timings;

mod assets;
#[cfg(test)]
mod assets_tests;
#[cfg(test)]
mod component_tests;
mod exports;
mod go;
mod go_templates;
#[cfg(test)]
mod go_tests;
mod inline;
#[cfg(test)]
mod inline_tests;
#[cfg(test)]
mod interface_tests;
mod interfaces;
mod javascript;
mod javascript_facts;
mod plugin_effects;
#[cfg(test)]
mod plugin_projection_tests;
mod program;
#[cfg(test)]
mod projection_tests;
mod resources;
mod storage;
mod target;
#[cfg(test)]
mod tests;

pub(super) use exports::{check_header_request, collect_own_host_exports};
pub(super) use inline::collect_inline_foreign;
pub(super) use plugin_effects::plugin_effects;
pub(super) use program::{PreparedProgram, check_program, reference_program};
use program::{Reachability, build_program};
pub(crate) use resources::path_option_files;
pub(super) use resources::resource_inputs;
pub(super) use target::runtime_abis;
use target::target;

pub(super) struct Prepared {
    pub request: BuildRequest,
    pub program: PreparedProgram,
    pub bytes: BTreeMap<String, Vec<u8>>,
    pub files: Vec<FileId>,
    pub shared: Vec<Artifact>,
    pub diagnostics: Vec<Diagnostic>,
}

impl Prepared {
    /// Prepare a backend request and its borrowed [`PreparedProgram`], leaving
    /// `request.program` empty until the driver validates the IR and encodes it.
    #[allow(clippy::too_many_lines)]
    pub(super) fn prepare(
        host: &FsHost,
        sources: &mut SourceMap,
        project: Option<&Project>,
        compilation: &Compilation,
        output: &BuildPlan,
        pin: BackendPin,
        descriptor: &Descriptor,
    ) -> Self {
        let timing = timings::enabled();
        let t_preflight = timing.then(Instant::now);
        let package = project.and_then(|p| project::project_name(host, p));
        let (target_request, module_root) = target(project, compilation, output, descriptor);
        let declared_dependencies = declared_dependencies(host, project, compilation, output);
        let preflight_diagnostics = javascript_preflight(
            host,
            sources,
            project,
            compilation,
            output,
            descriptor,
            declared_dependencies.as_deref(),
        );
        let pruned;
        let compilation = if preflight_diagnostics
            .iter()
            .any(|d| d.severity == Severity::Error)
        {
            compilation
        } else {
            pruned = compilation.prune_for_environment(sources, output.stages_by_class);
            &pruned
        };
        if let Some(t) = t_preflight {
            timings::phase("backend prepare: preflight & prune", t.elapsed());
        }
        let entries = request_entries(output, project);
        let test_roots: Vec<Symbol> = output
            .suites
            .iter()
            .map(|module| Symbol {
                module: module.clone(),
                name: "tests".into(),
            })
            .collect();
        let t_program = timing.then(Instant::now);
        let reachability = Reachability::for_request(
            compilation,
            output,
            &entries,
            &test_roots,
            &target_request.environment,
            Some(descriptor),
        );
        let (program, files) =
            build_program(sources, compilation, output.stages_by_class, &reachability);
        if let Some(t) = t_program {
            timings::phase("backend prepare: program build", t.elapsed());
        }
        let (inline_foreign, host_exports, headers) =
            timings::timed("backend prepare: foreign & exports", || {
                let view = program.as_view();
                (
                    collect_inline_foreign(&view),
                    exports::collect_own_host_exports(&view, compilation),
                    exports::header_request(output, descriptor),
                )
            });
        let mut data = Self {
            request: BuildRequest {
                target: target_request,
                backend: pin,
                program: Vec::new(),
                module_root,
                modules: vec![],
                sources: vec![],
                entries,
                test_roots,
                foreign: vec![],
                inline_foreign,
                projections: vec![],
                package_targets: vec![],
                root_handlers: vec![],
                inputs: vec![],
                toolchains: vec![],
                runtime_dependencies: vec![],
                declared_dependencies,
                exports: host_exports,
                headers,
            },
            program,
            bytes: BTreeMap::new(),
            files,
            shared: vec![],
            diagnostics: preflight_diagnostics,
        };
        timings::timed("backend prepare: source inputs", || {
            let file_names = data.program.files.clone();
            for (i, name) in file_names.into_iter().enumerate() {
                let file = sources.get(data.files[i]);
                let input = data.input(
                    format!("source/{i}"),
                    InputKind::Source,
                    file.text.as_bytes().to_vec(),
                );
                data.request.sources.push(Source {
                    name,
                    input,
                    line_starts: file.line_starts().to_vec(),
                });
            }
        });
        let modules = data.modules(
            host,
            compilation,
            project,
            package.as_deref(),
            output,
            descriptor,
        );
        timings::timed("backend prepare: resources & environment", || match modules
            .and_then(|()| data.path_option_resources(project, output, descriptor))
        {
            Ok(()) => data.fill_environment_facts(descriptor, package.as_deref()),
            Err(error) => {
                data.shared.clear();
                data.diagnostics
                    .push(Diagnostic::new(codes::P010, Severity::Error, error));
            }
        });
        storage::prepare(&mut data, descriptor);

        data
    }

    /// Test helper that prepares the request and encodes `request.program`
    /// eagerly so unit tests can inspect or validate the wire CBOR bytes.
    #[cfg(test)]
    pub(super) fn new(
        host: &FsHost,
        sources: &mut SourceMap,
        project: Option<&Project>,
        compilation: &Compilation,
        output: &BuildPlan,
        pin: BackendPin,
        descriptor: &Descriptor,
    ) -> Self {
        let mut data = Self::prepare(host, sources, project, compilation, output, pin, descriptor);
        data.request.program = data.program.as_view().to_cbor();
        data
    }

    #[allow(clippy::too_many_arguments)]
    fn modules(
        &mut self,
        host: &FsHost,
        compilation: &Compilation,
        project: Option<&Project>,
        package: Option<&str>,
        output: &BuildPlan,
        descriptor: &Descriptor,
    ) -> Result<(), String> {
        let started = timings::enabled().then(Instant::now);
        let wants_interfaces = descriptor.reads_interfaces();
        let interfaces = build::published_interfaces(
            compilation,
            package,
            project.map(|p| p.root.as_path()),
            match self.request.target.environment.backend.as_str() {
                "js" => Some(&[Target::Js]),
                "go" => Some(&[Target::Go]),
                _ => None,
            },
        )?;
        let builtins: Vec<&str> = types::builtin_sources()
            .iter()
            .map(|(name, _)| *name)
            .collect();
        let mut seen: HashSet<&str> = HashSet::with_capacity(compilation.modules.len());
        for module in &compilation.modules {
            let interface = &interfaces[module.name.as_str()];
            let text = iface::write(interface)?;
            let input = wants_interfaces.then(|| {
                self.input(
                    format!("interface/{}", module.name),
                    InputKind::Interface,
                    text.as_bytes().to_vec(),
                )
            });
            self.shared.push(Artifact::source(
                format!("{}.iface", module.name.replace('.', "/")),
                text,
            ));
            seen.insert(module.name.as_str());
            self.request.modules.push(ModuleInput {
                name: module.name.clone(),
                role: ModuleRole::Own,
                package: module
                    .ir
                    .package
                    .clone()
                    .or_else(|| module.package.clone())
                    .or_else(|| package.map(str::to_owned)),
                output: codegen::module_path(&builtins, output.typescript, &module.name),
                interface: input,
            });
        }
        self.append_builtin_modules(&builtins, output, wants_interfaces, &mut seen)?;
        if let Some(started) = started {
            timings::phase("backend prepare: interface inputs", started.elapsed());
        }
        let wants = |name: &str| descriptor.projections.iter().any(|p| p.name == name);
        if wants("flick.go") {
            timings::timed("backend prepare: Go facts", || {
                self.go(host, project, compilation, output, descriptor);
            });
        }
        if wants("flick.javascript") || wants("flick.typescript") {
            timings::timed("backend prepare: JavaScript facts", || {
                self.javascript(host, project, compilation, output, &interfaces, descriptor);
            });
        } else if !wants("flick.go")
            && let Some(value_abi) = &descriptor.value_abi
        {
            self.generic_foreign_bindings(compilation, &value_abi.abi);
        }
        self.attach_plugin_projections(compilation, descriptor);
        Ok(())
    }

    /// Attaches plugin-projected `TargetFacts` for every module included in
    /// the request whenever `descriptor.projections` requests an exact
    /// `(schema, version)` match, deduplicating identical payloads by SHA-256.
    fn attach_plugin_projections(&mut self, compilation: &Compilation, descriptor: &Descriptor) {
        if descriptor.projections.is_empty() {
            return;
        }
        for module in &compilation.modules {
            if module.projections.is_empty() || !self.program.contains(&module.name) {
                continue;
            }
            for fact in &module.projections {
                if !descriptor
                    .projections
                    .iter()
                    .any(|p| p.name == fact.schema && p.version == fact.version)
                {
                    continue;
                }
                if self
                    .request
                    .projections
                    .iter()
                    .any(|p| p.module == module.name && p.schema.name == fact.schema)
                {
                    continue;
                }
                let sha256 = flick_backend::sha256(&fact.payload);
                let id = format!("projection/{}/{}/{sha256}", fact.schema, fact.version);
                if !self.bytes.contains_key(&id) {
                    self.input_hashed(
                        id.clone(),
                        InputKind::TargetFacts,
                        sha256,
                        fact.payload.clone(),
                    );
                }
                self.request.projections.push(Projection {
                    module: module.name.clone(),
                    schema: Abi {
                        name: fact.schema.clone(),
                        version: fact.version.clone(),
                    },
                    input: id,
                });
            }
        }
    }

    fn generic_foreign_bindings(&mut self, compilation: &Compilation, abi: &Abi) {
        let mut seen = HashSet::new();
        for module in &compilation.modules {
            for item in &module.ir.items {
                if let flick_ir::ItemKind::Foreign(foreign) = &item.kind
                    && let flick_ir::Binding::Module { from, .. } = &foreign.binding
                    && !from.starts_with("flick:")
                    && seen.insert((module.name.as_str(), from.as_str()))
                {
                    self.request.foreign.push(ForeignBinding {
                        module: module.name.clone(),
                        specifier: from.clone(),
                        resolved: from.clone(),
                        abi: abi.clone(),
                        inputs: Vec::new(),
                    });
                }
            }
        }
    }

    fn input(&mut self, id: String, kind: InputKind, bytes: Vec<u8>) -> String {
        let sha256 = flick_backend::sha256(&bytes);
        self.input_hashed(id, kind, sha256, bytes)
    }

    fn input_hashed(
        &mut self,
        id: String,
        kind: InputKind,
        sha256: String,
        bytes: Vec<u8>,
    ) -> String {
        self.request.inputs.push(Input {
            id: id.clone(),
            kind,
            sha256,
            size: u64::try_from(bytes.len()).expect("host input fits u64"),
        });
        self.bytes.insert(id.clone(), bytes);
        id
    }

    /// Record package targets and std root handlers for the selected environment.
    fn fill_environment_facts(&mut self, descriptor: &Descriptor, package: Option<&str>) {
        let environment = &self.request.target.environment;
        let mut packages: Vec<String> = self
            .request
            .modules
            .iter()
            .filter_map(|module| module.package.clone())
            .collect();
        if let Some(name) = package {
            packages.push(name.to_owned());
        }
        packages.sort();
        packages.dedup();
        let present: HashSet<_> = self
            .request
            .modules
            .iter()
            .map(|module| module.name.as_str())
            .collect();
        let environments = vec![environment.clone()];
        self.request.package_targets = packages
            .into_iter()
            .map(|package| PackageTarget {
                package,
                environments: environments.clone(),
            })
            .collect();
        let services: Vec<&str> = descriptor
            .handled_services
            .iter()
            .filter(|entry| {
                entry.environment.backend == environment.backend
                    && entry.environment.platform == environment.platform
            })
            .flat_map(|entry| entry.services.iter().map(String::as_str))
            .collect();
        self.request.root_handlers = build::target_preflight::std_root_handlers_for(services)
            .into_iter()
            .filter(|(service_module, _, handler_module, _)| {
                present.contains(service_module) && present.contains(handler_module)
            })
            .map(
                |(service_module, service_name, handler_module, handler_name)| RootHandler {
                    environment: environment.clone(),
                    service: Symbol {
                        module: service_module.into(),
                        name: service_name.into(),
                    },
                    handler: Symbol {
                        module: handler_module.into(),
                        name: handler_name.into(),
                    },
                },
            )
            .collect();
    }
}

/// The request's byte counts for `--timings`: the program, every input by
/// kind, the inputs together and the whole request.
pub(super) fn record_sizes(program_bytes: u64, inputs: &[Input]) {
    let mut by_kind = BTreeMap::<&str, u64>::new();
    for input in inputs {
        let label = match input.kind {
            InputKind::Source => "source_bytes",
            InputKind::Foreign => "foreign_bytes",
            InputKind::Interface => "interface_bytes",
            InputKind::TargetFacts => "target_facts_bytes",
            InputKind::Resource => "resource_bytes",
            InputKind::Lockfile => "lockfile_bytes",
        };
        let total = by_kind.entry(label).or_default();
        *total = total.saturating_add(input.size);
    }
    let inputs_bytes = by_kind.values().fold(0_u64, |n, b| n.saturating_add(*b));
    timings::bytes("program_bytes", program_bytes);
    timings::bytes("inputs_bytes", inputs_bytes);
    for (label, bytes) in by_kind {
        timings::bytes(label, bytes);
    }
    timings::bytes("request_bytes", program_bytes.saturating_add(inputs_bytes));
}

fn declared_dependencies(
    host: &FsHost,
    project: Option<&Project>,
    compilation: &Compilation,
    output: &BuildPlan,
) -> Option<Vec<String>> {
    project.map(|p| {
        let mut deps = host.foreign(p).declared;
        deps.extend(
            compilation
                .target_dependencies
                .iter()
                .filter(|d| d.target == output.target)
                .map(|d| d.name.clone()),
        );
        deps.sort();
        deps.dedup();
        deps
    })
}

fn javascript_preflight(
    host: &FsHost,
    sources: &SourceMap,
    project: Option<&Project>,
    compilation: &Compilation,
    output: &BuildPlan,
    descriptor: &Descriptor,
    declared_dependencies: Option<&[String]>,
) -> Vec<Diagnostic> {
    let wants = |name: &str| descriptor.projections.iter().any(|p| p.name == name);
    let mut diagnostics = Vec::new();
    if wants("flick.javascript") || wants("flick.typescript") {
        let effect_bridge = if declared_dependencies
            .is_none_or(|deps| deps.iter().any(|d| d == "@flick-lang/effect-ts"))
        {
            codegen::EffectBridge::Available
        } else {
            codegen::EffectBridge::Absent
        };
        with_settings(
            host,
            project,
            compilation,
            output,
            effect_bridge,
            |settings| {
                build::javascript_preflight(compilation, sources, settings, &mut diagnostics);
            },
        );
    }
    diagnostics
}

fn request_entries(output: &BuildPlan, project: Option<&Project>) -> Vec<Entry> {
    output
        .entries
        .iter()
        .map(|(name, module)| Entry {
            name: name.clone(),
            symbol: Symbol {
                module: module.clone(),
                name: "main".into(),
            },
            runner: project
                .and_then(|p| p.config.entries.iter().find(|e| e.name == *name))
                .and_then(|e| e.runner.as_ref().map(|r| r.0.clone())),
        })
        .collect()
}
