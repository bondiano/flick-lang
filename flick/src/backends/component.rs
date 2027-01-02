//! A verified package invocation. No component failure calls native codegen.

mod lazy;
mod outputs;
mod support;
mod units;

pub(crate) use lazy::{Lazy, Source};

use std::collections::BTreeMap;
use std::mem;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, PoisonError};
use std::thread;
use std::time::{Duration, Instant};

use flick_backend::host::WasmBackend;
use flick_backend::{
    Backend, BackendId, BackendPin, Descriptor, Failure, Generated, LAUNCH_RUNTIME_PLATFORM,
    Limits, OptionValue, Policy, RuntimeDependency, cache_key,
};
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::parallel::drop_apart;
use flick_core::project::config::BackendPackage;
use flick_core::project::{Compilation, Project};
use flick_core::source::{FileId, SourceMap, Span};
use flick_core::world::{current_world, enter_world};

use super::request::{Prepared, record_sizes};
use super::tools::{self, Tool};
use super::{failure, launch, runtimes};
use crate::artifact::Artifact;
use crate::builtins;
use crate::commands::build::Purpose;
use crate::commands::build::{BuildPlan, Emission};
use crate::component;
use crate::sources::FsHost;
use crate::static_areas::StaticAreas;
use crate::timings;
use support::{
    host_preflight, record_generation, record_stage_timings, reserved_outputs, standalone_files,
};

pub(crate) struct Package {
    pin: BackendPin,
    root: PathBuf,
    backend: Arc<lazy::Lazy>,
    tools: Vec<Tool>,
    /// The tools `[tools]` lets the steps of this backend run.
    allowed: Vec<String>,
    /// Runtime pins resolved for `cache_identity` before compilation and
    /// consumed once by `artifacts` so one build does not re-hash the same
    /// installed runtime tree before its post-build cache check.
    prebuild_runtime: Mutex<Option<(Vec<OptionValue>, Vec<RuntimeDependency>)>>,
}

impl Package {
    pub(super) fn load(project: &Project, package: &BackendPackage) -> Result<Self, Diagnostic> {
        let pin = BackendPin {
            identity: BackendId {
                id: package.id.clone(),
                version: package.version.clone(),
            },
            sha256: package.sha256.clone(),
        };
        let source = Source::File(project.root.join(&package.component));
        Self::from_source(&project.root, pin, source, Some(&project.config.tools))
    }

    /// The component of `pin` in `source`, read and loaded only when a call
    /// needs it (see `lazy`).
    pub(super) fn from_source(
        root: &Path,
        pin: BackendPin,
        source: Source,
        allowed: Option<&BTreeMap<String, Vec<String>>>,
    ) -> Result<Self, Diagnostic> {
        let backend = Arc::new(lazy::Lazy::new(pin.clone(), source).map_err(failure)?);
        runtimes::selected(&pin, &backend);
        let descriptor = backend.descriptor();
        let t_tools = timings::enabled().then(Instant::now);
        // outside a project only `--allow-tool` grants a tool
        let allowed = allowed.map_or_else(
            || super::allowed_tools().to_vec(),
            |tools| tools.get(&pin.identity.id).cloned().unwrap_or_default(),
        );
        // a launch runs on a declared launch runtime without `[tools]`; a step needs its tool allowed
        let mut ids: Vec<&str> = allowed.iter().map(String::as_str).collect();
        for rt in &descriptor.launch_runtimes {
            if !ids.contains(&rt.as_str()) {
                ids.push(rt.as_str());
            }
        }
        let tools = ids
            .into_iter()
            .filter_map(|id| Tool::find(id, None).ok())
            .collect();
        if let Some(t) = t_tools {
            timings::phase("backend component tools discovery", t.elapsed());
        }
        Ok(Self {
            pin,
            root: root.to_path_buf(),
            backend,
            tools,
            allowed,
            prebuild_runtime: Mutex::new(None),
        })
    }

    pub(crate) fn pin(&self) -> BackendPin {
        self.pin.clone()
    }

    pub(crate) fn descriptor(&self) -> flick_backend::Descriptor {
        self.backend.descriptor().clone()
    }

    /// The loaded component, compiled once a process.
    pub(crate) fn wasm(&self) -> Result<Arc<WasmBackend>, String> {
        self.backend.wasm().cloned()
    }

    /// Starts loading the component and reading the lowered built-in modules,
    /// with what a build asks of them all, on other threads, for a build that
    /// compiles once the built-in modules fit. Their first user waits for each
    /// and sees a failed load as if it had loaded it itself.
    pub(crate) fn prefetch(&self, stages_by_class: bool) {
        let backend = Arc::clone(&self.backend);
        let world = current_world();
        // a thread that cannot start leaves the work to the first user
        let _ = thread::Builder::new()
            .name("component load".into())
            .spawn(move || backend.wasm().is_ok());
        let _ = thread::Builder::new()
            .name("built-in modules".into())
            .spawn(move || {
                enter_world(world);
                builtins::warm_index(stages_by_class);
            });
    }

    pub(crate) fn doctor_packages(&self) -> Vec<(Option<bool>, String, String)> {
        super::foreign::doctor_packages(&*self.backend, &self.root)
    }

    pub(super) fn check_runtime(&self, options: &[OptionValue]) -> Option<Diagnostic> {
        super::foreign::check_runtime_with(&*self.backend, &self.root, options)
    }

    /// Legacy descriptors require every launch runtime. A multi-platform backend
    /// can identify the subset needed for one platform without granting new tools;
    /// once a backend declares platform-scoped launch runtimes, platforms with no
    /// matching capability need zero external launch runtimes (e.g. native ELF).
    fn missing_runtime<'a>(&self, descriptor: &'a Descriptor, platform: &str) -> Option<&'a str> {
        let prefix = format!("{LAUNCH_RUNTIME_PLATFORM}{platform}.");
        let selected = || {
            descriptor
                .capabilities
                .iter()
                .filter(|c| c.version == "0.1.0")
                .filter_map(|c| c.name.strip_prefix(&prefix))
        };
        let scoped = descriptor
            .capabilities
            .iter()
            .any(|c| c.version == "0.1.0" && c.name.starts_with(LAUNCH_RUNTIME_PLATFORM));
        descriptor
            .launch_runtimes
            .iter()
            .map(String::as_str)
            .find(|id| {
                (!scoped || selected().any(|rt| rt == *id))
                    && !self.tools.iter().any(|tool| tool.pin.id == *id)
            })
    }

    #[allow(clippy::too_many_lines)]
    pub(crate) fn artifacts(
        &self,
        host: &FsHost,
        sources: &mut SourceMap,
        project: Option<&Project>,
        compilation: &Compilation,
        output: &BuildPlan,
    ) -> Emission {
        let timing = timings::enabled();
        let emission_start = timing.then(Instant::now);
        let mut attributed = Duration::ZERO;
        let t_preflight = timing.then(Instant::now);
        let diagnostics = host_preflight(project, compilation, output);
        if !diagnostics.is_empty() {
            return Emission {
                artifacts: vec![],
                diagnostics,
            };
        }
        let descriptor = self.backend.describe();
        if let Some(t) = t_preflight {
            let d = t.elapsed();
            attributed = attributed.saturating_add(d);
            timings::phase("backend preflight & descriptor", d);
        }
        let t_prepare = timing.then(Instant::now);
        let mut prepared = Prepared::prepare(
            host,
            sources,
            project,
            compilation,
            output,
            self.pin.clone(),
            &descriptor,
        );
        if let Some(t) = t_prepare {
            let d = t.elapsed();
            attributed = attributed.saturating_add(d);
            timings::phase("backend prepare request", d);
        }
        if !matches!(output.purpose, Purpose::Build | Purpose::Inspect)
            && let Some(runtime) =
                self.missing_runtime(&descriptor, &prepared.request.target.environment.platform)
        {
            prepared.diagnostics.push(failure(format!(
                "the selected operation requires the `{runtime}` runtime on PATH"
            )));
        }
        if prepared
            .diagnostics
            .iter()
            .any(|d| d.severity == Severity::Error)
        {
            return Emission {
                artifacts: vec![],
                diagnostics: prepared.diagnostics,
            };
        }
        let t_runtime = timing.then(Instant::now);
        let wire_options = output.options.to_wire();
        prepared.request.runtime_dependencies = if output.purpose == Purpose::Inspect {
            Vec::new()
        } else {
            match self.runtime_dependencies(&wire_options) {
                Ok(pins) => pins,
                Err(diagnostic) => {
                    return Emission {
                        artifacts: vec![],
                        diagnostics: vec![diagnostic],
                    };
                }
            }
        };
        if let Some(t) = t_runtime {
            let d = t.elapsed();
            attributed = attributed.saturating_add(d);
            timings::phase("backend runtime dependencies", d);
        }
        timings::timed("backend prepare: reached items", || {
            prepared.keep_reached_items(output);
        });
        prepared.request.toolchains = self.tools.iter().map(|t| t.pin.clone()).collect();
        let reserved = if output.purpose == Purpose::Inspect {
            Vec::new()
        } else {
            reserved_outputs(&prepared, project)
        };
        let environment = tools::settable();
        component::cancel_on_signals();
        let generation = prepared.with_optional_go_templates(|prepared| {
            let toolchains = prepared.request.toolchains.clone();
            let policy = Policy {
                toolchains: &toolchains,
                environment: &environment,
                reserved_paths: &reserved,
                limits: Limits::default(),
                authorize_step: &tools::authorize,
                authorize_launch: &tools::authorize_launch,
            };
            let started = Instant::now();
            let in_units = self.units(prepared, output, &policy)?;
            attributed = attributed.saturating_add(started.elapsed());
            if let Some(generated) = in_units {
                return Ok(generated);
            }
            let backend = self
                .backend
                .generator(output.options.backend_fuel)
                .map_err(Failure::Rejected)?;
            let view = prepared.program.as_view();
            let bytes = &prepared.bytes;
            if timing {
                match flick_backend::generate_program_with_timings(
                    &*backend,
                    &mut prepared.request,
                    &view,
                    &policy,
                    |id| bytes.get(id).cloned(),
                    output.cacheable,
                ) {
                    Ok((generated, stages)) => {
                        attributed = attributed.saturating_add(record_stage_timings(&stages));
                        let named = Instant::now();
                        record_generation(
                            &cache_key(&prepared.request),
                            stages.total,
                            stages.operations(),
                        );
                        attributed = attributed.saturating_add(named.elapsed());
                        record_sizes(
                            u64::try_from(prepared.request.program.len()).unwrap_or(u64::MAX),
                            &prepared.request.inputs,
                        );
                        Ok(generated)
                    }
                    Err(err) => Err(err),
                }
            } else {
                flick_backend::generate_program(
                    &*backend,
                    &mut prepared.request,
                    &view,
                    &policy,
                    |id| bytes.get(id).cloned(),
                    output.cacheable,
                )
            }
        });
        let mut steps_dur = Duration::ZERO;
        let mut emission = self.finish_generation(
            generation,
            &mut prepared,
            output,
            &descriptor,
            project.is_some(),
            &mut steps_dur,
        );
        if timing {
            attributed = attributed.saturating_add(steps_dur);
            timings::phase("backend external tool steps", steps_dur);
        }
        if project.is_none() && output.purpose != Purpose::Inspect {
            standalone_files(&mut emission);
        }
        if output.purpose != Purpose::Inspect && self.backend.is_loaded() {
            // keeps the answer, or the next build loads the component for it
            let _ = runtimes::installed(&*self.backend, &self.root);
        }
        emission.diagnostics.splice(0..0, prepared.diagnostics);
        drop_apart((prepared.program, prepared.request, prepared.bytes));
        if let Some(start) = emission_start {
            let total = start.elapsed();
            timings::phase(
                "backend emission residual",
                total.saturating_sub(attributed),
            );
        }
        emission
    }

    fn finish_generation(
        &self,
        result: Result<Generated, Failure>,
        prepared: &mut Prepared,
        output: &BuildPlan,
        descriptor: &flick_backend::Descriptor,
        in_project: bool,
        steps_dur: &mut Duration,
    ) -> Emission {
        match result {
            Ok(generated) if output.purpose == Purpose::Inspect => {
                let result = generated.result();
                Emission {
                    artifacts: result
                        .artifacts
                        .iter()
                        .cloned()
                        .map(Artifact::from)
                        .collect(),
                    diagnostics: (result.diagnostics.iter())
                        .map(|d| self.diagnostic(d, &prepared.files))
                        .collect(),
                }
            }
            Ok(generated) => {
                let started = timings::enabled().then(|| (Instant::now(), *steps_dur));
                let written = self.outputs(
                    &generated, prepared, output, descriptor, in_project, steps_dur,
                );
                // part of the residual; the steps are their own phase
                if let Some((started, before)) = started {
                    let steps = steps_dur.saturating_sub(before);
                    timings::phase("backend outputs", started.elapsed().saturating_sub(steps));
                }
                if let Err(diagnostic) = written {
                    return Emission {
                        artifacts: vec![],
                        diagnostics: vec![*diagnostic],
                    };
                }
                Emission {
                    artifacts: mem::take(&mut prepared.shared),
                    diagnostics: (generated.result().diagnostics.iter())
                        .map(|d| self.diagnostic(d, &prepared.files))
                        .collect(),
                }
            }
            Err(Failure::Rejected(diagnostics)) => self.rejected(&diagnostics, &prepared.files),
            Err(why) => Emission {
                artifacts: vec![],
                diagnostics: vec![failure(format!(
                    "backend {}@{}#{} on {}/{}: {why}",
                    self.pin.identity.id,
                    self.pin.identity.version,
                    self.pin.sha256,
                    prepared.request.target.environment.backend,
                    prepared.request.target.environment.platform,
                ))],
            },
        }
    }

    fn runtime_dependencies(
        &self,
        options: &[OptionValue],
    ) -> Result<Vec<RuntimeDependency>, Diagnostic> {
        let cached = self
            .prebuild_runtime
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .take();
        if let Some((cached_options, pins)) = cached
            && cached_options == options
        {
            return Ok(pins);
        }
        runtimes::runtime(&*self.backend, &self.root, options).map_err(failure)
    }

    fn rejected(&self, diagnostics: &[flick_backend::Diagnostic], files: &[FileId]) -> Emission {
        let mut diagnostics: Vec<_> = diagnostics
            .iter()
            .map(|d| self.diagnostic(d, files))
            .collect();
        if !diagnostics.iter().any(|d| d.severity == Severity::Error) {
            diagnostics.push(failure("backend refused the build"));
        }
        Emission {
            artifacts: vec![],
            diagnostics,
        }
    }

    pub(super) fn run_paths(&self, files: &[Artifact]) -> Vec<(String, String)> {
        launch::run_paths(files, &self.pin)
    }

    /// The static areas each entry of a build reserves.
    pub(crate) fn static_areas(&self, files: &[Artifact]) -> StaticAreas {
        launch::static_areas(files, &self.pin)
    }

    pub(crate) fn runtime(&self, files: &[Artifact]) -> Vec<RuntimeDependency> {
        launch::runtime(files, &self.pin)
    }

    pub(super) fn cache_identity(&self, options: &[OptionValue]) -> String {
        let runtimes = match runtimes::runtime(&*self.backend, &self.root, options) {
            Ok(pins) => {
                *self
                    .prebuild_runtime
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner) =
                    Some((options.to_vec(), pins.clone()));
                pins
            }
            Err(_) => Vec::new(),
        };
        format!(
            "{:?} {:?} {:?} {:?}",
            self.pin,
            runtimes,
            self.allowed,
            self.tools.iter().map(|t| &t.pin).collect::<Vec<_>>()
        )
    }

    pub(super) fn accepts_cached(&self, files: &[Artifact]) -> bool {
        let Ok(installed) = runtimes::installed(&*self.backend, &self.root) else {
            return false;
        };
        launch::validate(
            files,
            &self.pin,
            &self.tools.iter().map(|t| t.pin.clone()).collect::<Vec<_>>(),
            &installed,
        )
        .is_ok()
    }

    fn diagnostic(&self, diagnostic: &flick_backend::Diagnostic, files: &[FileId]) -> Diagnostic {
        let code = codes::lookup(&format!("FLICK-{}", diagnostic.code))
            .map(|info| info.code)
            .or_else(|| codes::plugin(&self.pin.identity.id, &diagnostic.code))
            .unwrap_or(codes::P013);
        let severity = match diagnostic.severity {
            flick_backend::Severity::Error => Severity::Error,
            flick_backend::Severity::Warning => Severity::Warning,
            flick_backend::Severity::Note => Severity::Note,
        };
        let mut message = format!(
            "{}\nbackend {}@{}#{}",
            diagnostic.message, self.pin.identity.id, self.pin.identity.version, self.pin.sha256
        );
        for note in &diagnostic.notes {
            message.push_str("\nnote: ");
            message.push_str(note);
        }
        let mut mapped = Diagnostic::new(code, severity, message);
        if let Some(span) = diagnostic.span {
            mapped.span = Some(Span::new(files[span.file as usize], span.start, span.end));
        }
        mapped
    }
}
