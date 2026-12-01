//! A verified package invocation. No component failure calls native codegen.

mod outputs;
mod support;

use std::collections::BTreeMap;
use std::fs::File;
use std::io::Read;
use std::mem;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, Instant};

use flick_backend::host::{Budget, WasmBackend};
use flick_backend::{
    Backend, BackendId, BackendPin, Failure, Generated, Limits, OptionValue, Policy,
    RuntimeDependency,
};
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::project::config::BackendPackage;
use flick_core::project::{Compilation, Project};
use flick_core::source::{FileId, SourceMap, Span};

use super::request::Prepared;
use super::tools::{self, Tool};
use super::{failure, launch, runtimes};
use crate::artifact::Artifact;
use crate::commands::build::Purpose;
use crate::commands::build::{BuildPlan, Emission};
use crate::component;
use crate::sources::FsHost;
use crate::timings;
use support::{host_preflight, record_stage_timings, reserved_outputs, standalone_files};

pub(crate) struct Package {
    pin: BackendPin,
    root: PathBuf,
    backend: Arc<WasmBackend>,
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
        let limit = Limits::default().artifact_bytes;
        let mut bytes = Vec::new();
        timings::timed("backend component read", || {
            File::open(project.root.join(&package.component)).and_then(|f| {
                f.take(u64::try_from(limit).unwrap_or(u64::MAX) + 1)
                    .read_to_end(&mut bytes)
            })
        })
        .map_err(|e| failure(format!("cannot read backend component: {e}")))?;
        if bytes.len() > limit {
            return Err(failure("backend component exceeds its file size limit"));
        }
        Self::from_bytes(&project.root, pin, &bytes, Some(&project.config.tools))
    }

    pub(super) fn from_bytes(
        root: &Path,
        pin: BackendPin,
        bytes: &[u8],
        allowed: Option<&BTreeMap<String, Vec<String>>>,
    ) -> Result<Self, Diagnostic> {
        let timing = timings::enabled();
        let t_init = timing.then(Instant::now);
        let mut cache_hit = false;
        let digest = timings::timed("backend component digest", || flick_backend::sha256(bytes));
        let backend = if digest == pin.sha256
            && let Some(loaded) = runtimes::find(&pin)
        {
            cache_hit = true;
            loaded
        } else {
            let loaded = Arc::new(
                WasmBackend::load_with_cancellation(
                    component::engine().map_err(failure)?,
                    pin.clone(),
                    bytes,
                    Budget::default(),
                    component::cancellation().map_err(failure)?.clone(),
                )
                .map_err(|why| {
                    failure(format!(
                        "backend {}@{}#{}: {why}",
                        pin.identity.id, pin.identity.version, pin.sha256
                    ))
                })?,
            );
            runtimes::loaded(&pin, &loaded);
            loaded
        };
        if let Some(t) = t_init {
            let label = if cache_hit {
                "backend component init (in-process cache hit)"
            } else {
                "backend component init (wasmtime load)"
            };
            timings::phase(label, t.elapsed());
        }
        let descriptor = backend.describe();
        timings::timed("backend descriptor cache", || {
            super::options::save_descriptor(&pin.sha256, &descriptor);
        });
        let t_tools = timing.then(Instant::now);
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
        self.backend.describe()
    }

    pub(crate) fn doctor_packages(&self) -> Vec<(Option<bool>, String, String)> {
        super::foreign::doctor_packages(&self.backend, &self.root)
    }

    pub(super) fn check_runtime(&self, options: &[OptionValue]) -> Option<Diagnostic> {
        super::foreign::check_runtime_with(&self.backend, &self.root, options)
    }

    fn preflight(
        &self,
        project: Option<&Project>,
        compilation: &Compilation,
        output: &BuildPlan,
    ) -> Vec<Diagnostic> {
        let mut diagnostics = host_preflight(project, compilation, output);
        let descriptor = self.backend.describe();
        if !matches!(output.purpose, Purpose::Build | Purpose::Inspect) {
            for rt_id in &descriptor.launch_runtimes {
                if !self.tools.iter().any(|t| t.pin.id == *rt_id) {
                    diagnostics.push(failure(format!(
                        "the selected operation requires the `{rt_id}` runtime on PATH"
                    )));
                }
            }
        }
        diagnostics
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
        let diagnostics = self.preflight(project, compilation, output);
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
        let mut prepared = Prepared::new(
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
        prepared.request.toolchains = self.tools.iter().map(|t| t.pin.clone()).collect();
        let reserved = if output.purpose == Purpose::Inspect {
            Vec::new()
        } else {
            reserved_outputs(&prepared, project)
        };
        let environment = tools::settable();
        let policy = Policy {
            toolchains: &prepared.request.toolchains,
            environment: &environment,
            reserved_paths: &reserved,
            limits: Limits::default(),
            authorize_step: &tools::authorize,
            authorize_launch: &tools::authorize_launch,
        };
        component::cancel_on_signals();
        let generation = if timing {
            match flick_backend::generate_with_timings(
                &*self.backend,
                &prepared.request,
                &policy,
                |id| prepared.bytes.get(id).cloned(),
                true,
            ) {
                Ok((generated, stages)) => {
                    attributed = attributed.saturating_add(record_stage_timings(&stages));
                    Ok(generated)
                }
                Err(err) => Err(err),
            }
        } else {
            flick_backend::generate(
                &*self.backend,
                &prepared.request,
                &policy,
                |id| prepared.bytes.get(id).cloned(),
                true,
            )
        };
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
        emission.diagnostics.splice(0..0, prepared.diagnostics);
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
        runtimes::runtime(&self.backend, &self.root, options).map_err(failure)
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

    pub(super) fn cache_identity(&self, options: &[OptionValue]) -> String {
        let runtimes = match runtimes::runtime(&self.backend, &self.root, options) {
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
            "{:?} {:?} {:?}",
            self.pin,
            runtimes,
            self.tools.iter().map(|t| &t.pin).collect::<Vec<_>>()
        )
    }

    pub(super) fn accepts_cached(&self, files: &[Artifact]) -> bool {
        let all = [OptionValue {
            key: "all-runtimes".into(),
            value: "true".into(),
        }];
        let Ok(installed) = runtimes::runtime(&self.backend, &self.root, &all) else {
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
