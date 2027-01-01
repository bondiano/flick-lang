use std::cell::RefCell;
use std::io;
use std::rc::Rc;
use std::time::Duration;

use flick_backend::Verb;
use flick_core::build::Extras;
use flick_core::codegen::Labels;
use flick_core::diagnostics::Severity;
use flick_core::parallel::drop_apart;
use flick_core::project::config::{Kind, MAIN_ENTRY};
use flick_core::project::{self, Compilation, Compiled, ModuleCache, Project};
use flick_core::source::SourceMap;

use super::check::select;
use super::emit_ir;
use super::out_dir::overlap;
use super::summary::{self, Built};
use crate::args::{BuildArguments, LabelsArgument};
use crate::artifact::resolve_root;
use crate::backends::options::{self, ResolvedOptions, TargetChoice};
use crate::backends::{self, Selected};
use crate::cache;
use crate::command::{Command, Outcome};
use crate::memory_report::Report;
use crate::package_cache;
use crate::progress::{Mode, Progress};
use crate::sources::FsHost;
use crate::timings;
use crate::vm;

mod cached;
pub(crate) mod hooks;
#[cfg(any(test, feature = "native-backends-development"))]
mod js_artifacts;
mod memory;
mod native;
mod plan;
pub use plan::{BuildPlan, Purpose};
mod progress;
mod publication;
pub use publication::write;
pub(super) use publication::{paths as publication_paths, publish_artifacts, write_artifacts};
#[cfg(test)]
mod publication_tests;
mod record;
mod session;
pub(crate) mod settings;
#[cfg(test)]
mod snapshot_tests;
pub(crate) use settings::target_override;
pub use settings::{Emission, release};
use settings::{stale_diagnostic, stale_inputs};
#[cfg(any(
    test,
    feature = "wasm-backends",
    feature = "native-backends-development"
))]
pub(crate) mod shipped;
mod unwritten;

pub struct BuildCommand {
    pub options: BuildArguments,
    pub project: Option<String>,
    pub display: Option<Mode>,
    /// `run --entry`: the module whose `main` the runner of the entry `main`
    /// starts; empty for no runner.
    pub entry: Option<String>,
    /// A build into a run generation, which lives only while it runs: no
    /// manifest entry, and a cache key without its number.
    pub generation: bool,
    /// `flick dev` runs in a generation under `Verb::Dev`.
    pub dev: bool,
    /// What the last run wrote, for its summary.
    pub built: RefCell<Option<Built>>,
    /// Where the last run uses memory, for `--memory-report`.
    pub memory: RefCell<Option<Report>>,
    /// What the builds before this one compiled, for a command that builds
    /// again and again: `--watch` and `dev`. One build keeps nothing.
    pub modules: Option<Rc<RefCell<ModuleCache>>>,
}

impl BuildCommand {
    pub fn new(options: BuildArguments, project: Option<String>, display: Option<Mode>) -> Self {
        Self {
            modules: options.watch.then(Rc::default),
            options,
            project,
            display,
            entry: None,
            generation: false,
            dev: false,
            built: RefCell::default(),
            memory: RefCell::default(),
        }
    }

    fn verb(&self) -> Verb {
        if self.dev {
            Verb::Dev
        } else if self.generation {
            Verb::Run
        } else {
            Verb::Build
        }
    }
}

impl Command for BuildCommand {
    fn summary(&self, outcome: &Outcome, took: Duration, color: bool) -> Option<String> {
        if self.options.inputs {
            return None;
        }
        let built = self.built.borrow();
        Some(summary::text(built.as_ref(), outcome, took, color))
    }

    fn run(&self) -> Outcome {
        // the cache key and the check of a cached build pin the same runtimes
        #[cfg(feature = "wasm-backends")]
        let outcome = backends::packages::remembering_contents(|| self.build());
        #[cfg(not(feature = "wasm-backends"))]
        let outcome = self.build();
        self.print_memory();
        outcome
    }
}

impl BuildCommand {
    fn build(&self) -> Outcome {
        let host = FsHost::snapshot();
        let outcome = self.build_from(&host);
        if !outcome.diagnostics.is_empty() && !host.inputs_current() {
            return self.stale(&stale_inputs());
        }
        outcome
    }

    fn stale(&self, error: &io::Error) -> Outcome {
        self.built.take();
        Outcome {
            sources: SourceMap::default(),
            diagnostics: vec![stale_diagnostic(error)],
        }
    }

    #[allow(clippy::too_many_lines)]
    fn build_from(&self, host: &FsHost) -> Outcome {
        let progress = self.progress();
        let mut sources = SourceMap::default();
        progress.stage("Resolving project");
        let selected = timings::timed("project resolved", || {
            select(
                host,
                &mut sources,
                self.project.as_deref(),
                &self.options.paths,
            )
        });
        let (project, roots) = match selected {
            Ok(selected) => selected,
            Err(diagnostic) => {
                return Outcome {
                    sources,
                    diagnostics: vec![diagnostic],
                };
            }
        };
        if self.options.inputs {
            return super::inputs::describe(
                &FsHost::without_backends(),
                sources,
                project.as_ref(),
                &roots,
                self.options.target.as_deref(),
            );
        }
        let profile = settings::resolve_profile(
            self.options.profile,
            project.as_ref().map(|p| &p.config.build),
        );
        let target_arg = settings::effective_target(self.options.target.as_deref(), profile);
        let (backend, choice, target_overridden) =
            match Selected::load_target(host, project.as_ref(), target_arg) {
                Ok(loaded) => loaded,
                Err(diagnostic) => {
                    return Outcome {
                        sources,
                        diagnostics: vec![diagnostic],
                    };
                }
            };
        #[cfg(not(feature = "vm"))]
        if matches!(backend, Selected::Vm) {
            return Outcome {
                sources,
                diagnostics: vec![vm::disabled_diagnostic()],
            };
        }
        let descriptor = backend.descriptor();
        let resolved = match settings::resolve_options(
            self,
            host,
            &mut sources,
            project.as_ref(),
            &backend,
            descriptor.as_ref(),
            choice.short(),
        ) {
            Ok(resolved) => resolved,
            Err(diagnostics) => {
                return Outcome {
                    sources,
                    diagnostics,
                };
            }
        };
        let stages_by_class = options::stages_by_class(descriptor.as_ref(), &resolved);
        if let Some(problem) = project
            .as_ref()
            .and_then(|p| backends::check_runtime(p, &backend, &resolved))
        {
            return Outcome {
                sources,
                diagnostics: vec![problem],
            };
        }
        let plan = self.plan(
            host,
            project.as_ref(),
            Vec::new(),
            &backend,
            &choice,
            target_overridden,
            &resolved,
            stages_by_class,
        );
        *self.built.borrow_mut() = None;
        if let Some(p) = &project
            && let Some(problem) = overlap(p, &plan.out_dir)
        {
            return Outcome {
                sources,
                diagnostics: vec![problem],
            };
        }
        let is_library = resolved.get("kind") == Some("library");
        // Explicit `.fl` roots outside a project's source/test trees borrow
        // that project's dependencies without sharing its `.flick/` build cache
        // or output manifest.
        let standalone_with_project = project.as_ref().is_some_and(|p| {
            !self.options.paths.is_empty()
                && !roots.is_empty()
                && roots.iter().all(|r| {
                    !r.starts_with(p.source_root())
                        && !r.starts_with(p.test_root())
                        && !r.starts_with(p.proof_root())
                })
        });
        // A file import (e.g. Vite loading a browser entry) compiles only
        // those roots and their imports. Do not send unrelated runners to
        // the backend, or use a different entry set when restoring the cache.
        let configured = match &project {
            _ if is_library => Vec::new(),
            None => self.entries_given(),
            Some(p) => {
                let mut entries = self.entries(p);
                if self.entry.is_none() && !self.options.paths.is_empty() {
                    let source = p.source_root();
                    entries.retain(|(_, module)| {
                        roots.contains(&source.join(project::module_path(module)))
                    });
                }
                entries
            }
        };
        let cache_project = project.as_ref().filter(|_| !standalone_with_project);
        let cached_plan = cache_project.map(|p| {
            self.plan(
                host,
                Some(p),
                configured.clone(),
                &backend,
                &choice,
                target_overridden,
                &resolved,
                stages_by_class,
            )
        });
        let initial_key = cache_project.zip(cached_plan.as_ref()).map(|(p, output)| {
            timings::timed("build cache key", || self.key(host, p, &roots, output))
        });
        let current = || {
            // Rescan membership and settings against this build's pinned files,
            // then compare every observed path (including absences) with disk.
            if let Some(((project, plan), initial)) = cache_project
                .zip(cached_plan.as_ref())
                .zip(initial_key.as_ref())
                && self.key(host, project, &roots, plan) != *initial
            {
                return Err(stale_inputs());
            }
            host.inputs_current().then_some(()).ok_or_else(stale_inputs)
        };
        // a cached build has no IR to write and pins no program
        let cached = cache_project
            .zip(cached_plan.as_ref())
            .zip(initial_key.as_ref())
            .filter(|_| self.options.emit_ir.is_none() && resolved.get("store").is_none())
            .and_then(|((p, output), key)| {
                self.cached(
                    host,
                    &mut sources,
                    p,
                    &roots,
                    output,
                    &progress,
                    key,
                    &current,
                )
            });
        if let Some(diagnostics) = cached {
            if !diagnostics.is_empty()
                && let Err(error) = current()
            {
                return self.stale(&error);
            }
            return Outcome {
                sources,
                diagnostics,
            };
        }
        // load the component and IR index while built-in interfaces
        // prepare and modules compile
        #[cfg(feature = "wasm-backends")]
        if let Selected::Component(package) = &backend {
            package.prefetch(plan.stages_by_class);
        }
        if let Err(outcome) = self.prepare(&progress, plan.stages_by_class) {
            return outcome;
        }
        #[cfg(feature = "vm")]
        vm::prefetch(&backend);
        progress.stage("Compiling Flick modules");
        let mut kept = self.modules.as_ref().map(|modules| modules.borrow_mut());
        let mut target_override = target_override(
            &backend,
            &choice,
            target_overridden,
            &resolved,
            plan.stages_by_class,
            false,
            Vec::new(),
        );
        target_override.skip_backend_check_target = true;
        target_override.disable_native_overrides = self.options.no_native_overrides;
        let standalone_no_js_manifest = standalone_with_project
            && !project
                .as_ref()
                .is_some_and(|p| p.root.join("package.json").is_file());
        if standalone_no_js_manifest {
            target_override.effect_adapter = Some(true);
        }
        let (mut diagnostics, mut compilation) = package_cache::compile_at(
            host,
            &mut sources,
            project.as_ref(),
            &roots,
            Some(&target_override),
            kept.as_deref_mut(),
            Some(&|| current().is_ok()),
        );
        if diagnostics.iter().any(|d| d.severity == Severity::Error) {
            if let Err(error) = current() {
                return self.stale(&error);
            }
            return Outcome {
                sources,
                diagnostics,
            };
        }
        let tested: Vec<_> = compilation.modules.extract_if(.., |c| c.test).collect();
        drop_apart(tested);
        hooks::ir(project.as_ref(), &mut compilation, &mut diagnostics);
        if diagnostics.iter().any(|d| d.severity == Severity::Error) {
            if let Err(error) = current() {
                return self.stale(&error);
            }
            return Outcome {
                sources,
                diagnostics,
            };
        }
        let modules = &compilation.modules;
        let entries = if is_library
            || !configured.is_empty()
            || (project.is_some() && !standalone_with_project)
            || self.entry.is_some()
        {
            configured
        } else {
            // Files built alone (or with an external dependency manifest): the one that exports `main`.
            let mains: Vec<&Compiled> = modules
                .iter()
                .filter(|m| roots.contains(&m.path) && m.interface.outline().exports_value("main"))
                .collect();
            match mains[..] {
                [only] => vec![(MAIN_ENTRY.to_owned(), only.name.clone())],
                _ => Vec::new(),
            }
        };
        let output = self.plan(
            host,
            project.as_ref(),
            entries,
            &backend,
            &choice,
            target_overridden,
            &resolved,
            stages_by_class,
        );
        progress.stage("Emitting backend output");
        let emit_project = if standalone_no_js_manifest && output.target == "js" {
            None
        } else {
            project.as_ref()
        };
        let mut emitted = artifacts(host, &mut sources, emit_project, &compilation, &output);
        self.record(
            &output,
            Some(modules.len()),
            &output.entries,
            &emitted.artifacts,
        );
        let extra = self.options.emit_ir.map(|format| {
            emit_ir::artifact(emit_project, &compilation, &mut sources, &output, format)
        });
        self.publish(
            cache_project,
            &output,
            &mut emitted,
            extra,
            &progress,
            &current,
        );
        drop_apart(compilation);
        diagnostics.extend(emitted.diagnostics);
        if !diagnostics.is_empty()
            && let Err(error) = current()
        {
            return self.stale(&error);
        }
        if let Some((p, key)) = cache_project.zip(initial_key.as_ref())
            && self.options.emit_ir.is_none()
            && let Some(said) = cache::Said::new(&sources, &diagnostics)
        {
            progress.stage("Saving build cache");
            self.store_cache(host, p, &roots, &output, key, (&emitted.artifacts, &said));
        }
        Outcome {
            sources,
            diagnostics,
        }
    }
}

impl BuildCommand {
    /// The entries of the project's build, by name and module: `--entry`,
    /// else those of an app; a library has none.
    pub fn entries(&self, project: &Project) -> Vec<(String, String)> {
        if self.entry.is_some() {
            return self.entries_given();
        }
        match project.config.kind {
            Kind::App => project
                .config
                .entries
                .iter()
                .map(|e| (e.name.clone(), e.module.clone()))
                .collect(),
            Kind::Lib => Vec::new(),
        }
    }

    /// `--entry M` as the entry `main`; an empty one builds no runner.
    fn entries_given(&self) -> Vec<(String, String)> {
        self.entry
            .iter()
            .filter(|e| !e.is_empty())
            .map(|e| (MAIN_ENTRY.to_owned(), e.clone()))
            .collect()
    }

    /// What the build writes where.
    #[allow(clippy::too_many_arguments)]
    fn plan(
        &self,
        host: &FsHost,
        project: Option<&Project>,
        entries: Vec<(String, String)>,
        backend: &Selected,
        choice: &TargetChoice,
        target_overridden: bool,
        resolved: &ResolvedOptions,
        stages_by_class: bool,
    ) -> BuildPlan {
        let out_dir = match (&self.options.out_dir, project) {
            (Some(dir), _) => host.cwd.join(dir),
            (None, Some(p)) => p.root.join(&p.config.build.out_dir),
            (None, None) => host.cwd.join("dist"),
        };
        let config = project.map(|p| &p.config.build);
        BuildPlan {
            purpose: if self.dev {
                Purpose::Dev
            } else if self.generation {
                Purpose::Run
            } else {
                Purpose::Build
            },
            backend: backend.clone(),
            target: choice.short().to_owned(),
            target_overridden,
            options: resolved.clone(),
            inspect_module: None,
            out_dir: resolve_root(
                project.map_or(host.cwd.as_path(), |project| project.root.as_path()),
                &project::normalize(&out_dir),
            ),
            entries,
            typescript: resolved.flag("typescript"),
            stages_by_class,
            suites: Vec::new(),
            extras: Extras {
                dts: resolved.flag("declarations"),
                promise_facade: resolved.flag("promise-facade"),
                rt: stages_by_class,
                schema_aot: resolved.flag("schema-aot"),
                labels: match self.options.labels {
                    Some(LabelsArgument::All) => Labels::All,
                    Some(LabelsArgument::Components) => Labels::Components,
                    Some(LabelsArgument::None) => Labels::None,
                    None => config.map_or_else(Labels::default, |b| b.labels),
                },
            },
            release: release(self.options.profile, config),
            // a cached build has no IR to write
            cacheable: project.is_some() && self.options.emit_ir.is_none(),
        }
    }
}

/// Writes the build of `compilation`; what could not be written or has no
/// TypeScript form is reported.
pub fn emit(
    host: &FsHost,
    sources: &mut SourceMap,
    project: Option<&Project>,
    compilation: &Compilation,
    output: &BuildPlan,
) -> Emission {
    let mut emitted = artifacts(host, sources, project, compilation, output);
    write_artifacts(output, &mut emitted, &Progress::new(Mode::Hidden));
    emitted
}

/// Dispatch through the selected package. A selected component cannot fall
/// through to the temporary native baseline.
pub fn artifacts(
    host: &FsHost,
    sources: &mut SourceMap,
    project: Option<&Project>,
    compilation: &Compilation,
    output: &BuildPlan,
) -> Emission {
    match &output.backend {
        Selected::Native => native::artifacts(host, sources, project, compilation, output),
        Selected::Vm => vm::build_artifacts(host, sources, project, compilation, output),
        #[cfg(feature = "wasm-backends")]
        Selected::Component(package) => {
            package.artifacts(host, sources, project, compilation, output)
        }
    }
}
