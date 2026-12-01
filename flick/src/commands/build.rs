use std::cell::RefCell;
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::rc::Rc;
use std::time::Duration;

use flick_backend::Verb;
use flick_core::build::Extras;
use flick_core::codegen::Labels;
use flick_core::diagnostics::{Diagnostic, Severity};
use flick_core::project::config::{Build, Kind, MAIN_ENTRY, Profile};
use flick_core::project::{self, Compilation, Compiled, ModuleCache, Project, TargetOverride};
use flick_core::source::SourceMap;

use super::check::select;
use super::emit_ir;
use super::out_dir::overlap;
use super::summary::{self, Built};
use crate::args::{BuildArguments, LabelsArgument, ProfileArgument};
use crate::artifact::{Artifact, resolve_root};
use crate::backends::options::{self, ResolvedOptions, TargetChoice};
use crate::backends::{self, Selected};
use crate::cache;
use crate::command::{Command, Outcome};
use crate::package_cache;
use crate::progress::{Mode, Progress};
use crate::sources::FsHost;
use crate::vm;

mod cached;
pub(crate) mod hooks;
#[cfg(any(test, feature = "native-backends-development"))]
mod js_artifacts;
mod native;
mod progress;
mod publication;
pub use publication::write;
pub(super) use publication::{paths as publication_paths, publish_artifacts, write_artifacts};
#[cfg(test)]
mod publication_tests;
pub(crate) mod settings;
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

    fn record(
        &self,
        output: &BuildPlan,
        modules: Option<usize>,
        modules_of: &[(String, String)],
        artifacts: &[Artifact],
    ) {
        let paths = output.backend.run_paths(artifacts);
        let runners = modules_of
            .iter()
            .filter_map(|(name, module)| {
                paths
                    .iter()
                    .find(|(n, _)| n == name)
                    .map(|(_, path)| (module.clone(), output.out_dir.join(path)))
            })
            .collect();
        let options = output
            .options
            .values
            .iter()
            .flat_map(|(key, values)| values.iter().map(move |value| (key.clone(), value.clone())))
            .collect();
        *self.built.borrow_mut() = Some(Built {
            #[cfg(feature = "wasm-backends")]
            backend: output.backend.pin(),
            modules,
            out_dir: output.out_dir.clone(),
            runners,
            launches: paths,
            options,
        });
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

    #[allow(clippy::too_many_lines)]
    fn run(&self) -> Outcome {
        let progress = self.progress();
        let mut sources = SourceMap::default();
        let host = FsHost::new();
        progress.stage("Resolving project");
        let selected = select(
            &host,
            &mut sources,
            self.project.as_deref(),
            &self.options.paths,
        );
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
        let (backend, choice, target_overridden) =
            match Selected::load_target(&host, project.as_ref(), self.options.target.as_deref()) {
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
        let resolved = match &descriptor {
            Some(descriptor) => match options::resolve(
                descriptor,
                self.verb(),
                project.as_ref(),
                &self.options.backend_options,
            ) {
                Ok(resolved) => resolved,
                Err(diagnostics) => {
                    return Outcome {
                        sources,
                        diagnostics,
                    };
                }
            },
            None => ResolvedOptions::default(),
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
            &host,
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
        let cached_plan = project.as_ref().map(|p| {
            self.plan(
                &host,
                Some(p),
                if is_library {
                    Vec::new()
                } else {
                    self.entries(p)
                },
                &backend,
                &choice,
                target_overridden,
                &resolved,
                stages_by_class,
            )
        });
        let initial_key = project
            .as_ref()
            .zip(cached_plan.as_ref())
            .map(|(p, output)| self.key(p, &roots, output));
        // a cached build has no IR to write
        let cached = project
            .as_ref()
            .zip(cached_plan.as_ref())
            .zip(initial_key.as_ref())
            .filter(|_| self.options.emit_ir.is_none())
            .and_then(|((p, output), key)| self.cached(p, output, &progress, key));
        if let Some(diagnostics) = cached {
            return Outcome {
                sources,
                diagnostics,
            };
        }
        // only a build that compiles reads the built-in modules: a cache hit
        // restored its artifacts above
        if let Err(outcome) = self.prepare(&progress, plan.stages_by_class) {
            return outcome;
        }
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
        let (mut diagnostics, mut compilation) = package_cache::compile_for(
            &host,
            &mut sources,
            project.as_ref(),
            &roots,
            Some(&target_override),
            kept.as_deref_mut(),
        );
        if diagnostics.iter().any(|d| d.severity == Severity::Error) {
            return Outcome {
                sources,
                diagnostics,
            };
        }
        compilation.modules.retain(|c| !c.test);
        hooks::ir(project.as_ref(), &mut compilation, &mut diagnostics);
        if diagnostics.iter().any(|d| d.severity == Severity::Error) {
            return Outcome {
                sources,
                diagnostics,
            };
        }
        let modules = &compilation.modules;
        let entries = if is_library {
            Vec::new()
        } else {
            match &project {
                Some(p) => self.entries(p),
                None if self.entry.is_some() => self.entries_given(),
                // files built alone: the one of them that exports `main`
                None => {
                    let mains: Vec<&Compiled> = modules
                        .iter()
                        .filter(|m| roots.contains(&m.path) && m.interface.exports_value("main"))
                        .collect();
                    match mains[..] {
                        [only] => vec![(MAIN_ENTRY.to_owned(), only.name.clone())],
                        _ => Vec::new(),
                    }
                }
            }
        };
        let output = self.plan(
            &host,
            project.as_ref(),
            entries,
            &backend,
            &choice,
            target_overridden,
            &resolved,
            stages_by_class,
        );
        progress.stage("Emitting backend output");
        let mut emitted = artifacts(&host, &mut sources, project.as_ref(), &compilation, &output);
        self.record(
            &output,
            Some(modules.len()),
            &output.entries,
            &emitted.artifacts,
        );
        let extra = self
            .options
            .emit_ir
            .map(|format| emit_ir::artifact(&compilation, &mut sources, &output, format));
        self.publish(project.as_ref(), &output, &mut emitted, extra, &progress);
        let clean = diagnostics.is_empty() && emitted.diagnostics.is_empty();
        diagnostics.extend(emitted.diagnostics);
        if let Some(p) = &project
            && clean
            && self.options.emit_ir.is_none()
        {
            progress.stage("Saving build cache");
            let key = self.key(p, &roots, &output);
            let read = (&roots[..], &*host.cwd, &sources);
            if let Some(before) = &initial_key {
                cache::store_built(
                    p,
                    read,
                    self.options.target.as_deref(),
                    before,
                    &key,
                    &emitted.artifacts,
                );
            }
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
        }
    }

    fn key(&self, project: &Project, roots: &[PathBuf], output: &BuildPlan) -> cache::Signed {
        // generations sit at one depth, so their artifacts are the same
        let out_dir = if self.generation {
            project.root.join(".flick/run/*")
        } else {
            output.out_dir.clone()
        };
        let package = project::project_name(&FsHost::new(), project).unwrap_or_default();
        let backend = format!(
            "{} {:?} {} {}",
            output.backend.cache_identity(&output.options),
            output.purpose,
            output.target,
            output.options.cache_key(),
        );
        let settings = format!(
            "{} {:?} {} {} {:?} {} {} {package} {backend}",
            out_dir.display(),
            output.entries,
            output.typescript,
            output.stages_by_class,
            output.extras,
            output.release,
            self.options.no_native_overrides
        );
        cache::key(
            project,
            roots,
            &settings,
            self.options.target.as_deref(),
            &output.options,
        )
    }
}

/// Whether the build optimizes: `--profile`, else `build.profile`.
pub fn release(profile: Option<ProfileArgument>, config: Option<&Build>) -> bool {
    match profile {
        Some(p) => p == ProfileArgument::Release,
        None => config.is_some_and(|b| b.profile == Profile::Release),
    }
}

/// Builds a core `TargetOverride` from the selected backend and resolved options.
pub(crate) fn target_override(
    backend: &Selected,
    choice: &TargetChoice,
    target_overridden: bool,
    resolved: &ResolvedOptions,
    rt: bool,
    for_tests: bool,
    test_paths: Vec<PathBuf>,
) -> TargetOverride {
    TargetOverride {
        target: Some(choice.short().to_owned()),
        target_overridden,
        backend: if matches!(backend, Selected::Vm) {
            None
        } else {
            backend.descriptor().map(|d| options::descriptor_tags(&d))
        },
        options: resolved.values.clone(),
        rt: Some(rt),
        ui: resolved.get("ui").map(str::to_owned),
        effect_adapter: None,
        for_tests,
        test_paths,
        skip_backend_check_target: false,
        disable_native_overrides: false,
        repl_private_access: BTreeMap::new(),
        external_interfaces: BTreeMap::new(),
        external_privates: BTreeMap::new(),
    }
}

/// Where and what a build writes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Purpose {
    Build,
    Run,
    Dev,
    Test,
    Inspect,
}

#[allow(
    clippy::struct_excessive_bools,
    reason = "build plan flags mirror independent build dimensions"
)]
pub struct BuildPlan {
    pub purpose: Purpose,
    pub backend: Selected,
    pub target: String,
    #[cfg_attr(not(feature = "wasm-backends"), allow(dead_code))]
    pub target_overridden: bool,
    pub options: ResolvedOptions,
    #[cfg_attr(not(feature = "wasm-backends"), allow(dead_code))]
    pub inspect_module: Option<String>,
    pub out_dir: PathBuf,
    /// The entries a runner is written for, by name and module.
    pub entries: Vec<(String, String)>,
    pub typescript: bool,
    /// Whether this build uses class-derived built-in stages.
    pub stages_by_class: bool,
    /// Test module names whose `tests` a test runner runs instead of entries.
    #[cfg_attr(not(feature = "wasm-backends"), allow(dead_code))]
    pub suites: Vec<String>,
    pub extras: Extras,
    pub release: bool,
}

/// Native emission keeps diagnostics and artifacts in named fields.
pub struct Emission {
    pub artifacts: Vec<Artifact>,
    pub diagnostics: Vec<Diagnostic>,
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
        Selected::Vm => vm::build_artifacts(project, compilation, output),
        #[cfg(feature = "wasm-backends")]
        Selected::Component(package) => {
            package.artifacts(host, sources, project, compilation, output)
        }
    }
}
