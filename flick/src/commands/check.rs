use std::cell::RefCell;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::rc::Rc;

use flick_core::diagnostics::{Code, Diagnostic, Edit, Severity, apply_fixes, codes};
use flick_core::implicit_packages::STD;
use flick_core::project::config::BackendEnvironment;
use flick_core::project::{self, ModuleCache, Project, TargetOverride};
use flick_core::source::{FileId, SourceMap};
use flick_core::types;

use crate::args::CheckArguments;
#[cfg(feature = "wasm-backends")]
use crate::backends::options as backend_options;
use crate::command::{Command, Outcome};
use crate::fln_files;
use crate::sources::{self, FsHost};
use crate::{builtins, package_cache, timings};

mod pages;

pub struct CheckCommand {
    options: CheckArguments,
    project: Option<String>,
    /// When `true`, invokes `project::prove_with` to verify proofs and
    /// function contracts (`flick prove`).
    prove: bool,
    /// What the checks before this one checked, for a command that checks
    /// again: the passes of `--fix` and the runs of `--watch`.
    modules: RefCell<ModuleCache>,
}

impl CheckCommand {
    pub fn new(options: CheckArguments, project: Option<String>) -> Self {
        Self {
            options,
            project,
            prove: false,
            modules: RefCell::default(),
        }
    }

    pub fn prove(options: CheckArguments, project: Option<String>) -> Self {
        Self {
            options,
            project,
            prove: true,
            modules: RefCell::default(),
        }
    }
}

impl Command for CheckCommand {
    fn run(&self) -> Outcome {
        let (pages, rest): (Vec<String>, Vec<String>) =
            (self.options.paths.iter().cloned()).partition(|p| pages::is_page(p));
        let (fln_paths, paths): (Vec<String>, Vec<String>) =
            rest.into_iter().partition(|p| fln_files::is_fln_str(p));
        // Markdown pages and `.fln` files alone check no Flick sources, not the whole project
        let mut outcome = if paths.is_empty() && (!pages.is_empty() || !fln_paths.is_empty()) {
            Outcome::default()
        } else {
            self.check_files(&paths)
        };
        for fln_path in &fln_paths {
            match sources::load(&mut outcome.sources, fln_path) {
                Ok(file) => {
                    let text = &outcome.sources.get(file).text;
                    outcome
                        .diagnostics
                        .extend(fln_files::parse_diagnostics(file, fln_path, text));
                }
                Err(error) => outcome.diagnostics.push(error),
            }
        }
        if !pages.is_empty() {
            if let Err(diagnostic) = builtins::prepare() {
                outcome.diagnostics.push(diagnostic);
                return outcome;
            }
            let host = FsHost::new();
            let mut project_sources = SourceMap::default();
            let selected_packages: Vec<&'static str> = match project::discover(
                &host,
                &mut project_sources,
                &host.cwd,
                self.project.as_deref().map(Path::new),
            ) {
                Ok(Some(project)) => {
                    let own = project.config.package.as_ref().map(|p| p.name.as_str());
                    let declared = project.config.dependencies.iter().map(|d| d.name.as_str());
                    types::with_uses(own.into_iter().chain(declared))
                }
                Ok(None) => types::with_uses([STD]),
                Err(diagnostic) => {
                    outcome.sources = project_sources;
                    outcome.diagnostics.push(diagnostic);
                    return outcome;
                }
            };
            for page in &pages {
                let fix = self.options.fix.then_some(self.options.only.as_slice());
                let diagnostics = pages::check(&mut outcome.sources, page, fix, &selected_packages);
                outcome.diagnostics.extend(diagnostics);
            }
        }
        outcome
    }
}

/// How many times `--fix` checks and fixes again at most.
const FIX_PASSES: usize = 10;

impl CheckCommand {
    /// The diagnostics of the Flick files of `paths`, fixed first with `--fix`.
    fn check_files(&self, paths: &[String]) -> Outcome {
        let host = FsHost::new();
        let (mut outcome, mut roots) = self.check(&host, paths);
        if !self.options.fix {
            return outcome;
        }
        // a fix left out for an overlap, or one a fix uncovers, waits for the next pass
        let mut errors = Vec::new();
        for _ in 0..FIX_PASSES {
            let (changed, failed) = write_fixes(&outcome, &roots, &host.cwd, &self.options.only);
            errors.extend(failed);
            if !changed {
                break;
            }
            (outcome, roots) = self.check(&host, paths);
        }
        outcome.diagnostics.extend(errors);
        outcome
    }

    /// Runs this check against an explicit [`FsHost`] and optional session-owned
    /// disk [`ModuleCache`]. Unsaved overlay hosts (`host.has_edits()`) always
    /// bypass the shared disk cache so editor buffers never contaminate disk builds.
    pub(crate) fn run_in(
        &self,
        host: &FsHost,
        shared: Option<&Rc<RefCell<ModuleCache>>>,
    ) -> Outcome {
        let (_, rest): (Vec<String>, Vec<String>) =
            (self.options.paths.iter().cloned()).partition(|p| pages::is_page(p));
        let (_, paths): (Vec<String>, Vec<String>) =
            rest.into_iter().partition(|p| fln_files::is_fln_str(p));
        if let Some(cache) = shared
            && !host.has_edits()
        {
            let prev = self.modules.replace(cache.take());
            let (outcome, _) = self.check_with_cache(host, &paths, true);
            cache.replace(self.modules.replace(prev));
            return outcome;
        }
        let (outcome, _) = self.check_with_cache(host, &paths, false);
        outcome
    }

    /// The diagnostics of the files selected by `paths`, and those files.
    pub(super) fn check(&self, host: &FsHost, paths: &[String]) -> (Outcome, Vec<PathBuf>) {
        self.check_with_cache(host, paths, self.options.watch || self.options.fix)
    }

    fn check_with_cache(
        &self,
        host: &FsHost,
        paths: &[String],
        reuse_modules: bool,
    ) -> (Outcome, Vec<PathBuf>) {
        let mut sources = SourceMap::default();
        timings::stage("Resolving project");
        let (project, roots) = match select(host, &mut sources, self.project.as_deref(), paths) {
            Ok(selected) => selected,
            Err(diagnostic) => {
                let diagnostics = vec![diagnostic];
                return (
                    Outcome {
                        sources,
                        diagnostics,
                    },
                    Vec::new(),
                );
            }
        };
        let (target_override, rt) = match resolve_check_target(
            host,
            project.as_ref(),
            self.options.target.as_deref(),
            self.options.environment.as_deref(),
        ) {
            Ok(resolved) => resolved,
            Err(diagnostic) => {
                return (
                    Outcome {
                        sources,
                        diagnostics: vec![diagnostic],
                    },
                    roots,
                );
            }
        };
        timings::stage("Preparing compiler");
        if let Err(diagnostic) = builtins::prepare_in(rt) {
            return (
                Outcome {
                    sources,
                    diagnostics: vec![diagnostic],
                },
                roots,
            );
        }
        timings::stage("Checking Flick modules");
        // one check keeps nothing in memory, which no later check reads; it
        // saves its modules for the next process instead
        let mut modules = self.modules.borrow_mut();
        let kept = reuse_modules.then_some(&mut *modules);
        let diagnostics = package_cache::with_modules(kept, |kept| {
            package_cache::with_saved(|saved| {
                if self.prove {
                    project::prove_for(
                        host,
                        &mut sources,
                        project.as_ref(),
                        &roots,
                        saved,
                        target_override.as_ref(),
                        kept,
                    )
                } else {
                    let check = if self.options.fix && chosen(codes::T149, &self.options.only) {
                        project::check_for_fixes
                    } else {
                        project::check_for
                    };
                    check(
                        host,
                        &mut sources,
                        project.as_ref(),
                        &roots,
                        saved,
                        target_override.as_ref(),
                        kept,
                    )
                }
            })
        });
        (
            Outcome {
                sources,
                diagnostics,
            },
            roots,
        )
    }
}

/// Parses `<backend>/<platform>` from `--environment`.
fn parse_environment_flag(raw: &str) -> Result<BackendEnvironment, Diagnostic> {
    let trimmed = raw.trim();
    let Some((backend, platform)) = trimmed.split_once('/') else {
        return Err(Diagnostic::new(
            codes::P065,
            Severity::Error,
            format!(
                "invalid `--environment` value `{raw}`: expected `<backend>/<platform>` (for example `js/browser`, `js/node`, `go/native`, or `vm/native`)"
            ),
        ));
    };
    if backend.is_empty() || platform.is_empty() || platform.contains('/') {
        return Err(Diagnostic::new(
            codes::P065,
            Severity::Error,
            format!(
                "invalid `--environment` value `{raw}`: expected `<backend>/<platform>` (for example `js/browser`, `js/node`, `go/native`, or `vm/native`)"
            ),
        ));
    }
    Ok(BackendEnvironment {
        backend: backend.to_owned(),
        platform: platform.to_owned(),
    })
}

/// Resolves `--target` / `--environment` overrides and whether the selected
/// target uses class-derived built-in stages.
fn resolve_check_target(
    host: &FsHost,
    project: Option<&Project>,
    target_flag: Option<&str>,
    environment_flag: Option<&str>,
) -> Result<(Option<TargetOverride>, bool), Diagnostic> {
    let parsed_env = environment_flag.map(parse_environment_flag).transpose()?;
    if target_flag.is_none() && parsed_env.is_none() {
        let rt = project::stages_by_class(host, project, None);
        return Ok((None, rt));
    }
    let effective_target = target_flag.or_else(|| parsed_env.as_ref().map(|e| e.backend.as_str()));
    #[cfg(feature = "wasm-backends")]
    let (rt, backend) = {
        let descriptor =
            project.and_then(|p| backend_options::descriptor_for_target(p, effective_target));
        let rt = match (&descriptor, project) {
            (Some(desc), Some(proj)) => backend_options::project_stages_by_class(desc, proj),
            (Some(desc), None) => desc.stages_by_class_option.is_some(),
            (None, _) => match effective_target {
                Some("js" | "flick/js") | None => project::stages_by_class(host, project, None),
                Some(_) => false,
            },
        };
        let backend = descriptor.as_ref().map(backend_options::descriptor_tags);
        (rt, backend)
    };
    #[cfg(not(feature = "wasm-backends"))]
    let (rt, backend) = {
        let rt = match effective_target {
            Some("js" | "flick/js") | None => project::stages_by_class(host, project, None),
            Some(_) => false,
        };
        (rt, None)
    };
    let override_val = TargetOverride {
        target: target_flag.map(str::to_owned),
        environment: parsed_env,
        target_overridden: target_flag.is_some(),
        backend,
        ..TargetOverride::default()
    };
    Ok((Some(override_val), rt))
}

/// Writes the safe fixes of `outcome` into those of its files that are
/// `roots` or the manifest of their project, never into a dependency;
/// whether a file changed, and the files that could not be written.
fn write_fixes(
    outcome: &Outcome,
    roots: &[PathBuf],
    cwd: &Path,
    only: &[String],
) -> (bool, Vec<Diagnostic>) {
    let mut by_file: BTreeMap<FileId, Vec<&[Edit]>> = BTreeMap::new();
    let fixes = (outcome.diagnostics.iter())
        .filter(|d| chosen(d.code, only))
        .flat_map(|d| &d.fixes);
    for fix in fixes.filter(|f| f.safe) {
        // a rewrite checked against other text than the file's is stale
        if let Some(first) = fix.edits.first()
            && fix.current(&outcome.sources.get(first.span.file).text)
        {
            by_file.entry(first.span.file).or_default().push(&fix.edits);
        }
    }
    let mut changed = false;
    let mut errors = Vec::new();
    for (file, edits) in by_file {
        let source = outcome.sources.get(file);
        let path = project::normalize(&cwd.join(&source.path));
        // a fix that declares a dependency edits the manifest the roots are under
        let manifest = path.file_name().is_some_and(|n| n == project::CONFIG_FILE)
            && (path.parent()).is_some_and(|dir| roots.iter().any(|r| r.starts_with(dir)));
        if !roots.contains(&path) && !manifest {
            continue;
        }
        if fs::read_to_string(&path).ok().as_deref() != Some(source.text.as_str()) {
            let message = format!(
                "cannot write `{}`: it changed while it was checked",
                source.path
            );
            errors.push(Diagnostic::new(codes::P004, Severity::Error, message));
            continue;
        }
        match fs::write(&path, apply_fixes(&source.text, edits)) {
            Ok(()) => changed = true,
            Err(err) => errors.push(Diagnostic::new(
                codes::P004,
                Severity::Error,
                format!("cannot write `{}`: {err}", source.path),
            )),
        }
    }
    (changed, errors)
}

/// Whether `--only` lets this code through, as `E002` or `FLICK-E002`.
pub(super) fn chosen(code: Code, only: &[String]) -> bool {
    let code = code.to_string();
    only.is_empty() || (only.iter()).any(|c| code == *c || code.strip_prefix("FLICK-") == Some(c))
}

/// The project and the root files a command works on: `paths`, or without
/// them the project's source and test roots.
pub fn select(
    host: &FsHost,
    sources: &mut SourceMap,
    explicit: Option<&str>,
    paths: &[String],
) -> Result<(Option<Project>, Vec<PathBuf>), Diagnostic> {
    let project = project::discover(host, sources, &host.cwd, explicit.map(Path::new))?;
    let mut files = Vec::new();
    let skip = host.skip_dirs(project.as_ref());
    if paths.is_empty() {
        let Some(project) = &project else {
            let message = format!(
                "no `{}` in the working directory or any parent",
                project::CONFIG_FILE
            );
            return Err(project::no_project(message));
        };
        for root in [project.source_root(), project.test_root()] {
            if root.is_dir() {
                sources::source_files_skipping(&root.to_string_lossy(), &skip, &mut files);
            }
        }
    } else {
        for path in paths {
            sources::source_files_skipping(path, &skip, &mut files);
        }
    }
    let roots = files
        .iter()
        .map(|f| project::normalize(&host.cwd.join(f)))
        .collect();
    Ok((project, roots))
}
