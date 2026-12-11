use std::cell::RefCell;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use flick_core::diagnostics::{Diagnostic, Edit, Severity, apply_fixes, codes};
use flick_core::implicit_packages::STD;
use flick_core::project::{self, ModuleCache, Project};
use flick_core::source::{FileId, SourceMap};
use flick_core::types;

use crate::args::CheckArguments;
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

    /// The diagnostics of the files selected by `paths`, and those files.
    pub(super) fn check(&self, host: &FsHost, paths: &[String]) -> (Outcome, Vec<PathBuf>) {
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
        // Projects select class-derived stages on RT. Persist that set of
        // builtin interfaces, rather than checking std anew in every process.
        let rt = project::stages_by_class(host, project.as_ref(), None);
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
        let again = self.options.watch || self.options.fix;
        let mut modules = self.modules.borrow_mut();
        let kept = again.then_some(&mut *modules);
        let diagnostics = package_cache::with_modules(kept, |kept| {
            package_cache::with_saved(|saved| {
                if self.prove {
                    project::prove_with(host, &mut sources, project.as_ref(), &roots, saved, kept)
                } else {
                    project::check_with(host, &mut sources, project.as_ref(), &roots, saved, kept)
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
        .filter(|d| chosen(d, only))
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

/// Whether `--only` lets the fixes of `d` through: `E002` or `FLICK-E002`.
pub(super) fn chosen(d: &Diagnostic, only: &[String]) -> bool {
    let code = d.code.to_string();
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
