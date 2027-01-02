//! `flick agent context`: finds the project as `flick check` does, analyses
//! it as the language server does and asks the shared context query.

use std::path::{Path, PathBuf};

use flick_core::diagnostics::{Code, Diagnostic, Severity, codes};
use flick_core::ide::Ide;
use flick_core::ide::context::{ContextOptions, Graph, Miss, ModuleContext};
use flick_core::implicit_packages::is_implicit_package;
use flick_core::project::{self, Analysis, ModuleCache, Project};
use flick_core::source::SourceMap;

use crate::args::{ContextArguments, GlobalArguments};
use crate::sources::{self, FsHost};

use super::envelope::Outcome;
use super::{Answer, Failure};

pub fn context(
    options: &ContextArguments,
    global: &GlobalArguments,
) -> Result<Answer<ModuleContext>, Failure> {
    let host = FsHost::new();
    let mut sources = SourceMap::default();
    let file =
        is_file(&options.target).then(|| project::normalize(&host.cwd.join(&options.target)));
    if let Some(file) = &file
        && !file.is_file()
    {
        let message = format!("no file `{}`", options.target);
        return Err(missing(codes::P001, message));
    }
    let project = match find_project(&host, &mut sources, file.as_deref(), global) {
        Ok(project) => project,
        Err(diagnostic) => return Err(Failure::new(sources, vec![diagnostic])),
    };
    let analysis = analyze(&host, &mut sources, project.as_ref(), file.as_deref());
    let ide = Ide {
        analysis: &analysis,
        sources: &sources,
    };
    let found = match &file {
        Some(file) => (analysis.modules.iter())
            .find(|m| m.path == *file && !m.inline)
            .ok_or(Miss::Unknown(Vec::new())),
        None => ide.project_module(&options.target),
    };
    let module = found.map_err(|miss| {
        let package = (project.as_ref())
            .and_then(|p| p.config.package.as_ref())
            .map(|p| p.name.as_str());
        match package.filter(|name| is_implicit_package(name)) {
            // its modules are the compiler's own, which no analysis lists
            Some(name) => {
                let message = format!(
                    "`{name}` is built into the compiler: its modules have no context of their own"
                );
                missing(codes::P018, message)
            }
            None => missed("module of the project", &options.target, miss),
        }
    })?;
    let graph = Graph::of(&ide);
    let symbol = options.symbol.as_deref();
    let asked = ContextOptions {
        symbol,
        depth: options.depth.unwrap_or(usize::from(symbol.is_some())),
        limit: options.limit,
    };
    let context = (ide.context(&graph, module, asked)).map_err(|miss| {
        missed(
            "declaration of the module",
            symbol.unwrap_or_default(),
            miss,
        )
    })?;
    let (outcome, diagnostics) = if context.partial {
        let errors = ide.errors_behind(&graph, module);
        (Outcome::Partial, errors.into_iter().cloned().collect())
    } else {
        (Outcome::Success, Vec::new())
    };
    Ok(Answer {
        outcome,
        payload: context,
        sources,
        diagnostics,
    })
}

/// Whether `target` is a path rather than a module name.
fn is_file(target: &str) -> bool {
    Path::new(target).extension().is_some_and(|e| e == "fl")
}

/// The project of `--project` or the working directory, else the one `file`
/// is in; none for a file on its own.
fn find_project(
    host: &FsHost,
    sources: &mut SourceMap,
    file: Option<&Path>,
    global: &GlobalArguments,
) -> Result<Option<Project>, Diagnostic> {
    let explicit = global.project.as_deref().map(Path::new);
    let found = project::discover(host, sources, &host.cwd, explicit)?;
    match (found, file.and_then(Path::parent)) {
        (None, Some(dir)) => project::discover(host, sources, dir, None),
        (None, None) => {
            let message = format!(
                "no `{}` in the working directory or any parent",
                project::CONFIG_FILE
            );
            Err(project::no_project(message))
        }
        (found, _) => Ok(found),
    }
}

/// Every module of `project` and `file`, so that errors anywhere in what the
/// answer stands on are known.
fn analyze(
    host: &FsHost,
    sources: &mut SourceMap,
    project: Option<&Project>,
    file: Option<&Path>,
) -> Analysis {
    let mut files = Vec::new();
    if let Some(project) = project {
        let skip = host.skip_dirs(Some(project));
        for root in [project.source_root(), project.test_root()] {
            if root.is_dir() {
                sources::source_files_skipping(&root.to_string_lossy(), &skip, &mut files);
            }
        }
    }
    let mut roots: Vec<PathBuf> = (files.into_iter())
        .map(|f| project::normalize(&host.cwd.join(f)))
        .chain(file.map(Path::to_path_buf))
        .collect();
    roots.sort();
    roots.dedup();
    let mut cache = ModuleCache::default();
    project::analyze_with(host, sources, project, &roots, &mut cache)
}

pub(crate) fn missing(code: Code, message: String) -> Failure {
    Failure {
        outcome: Outcome::Missing,
        ..Failure::new(
            SourceMap::default(),
            vec![Diagnostic::new(code, Severity::Error, message)],
        )
    }
}

pub(crate) fn missed(what: &str, name: &str, miss: Miss) -> Failure {
    let listed = |names: &[String]| {
        let names: Vec<_> = names.iter().map(|n| format!("`{n}`")).collect();
        names.join(", ")
    };
    let (outcome, message, candidates) = match miss {
        Miss::Unknown(near) if near.is_empty() => {
            (Outcome::Missing, format!("`{name}` is no {what}"), near)
        }
        Miss::Unknown(near) => {
            let message = format!("`{name}` is no {what}; did you mean {}?", listed(&near));
            (Outcome::Missing, message, near)
        }
        Miss::Ambiguous(candidates) => {
            let message = format!(
                "`{name}` names more than one {what}; ask for one of {}",
                listed(&candidates)
            );
            (Outcome::Ambiguous, message, candidates)
        }
    };
    Failure {
        outcome,
        candidates,
        ..missing(codes::P018, message)
    }
}
