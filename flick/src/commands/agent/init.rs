//! `flick agent init`: keeps one Flick section in the `AGENTS.md` of a
//! project or of its workspace, and changes nothing else in it.

use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::project::{self, CONFIG_FILE, Host, config, workspace};
use flick_core::source::{FileId, SourceMap};
use serde::Serialize;

use crate::args::{AgentInitArguments, GlobalArguments};
use crate::saved;
use crate::sources::{self, FsHost};

use super::envelope::Outcome;
use super::{Answer, Failure, section};

const FILE: &str = "AGENTS.md";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum Action {
    Created,
    Appended,
    Updated,
    Unchanged,
}

/// What a run did, or with `--dry-run` would do.
#[derive(Serialize)]
#[serde(rename_all = "kebab-case")]
pub struct Initialized {
    pub path: String,
    pub action: Action,
    pub written: bool,
    /// Empty when nothing changes.
    pub diff: String,
}

pub fn init(
    options: &AgentInitArguments,
    global: &GlobalArguments,
) -> Result<Answer<Initialized>, Failure> {
    let mut sources = SourceMap::default();
    match update(&mut sources, options.dry_run, global.project.as_deref()) {
        Ok(payload) => Ok(Answer {
            outcome: Outcome::Success,
            payload,
            sources,
            diagnostics: Vec::new(),
        }),
        Err(diagnostic) => Err(Failure::new(sources, vec![diagnostic])),
    }
}

fn update(
    sources: &mut SourceMap,
    dry_run: bool,
    explicit: Option<&str>,
) -> Result<Initialized, Diagnostic> {
    let host = FsHost::new();
    let manifest = manifest(&host, sources, explicit)?;
    let file = sources::load(sources, &host.display(&manifest))?;
    let text = &sources.get(file).text;
    let scripts = config::parse_manifest(text, file)?.scripts;
    let body = section::body(&scripts, &config::written_lint(text));

    let target = manifest.with_file_name(FILE);
    let path = host.display(&target);
    let file = existing(sources, &target, &path)?;
    let before = file.map(|file| sources.get(file).text.as_str());
    let place = match (file, before) {
        (Some(file), Some(text)) => section::find(text, file)?,
        _ => None,
    };
    let action = match (before, &place) {
        (None, _) => Action::Created,
        (_, None) => Action::Appended,
        (_, Some(_)) => Action::Updated,
    };
    let old = before.unwrap_or_default();
    let new = section::placed(old, place, &body);
    let action = if before == Some(&new) {
        Action::Unchanged
    } else {
        action
    };
    let written = action != Action::Unchanged && !dry_run;
    if written {
        saved::rewrite(&target, before, &new)
            .map_err(|err| refused(format!("cannot write `{path}`: {err}")))?;
    }
    let from = before.map_or("/dev/null", |_| &path);
    let diff = section::diff(from, &path, old, &new);
    Ok(Initialized {
        path,
        action,
        written,
        diff,
    })
}

/// The manifest the file goes beside: the `explicit` one, else that of the
/// workspace the nearest one belongs to, else the nearest one.
fn manifest(
    host: &FsHost,
    sources: &mut SourceMap,
    explicit: Option<&str>,
) -> Result<PathBuf, Diagnostic> {
    if let Some(given) = explicit {
        let mut path = project::normalize(&host.cwd.join(given));
        if path.extension().is_none_or(|e| e != "toml") {
            path.push(CONFIG_FILE);
        }
        return if path.is_file() {
            Ok(path)
        } else {
            Err(project::no_project(format!(
                "no `{CONFIG_FILE}` at `{given}`"
            )))
        };
    }
    let nearest = (host.cwd.ancestors())
        .find(|dir| dir.join(CONFIG_FILE).is_file())
        .ok_or_else(|| {
            project::no_project(format!(
                "no `{CONFIG_FILE}` in the working directory or any parent"
            ))
        })?;
    let workspace = workspace::find(host, sources, nearest)?;
    let root = workspace.map_or_else(|| nearest.to_path_buf(), |found| found.root);
    Ok(root.join(CONFIG_FILE))
}

/// The regular file at `target`, shown as `path`; `None` when nothing is
/// there. A link is not followed: its target may be another agent's file.
fn existing(
    sources: &mut SourceMap,
    target: &Path,
    path: &str,
) -> Result<Option<FileId>, Diagnostic> {
    let kind = match fs::symlink_metadata(target) {
        Ok(found) => found.file_type(),
        Err(err) if err.kind() == ErrorKind::NotFound => return Ok(None),
        Err(err) => return Err(refused(format!("cannot read `{path}`: {err}"))),
    };
    let other = if kind.is_file() {
        return sources::load(sources, path).map(Some);
    } else if kind.is_symlink() {
        "a symbolic link"
    } else if kind.is_dir() {
        "a directory"
    } else {
        "a special file"
    };
    Err(refused(format!(
        "`{path}` is {other}; `flick agent init` writes only a regular file"
    )))
}

fn refused(message: String) -> Diagnostic {
    Diagnostic::new(codes::P004, Severity::Error, message)
}
