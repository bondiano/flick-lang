//! `flick migrate`: rewriting sources written before a language change.

use std::collections::HashMap;
use std::fmt::Write as _;
use std::fs;
use std::io::{self, Write as _};
use std::path::{Path, PathBuf};

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::ide::{Decision, Ide, Spot, fresh_prefix, substitute};
use flick_core::project::{self, Host, Project};
use flick_core::source::SourceMap;
use flick_core::syntax;
use serde_json::json;

mod explicit_std;
mod unified_effects;
mod unified_effects_report;
mod unified_effects_stdlib;

use crate::args::{MigrateArguments, Migration, NumberedPlaceholdersArguments};
use crate::command::{Command, Outcome};
use crate::lsp::snapshot;
use crate::sources::{self, FsHost};

pub struct MigrateCommand {
    options: MigrateArguments,
    project: Option<String>,
    offline: bool,
}

impl MigrateCommand {
    pub fn new(options: MigrateArguments, project: Option<String>, offline: bool) -> Self {
        Self {
            options,
            project,
            offline,
        }
    }
}

impl Command for MigrateCommand {
    fn run(&self) -> Outcome {
        match &self.options.migration {
            Migration::NumberedPlaceholders(options) => {
                numbered_placeholders(options, self.project.as_deref())
            }
            Migration::ExplicitStd(options) => {
                explicit_std::run(options, self.project.as_deref(), self.offline)
            }
            Migration::UnifiedEffects(options) => {
                unified_effects::run(options, self.project.as_deref())
            }
        }
    }
}

/// A source of the project and what the migration does to it.
struct Planned {
    path: PathBuf,
    /// The path as diagnostics show it.
    shown: String,
    original: String,
    spots: Vec<Spot>,
    decisions: Vec<Decision>,
}

impl Planned {
    fn renames(&self) -> impl Iterator<Item = &Spot> {
        self.spots
            .iter()
            .zip(&self.decisions)
            .filter(|(_, d)| **d == Decision::Rename)
            .map(|(s, _)| s)
    }

    /// An ambiguous owner keeps the whole file as written.
    fn writable(&self) -> bool {
        !self.decisions.contains(&Decision::Ambiguous) && self.renames().next().is_some()
    }

    /// The source with its renames applied, or `None` when two overlap.
    fn migrated(&self) -> Option<String> {
        let mut out = String::with_capacity(self.original.len());
        let mut at = 0;
        for spot in self.renames() {
            let (start, end) = (spot.original.0 as usize, spot.original.1 as usize);
            if start < at {
                return None;
            }
            out.push_str(&self.original[at..start]);
            out.push_str(&spot.new);
            at = end;
        }
        out.push_str(&self.original[at..]);
        Some(out)
    }
}

fn numbered_placeholders(
    options: &NumberedPlaceholdersArguments,
    project: Option<&str>,
) -> Outcome {
    let mut outcome = Outcome::default();
    let host = FsHost::new();
    let (project, roots) =
        match super::check::select(&host, &mut outcome.sources, project, &options.paths) {
            Ok(selected) => selected,
            Err(d) => {
                outcome.diagnostics.push(d);
                return outcome;
            }
        };
    let mut files: Vec<(PathBuf, String)> = Vec::new();
    let mut paths: Vec<String> = roots
        .iter()
        .map(|r| r.to_string_lossy().into_owned())
        .collect();
    if options.paths.is_empty()
        && let Some(p) = &project
    {
        let skip = sources::skip_dirs(Some(p));
        sources::companions_skipping(&p.source_root().to_string_lossy(), &skip, &mut paths);
    }
    for path in paths {
        match fs::read_to_string(&path) {
            Ok(text) => files.push((PathBuf::from(path), text)),
            Err(err) => outcome.diagnostics.push(Diagnostic::new(
                codes::P001,
                Severity::Error,
                format!("cannot read `{path}`: {err}"),
            )),
        }
    }
    let planned = plan(&files, project.as_ref(), |path| host.display(path));
    let written = if options.write {
        write(&planned, &mut outcome)
    } else {
        Vec::new()
    };
    let attention = if options.write {
        recheck(&files, &mut outcome)
    } else {
        Vec::new()
    };
    let report = if options.json {
        json_report(&host, &planned, &written, &attention)
    } else {
        human_report(&planned, &written, options.write)
    };
    let _ = io::stdout().lock().write_all(report.as_bytes());
    outcome
}

/// What the migration does to each of `files`: the spots of its names
/// spelled `_1`, `_2`, … and the decision on each, `shown` giving the path
/// a report names.
fn plan(
    files: &[(PathBuf, String)],
    project: Option<&Project>,
    shown: impl Fn(&Path) -> String,
) -> Vec<Planned> {
    let prefix = fresh_prefix(files.iter().map(|(_, text)| text.as_str()));
    let substituted: Vec<_> = files
        .iter()
        .map(|(_, text)| substitute(text, &prefix))
        .collect();
    let mut planned = Vec::new();
    if substituted.iter().any(|s| !s.spots.is_empty()) {
        let docs: HashMap<PathBuf, String> = files
            .iter()
            .zip(&substituted)
            .map(|((path, _), s)| (path.clone(), s.text.clone()))
            .collect();
        let overlay = snapshot::overlay(&docs);
        let mut analyzed = SourceMap::default();
        let roots: Vec<PathBuf> = files.iter().map(|(p, _)| p.clone()).collect();
        let analysis = project::analyze(&overlay, &mut analyzed, project, &roots);
        let ide = Ide {
            analysis: &analysis,
            sources: &analyzed,
        };
        for ((path, original), s) in files.iter().zip(substituted) {
            if s.spots.is_empty() {
                continue;
            }
            let display = path.display().to_string();
            let decisions = match analysis
                .modules
                .iter()
                .find(|m| analyzed.get(m.file).path == display)
            {
                Some(m) => ide.placeholder_decisions(m.file, &s.spots),
                // a file no module analyzed binds nothing it could prove
                None => vec![Decision::Ambiguous; s.spots.len()],
            };
            planned.push(Planned {
                path: path.clone(),
                shown: shown(path),
                original: original.clone(),
                spots: s.spots,
                decisions,
            });
        }
    }
    planned
}

/// The files of `files` the migration rewrites, each with its new text, as
/// `flick migrate numbered-placeholders --write` would write it: what the
/// editor's migration action edits.
pub(crate) fn migrated(
    files: &[(PathBuf, String)],
    project: Option<&Project>,
) -> Vec<(PathBuf, String)> {
    (plan(files, project, |path| path.display().to_string()).into_iter())
        .filter(Planned::writable)
        .filter_map(|p| Some((p.path.clone(), p.migrated()?)))
        .collect()
}

/// Writes each writable file whose text is still the one the plan read.
fn write(planned: &[Planned], outcome: &mut Outcome) -> Vec<PathBuf> {
    let mut written = Vec::new();
    for p in planned.iter().filter(|p| p.writable()) {
        let error = |message: String| Diagnostic::new(codes::P004, Severity::Error, message);
        let shown = p.path.display();
        if fs::read_to_string(&p.path).ok().as_deref() != Some(p.original.as_str()) {
            outcome.diagnostics.push(error(format!(
                "`{shown}` changed while it was migrated; run the migration again"
            )));
            continue;
        }
        let Some(text) = p.migrated() else {
            outcome
                .diagnostics
                .push(error(format!("`{shown}`: overlapping replacements")));
            continue;
        };
        match fs::write(&p.path, text) {
            Ok(()) => written.push(p.path.clone()),
            Err(err) => outcome
                .diagnostics
                .push(error(format!("cannot write `{shown}`: {err}"))),
        }
    }
    written
}

/// Parses every source again with the current grammar: what still spells
/// a name `_1` is reported, and its file needs attention.
fn recheck(files: &[(PathBuf, String)], outcome: &mut Outcome) -> Vec<PathBuf> {
    let mut attention = Vec::new();
    for (path, _) in files {
        let Ok(text) = fs::read_to_string(path) else {
            continue;
        };
        let file = outcome.sources.add(path.display().to_string(), text);
        let parsed = syntax::parse(&outcome.sources.get(file).text, file);
        let left: Vec<Diagnostic> = parsed
            .diagnostics
            .into_iter()
            .filter(|d| [codes::S020, codes::S021, codes::S022].contains(&d.code))
            .collect();
        if !left.is_empty() {
            attention.push(path.clone());
            outcome.diagnostics.extend(left);
        }
    }
    attention
}

fn word(decision: Decision) -> &'static str {
    match decision {
        Decision::Rename => "rename",
        Decision::Placeholder => "placeholder",
        Decision::Public => "public",
        Decision::Ambiguous => "ambiguous",
    }
}

fn line_col(text: &str, at: u32) -> (usize, usize) {
    let before = &text[..at as usize];
    let line = before.matches('\n').count() + 1;
    let col = before
        .rfind('\n')
        .map_or(before.len(), |i| before.len() - i - 1)
        + 1;
    (line, col)
}

fn human_report(planned: &[Planned], written: &[PathBuf], write: bool) -> String {
    let mut out = String::new();
    if planned.is_empty() {
        return "no names spelled `_1`, `_2`, … to migrate\n".into();
    }
    for p in planned {
        let _ = writeln!(out, "{}", p.shown);
        for (spot, decision) in p.spots.iter().zip(&p.decisions) {
            let (line, col) = line_col(&p.original, spot.original.0);
            let what = match decision {
                Decision::Rename => format!("rename `{}` to `{}`", spot.old, spot.new),
                Decision::Placeholder => format!("keep the placeholder `{}`", spot.old),
                Decision::Public => {
                    format!("`{}` is exposed: rename it with its dependents", spot.old)
                }
                Decision::Ambiguous => format!(
                    "`{}` is ambiguous: its parentheses mix legacy names and placeholders",
                    spot.old
                ),
            };
            let _ = writeln!(out, "  {line}:{col} {what}");
        }
    }
    let renames: usize = planned
        .iter()
        .filter(|p| p.writable())
        .map(|p| p.renames().count())
        .sum();
    let _ = if write {
        writeln!(
            out,
            "renamed {renames} occurrences, wrote {} files",
            written.len()
        )
    } else {
        writeln!(
            out,
            "{renames} occurrences to rename; run with `--write` to apply"
        )
    };
    out
}

fn json_report(
    host: &FsHost,
    planned: &[Planned],
    written: &[PathBuf],
    attention: &[PathBuf],
) -> String {
    let files: Vec<_> = planned
        .iter()
        .map(|p| {
            let spots: Vec<_> = p
                .spots
                .iter()
                .zip(&p.decisions)
                .map(|(s, d)| {
                    let (line, column) = line_col(&p.original, s.original.0);
                    json!({ "line": line, "column": column, "old": s.old, "new": s.new, "decision": word(*d) })
                })
                .collect();
            json!({ "path": p.shown, "spots": spots })
        })
        .collect();
    let shown = |paths: &[PathBuf]| paths.iter().map(|p| host.display(p)).collect::<Vec<_>>();
    let mut out =
        json!({ "files": files, "written": shown(written), "attention": shown(attention) })
            .to_string();
    out.push('\n');
    out
}
