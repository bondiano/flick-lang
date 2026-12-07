mod canonical;

use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::time::Duration;
use std::{fs, io};

use anstyle::{AnsiColor, Color, Style};
use clap::CommandFactory;
use clap::error::ErrorKind;
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::fmt;
use flick_core::project::{self, FormatPlugins, Project};
use flick_core::source::{FileId, SourceMap, Span};

use crate::args::{CommandArguments, FmtArguments};
use crate::command::{Command, Outcome};
use crate::fln_files;
use crate::sources::{self, FsHost};

const DONE: Style = Style::new()
    .bold()
    .fg_color(Some(Color::Ansi(AnsiColor::Green)));

pub struct FmtCommand {
    options: FmtArguments,
    project: Option<String>,
    changed: Cell<usize>,
}

impl FmtCommand {
    /// Exits with a usage error (code 2) for `--stdin-filepath` without
    /// `--stdin`: clap's `requires` counts the defaulted bool flag as present.
    pub fn new(options: FmtArguments, project: Option<String>) -> Self {
        if options.stdin_filepath.is_some() && !options.stdin {
            CommandArguments::command()
                .error(
                    ErrorKind::MissingRequiredArgument,
                    "`--stdin-filepath` requires `--stdin`",
                )
                .exit();
        }
        Self {
            options,
            project,
            changed: Cell::new(0),
        }
    }

    fn files(&self) -> Outcome {
        let mut outcome = Outcome::default();
        let mut changed = 0;
        let mut paths = Vec::new();
        let host = sources::FsHost::new();
        let project = if self.options.paths.is_empty() {
            // without paths: the project's source and test roots
            match super::check::select(&host, &mut outcome.sources, self.project.as_deref(), &[]) {
                Ok((project, roots)) => {
                    paths.extend(roots.iter().map(|r| r.to_string_lossy().into_owned()));
                    // the test companions beside the sources are formatted too
                    if let Some(p) = &project {
                        let skip = sources::skip_dirs(Some(p));
                        sources::companions_skipping(
                            &p.source_root().to_string_lossy(),
                            &skip,
                            &mut paths,
                        );
                    }
                    project
                }
                Err(d) => {
                    outcome.diagnostics.push(d);
                    return outcome;
                }
            }
        } else {
            self.project_at(&host, &mut outcome.sources, &host.cwd)
        };
        let canonical = self.canonical(&self.options.paths, HashMap::new(), &mut outcome);
        let mut plugins = FormatPlugins::new(&host, &mut outcome.sources, project.as_ref());
        let skip = sources::skip_dirs(project.as_ref());
        for path in &self.options.paths {
            sources::all_files_skipping(path, &skip, &mut paths);
        }
        let mut seen = HashSet::new();
        for path in paths {
            // Path equality ignores `.` without collapsing `..` through symlinks.
            if !seen.insert(host.cwd.join(&path)) {
                continue;
            }
            let file = match sources::load(&mut outcome.sources, &path) {
                Ok(file) => file,
                Err(error) => {
                    outcome.diagnostics.push(error);
                    continue;
                }
            };
            let text = outcome.sources.get(file).text.clone();
            let laid = if fln_files::is_fln_str(&path) {
                fln_files::format_fln(file, &path, &text)
            } else {
                // the canonical text, when it differs, is laid out instead
                let key = project::normalize(&host.cwd.join(&path));
                let (subject, at) = match canonical.get(&key) {
                    Some(shorter) if *shorter != text => (
                        shorter.clone(),
                        outcome.sources.add(path.clone(), shorter.clone()),
                    ),
                    _ => (text.clone(), file),
                };
                let found = plugins.of(&subject, at);
                fmt::format_with(&subject, at, &|head| found.get(head).cloned())
            };
            let laid_out = match laid {
                Ok(out) if out == text => false,
                Ok(out) if self.options.check => {
                    let unformatted = not_formatted(&outcome.sources, file, &out);
                    outcome.diagnostics.push(unformatted);
                    true
                }
                Ok(out) => {
                    outcome.diagnostics.extend(write(&path, &text, &out));
                    true
                }
                Err(errors) => {
                    outcome.diagnostics.extend(errors);
                    false
                }
            };
            changed += usize::from(laid_out);
        }
        self.changed.set(changed);
        outcome
    }

    /// The canonical texts of the Flick files `paths` selects, starting from
    /// `edits`; none with `--layout-only`, or when the project cannot be
    /// shortened to a fixed point (reported).
    fn canonical(
        &self,
        paths: &[String],
        edits: HashMap<PathBuf, String>,
        outcome: &mut Outcome,
    ) -> HashMap<PathBuf, String> {
        if self.options.layout_only {
            return HashMap::new();
        }
        canonical::canonical(self.project.as_deref(), paths, edits).unwrap_or_else(|unsettled| {
            outcome.diagnostics.push(unsettled);
            HashMap::new()
        })
    }

    /// The project at `dir` whose packages' plugins lay out blocks, when
    /// there is one; a broken manifest leaves blocks as written, for
    /// `flick check` to report.
    fn project_at(&self, host: &FsHost, sources: &mut SourceMap, dir: &Path) -> Option<Project> {
        let explicit = self.project.as_deref().map(Path::new);
        project::discover(host, sources, dir, explicit)
            .ok()
            .flatten()
    }

    fn stdin(&self) -> Outcome {
        let mut outcome = Outcome::default();
        let path = self.options.stdin_filepath.as_deref().unwrap_or("<stdin>");
        let file = match sources::load_stdin(&mut outcome.sources, path) {
            Ok(file) => file,
            Err(error) => {
                outcome.diagnostics.push(error);
                return outcome;
            }
        };
        let text = outcome.sources.get(file).text.clone();
        let formatted = if fln_files::is_fln_str(path) {
            fln_files::format_fln(file, path, &text)
        } else {
            let host = sources::FsHost::new();
            let at = host.cwd.join(path);
            let dir = at
                .parent()
                .map_or_else(|| host.cwd.clone(), Path::to_path_buf);
            // the editor's text stands for the file, in its project
            let key = project::normalize(&at);
            let subject = if self.options.stdin_filepath.is_some() {
                let edits = HashMap::from([(key.clone(), text.clone())]);
                let paths = [path.to_owned()];
                (self.canonical(&paths, edits, &mut outcome).remove(&key))
                    .filter(|shorter| *shorter != text)
                    .map(|shorter| (outcome.sources.add(path, shorter.clone()), shorter))
            } else {
                None
            };
            let (at, subject) = subject.unwrap_or((file, text.clone()));
            let project = self.project_at(&host, &mut outcome.sources, &dir);
            let mut plugins = FormatPlugins::new(&host, &mut outcome.sources, project.as_ref());
            let found = plugins.of(&subject, at);
            fmt::format_with(&subject, at, &|head| found.get(head).cloned())
        };
        match formatted {
            Ok(out) if self.options.check => {
                if out != text {
                    let unformatted = not_formatted(&outcome.sources, file, &out);
                    outcome.diagnostics.push(unformatted);
                }
            }
            Ok(out) => {
                // stdout closed by the editor: nothing useful left to do
                let _ = io::stdout().lock().write_all(out.as_bytes());
            }
            Err(errors) => outcome.diagnostics = errors,
        }
        outcome
    }
}

impl Command for FmtCommand {
    fn run(&self) -> Outcome {
        if self.options.stdin {
            self.stdin()
        } else {
            self.files()
        }
    }

    /// What `fmt` did, as `build` says what it wrote; `--stdin` prints the
    /// text itself, so it says nothing.
    fn summary(&self, outcome: &Outcome, took: Duration, color: bool) -> Option<String> {
        if self.options.stdin {
            return None;
        }
        // `--check` reports an unformatted file as `P002`, which the summary
        // counts; anything else that failed leaves the summary out
        let failed = outcome.diagnostics.iter().any(|d| {
            d.severity == Severity::Error && !(self.options.check && d.code == codes::P002)
        });
        if failed {
            return None;
        }
        let paint = |style: Style, text: &str| {
            if color {
                format!("{style}{text}{style:#}")
            } else {
                text.to_owned()
            }
        };
        let done = paint(DONE, "Done!");
        let what = match (self.changed.get(), self.options.check) {
            (0, false) => return Some(format!("\n{done} Nothing to format.\n")),
            (0, true) => return Some(format!("\n{done} All files are formatted.\n")),
            (1, false) => "Formatted 1 file".to_owned(),
            (n, false) => format!("Formatted {n} files"),
            (1, true) => "1 file is not formatted".to_owned(),
            (n, true) => format!("{n} files are not formatted"),
        };
        let took = took.as_secs_f64() * 1000.0;
        Some(format!("\n{done} {what} in {took:.0}ms.\n"))
    }
}

/// Writes `out` over the file at `path` when it still holds `before`, the
/// text formatted: through a file beside it, so a failed write leaves the
/// file whole, and never over an edit made meanwhile.
fn write(path: &str, before: &str, out: &str) -> Option<Diagnostic> {
    let cannot = |why: String| {
        let message = format!("cannot write `{path}`: {why}");
        Some(Diagnostic::new(codes::P004, Severity::Error, message))
    };
    if fs::read_to_string(path).ok().as_deref() != Some(before) {
        return cannot("it changed while it was formatted".to_owned());
    }
    let beside = format!("{path}.flick-fmt");
    if let Err(err) = fs::write(&beside, out).and_then(|()| fs::rename(&beside, path)) {
        let _ = fs::remove_file(&beside);
        return cannot(err.to_string());
    }
    None
}

/// `P002` pointing at the first line that formatting changes.
fn not_formatted(sources: &SourceMap, file: FileId, formatted: &str) -> Diagnostic {
    let text = &sources.get(file).text;
    let differs = text
        .bytes()
        .zip(formatted.bytes())
        .position(|(a, b)| a != b)
        .unwrap_or(text.len().min(formatted.len()));
    let start = text[..differs].rfind('\n').map_or(0, |i| i + 1);
    let end = text[start..].find('\n').map_or(text.len(), |i| start + i);
    let offset = |n: usize| u32::try_from(n).expect("source offsets fit in u32");
    Diagnostic::error(
        codes::P002,
        format!("`{}` is not formatted", sources.get(file).path),
        Span::new(file, offset(start), offset(end)),
    )
}
