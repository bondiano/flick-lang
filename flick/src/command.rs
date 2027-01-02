//! A command produces diagnostics; `run_command` reports them on stderr and
//! turns them into the exit code.

use std::io::{self, Write};
use std::path::Path;
use std::process::ExitCode;
use std::time::{Duration, Instant};

use anstyle::{AnsiColor, Color, Style};
use flick_core::diagnostics::{Diagnostic, Severity};
use flick_core::source::SourceMap;

use crate::args::{DiagnosticsFormat, GlobalArguments};
use crate::report;

const DONE: Style = Style::new()
    .bold()
    .fg_color(Some(Color::Ansi(AnsiColor::Green)));

/// What a command leaves to report: the sources its diagnostics point into.
#[derive(Default)]
pub struct Outcome {
    pub sources: SourceMap,
    pub diagnostics: Vec<Diagnostic>,
}

impl From<Diagnostic> for Outcome {
    fn from(diagnostic: Diagnostic) -> Self {
        Outcome {
            sources: SourceMap::default(),
            diagnostics: vec![diagnostic],
        }
    }
}

pub trait Command {
    fn run(&self) -> Outcome;

    /// What a person reads after the diagnostics of `outcome`, which took
    /// `took`: how the command went, as a build says what it wrote.
    fn summary(&self, _outcome: &Outcome, _took: Duration, _color: bool) -> Option<String> {
        None
    }
}

pub fn run_command(command: &impl Command, global: &GlobalArguments) -> ExitCode {
    let started = Instant::now();
    let mut outcome = command.run();
    // the summary counts what the exit code counts
    if global.warnings_as_errors {
        outcome.diagnostics = report::promote(&outcome.diagnostics);
    }
    // a summary is for a person: `--quiet` and `--diagnostics json` have none
    let summary = (matches!(global.diagnostics, DiagnosticsFormat::Human) && !global.quiet)
        .then(|| command.summary(&outcome, started.elapsed(), report::color(global)))
        .flatten();
    let code = finish(outcome, global);
    if let Some(summary) = summary {
        let _ = io::stderr().lock().write_all(summary.as_bytes());
    }
    code
}

/// The `Done! …` line `run_command` writes for a command's summary: what it
/// did, and in the time it took when that is worth saying, in green on a
/// terminal that colors.
pub fn done(what: &str, took: Option<Duration>, color: bool) -> String {
    let done = if color {
        format!("{DONE}Done!{DONE:#}")
    } else {
        "Done!".to_owned()
    };
    match took {
        Some(took) => format!("\n{done} {what} in {}.\n", took_line(took)),
        None => format!("\n{done} {what}.\n"),
    }
}

/// How long a command took: milliseconds below a second, seconds above, so
/// that a build and a fetch say it the same way.
pub fn took_line(took: Duration) -> String {
    let millis = took.as_secs_f64() * 1000.0;
    // a millisecond short of a second rounds to `1000ms`: call it a second
    if millis < 999.5 {
        format!("{millis:.0}ms")
    } else {
        format!("{:.2}s", took.as_secs_f64())
    }
}

/// `n` with `word`, pluralized.
pub fn plural(n: usize, word: &str) -> String {
    if n == 1 {
        format!("1 {word}")
    } else {
        format!("{n} {word}s")
    }
}

/// `path` with `/` between its parts.
pub fn slashed(path: &Path) -> String {
    let parts: Vec<String> = (path.components())
        .map(|c| c.as_os_str().to_string_lossy().into_owned())
        .collect();
    parts.join("/")
}

/// Whether `outcome` holds an error, so that a command says nothing of what
/// it did: the exit code and the diagnostics say it failed.
pub fn has_errors(outcome: &Outcome) -> bool {
    outcome
        .diagnostics
        .iter()
        .any(|d| d.severity == Severity::Error)
}

/// Reports `outcome` on stderr; its exit code.
pub fn finish(outcome: Outcome, global: &GlobalArguments) -> ExitCode {
    let Outcome {
        sources,
        diagnostics,
    } = outcome;
    report::render(global, &sources, &diagnostics);
    if global.warnings_as_errors {
        return report::exit_code(&report::promote(&diagnostics));
    }
    report::exit_code(&diagnostics)
}
