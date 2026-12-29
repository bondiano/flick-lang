//! The JSON of `flick agent --json`: every run prints one value, whatever
//! came of it. `docs/public/schemas/agent-v1.json` describes it. An answer
//! of `flick mcp` is the same value with what a server adds.

use std::io::{self, Write};
use std::process::ExitCode;

use flick_core::diagnostics::{Diagnostic, render as renderers};
use flick_core::source::SourceMap;
use serde::Serialize;

use crate::report;

/// Changes when a reader of the previous version could misread an answer.
pub const SCHEMA_VERSION: u32 = 1;

/// What came of a run, with an exit code for each.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum Outcome {
    Success,
    /// An answer that errors in the project leave incomplete.
    Partial,
    /// The target names nothing.
    Missing,
    /// The target names several things.
    Ambiguous,
    /// Wrong options or configuration.
    Invalid,
    /// An error of the tool itself.
    Internal,
}

impl Outcome {
    pub fn code(self) -> ExitCode {
        ExitCode::from(match self {
            // `flick check` judges the project; the answer was given
            Self::Success | Self::Partial => 0,
            Self::Missing | Self::Ambiguous => 1,
            Self::Invalid => 2,
            Self::Internal => 3,
        })
    }

    /// Of a run that ended with `diagnostics` before it had an answer.
    pub fn of(diagnostics: &[Diagnostic]) -> Self {
        match report::code(diagnostics) {
            3 => Self::Internal,
            _ => Self::Invalid,
        }
    }
}

#[derive(Serialize)]
#[serde(rename_all = "kebab-case")]
pub struct Envelope<'a, P, D> {
    pub schema_version: u32,
    pub command: Option<&'a str>,
    pub outcome: Outcome,
    #[serde(flatten)]
    pub live: Option<Live>,
    pub payload: Option<P>,
    pub diagnostics: Vec<D>,
}

/// What only an answer of a server says, whose files change between two.
#[derive(Serialize)]
#[serde(rename_all = "kebab-case")]
pub struct Live {
    /// The state of the files it was computed from; `None` when it read none.
    pub revision: Option<String>,
    /// How many diagnostics `diagnostics` leaves out.
    pub omitted_diagnostics: usize,
}

/// What a target that selected nothing could have meant.
#[derive(Serialize)]
pub struct Candidates {
    pub candidates: Vec<String>,
}

/// Prints the one value of a run. `command` is `None` when the arguments
/// name none.
pub fn print(
    command: Option<&str>,
    outcome: Outcome,
    payload: Option<impl Serialize>,
    sources: &SourceMap,
    diagnostics: &[Diagnostic],
) {
    let envelope = Envelope {
        schema_version: SCHEMA_VERSION,
        command,
        outcome,
        live: None,
        payload,
        diagnostics: renderers::json_events(sources, diagnostics).collect::<Vec<_>>(),
    };
    let mut text = serde_json::to_string(&envelope).expect("an answer serializes");
    text.push('\n');
    // stdout closed: nobody is left to tell
    let _ = io::stdout().lock().write_all(text.as_bytes());
}
