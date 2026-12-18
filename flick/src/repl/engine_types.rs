//! Shared response, reload, timing, and diagnostic types for [`super::engine::ReplEngine`].

use std::slice;
use std::sync::Arc;

use flick_core::diagnostics::{Diagnostic, Severity, render as diag_render};
use flick_core::repl::{DependentPhrase, IncompatibleDef, ProjectRevision, ReplCompletion};
use flick_core::source::SourceMap;

/// Standard refusal returned by commands that mutate or reset session state
/// while a phrase is paused at a CLI debugger breakpoint.
pub(super) const PAUSED_SESSION_REFUSAL: &str =
    "a phrase is paused: `:continue` or `:abort` it first";

/// Thread-safe handle querying live-session completions while the interactive
/// editor is waiting for input.
pub type CompletionHandle = Arc<dyn Fn(&str, u32, bool) -> Vec<ReplCompletion> + Send + Sync>;

/// Thread-safe handle triggering `:reload` from a background `--watch` thread.
pub type WatchReloadHandle = Arc<dyn Fn(ReloadMode) -> ReloadOutcome + Send + Sync>;

/// Mode for [`super::engine::ReplEngine::reload`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReloadMode {
    /// Re-check changed modules and hot-swap compatible definitions in place.
    HotSwap,
    /// Perform a full reload, replaying accepted declarations and handlers.
    ForceFull,
}

/// Structured outcome of [`super::engine::ReplEngine::reload`].
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(not(feature = "vm"), allow(dead_code))]
pub enum ReloadOutcome {
    /// No tracked project or `:load`ed file changed.
    Unchanged,
    /// Compatible changes were hot-swapped into the live session.
    HotSwapped {
        revision: ProjectRevision,
        changed_modules: Vec<String>,
        reused_modules: Vec<String>,
        summary: String,
    },
    /// A full reload completed and replayed session declarations.
    FullReloaded {
        revision: ProjectRevision,
        changed_modules: Vec<String>,
        reused_modules: Vec<String>,
        summary: String,
        notices: Vec<String>,
    },
    /// At least one definition changed incompatibly; old definitions remain
    /// active until the user confirms a full reload.
    NeedsConfirmation {
        incompatible: Vec<IncompatibleDef>,
        dependent_phrases: Vec<DependentPhrase>,
        report: String,
    },
    /// Compilation or reload error; previous loaded version remains active.
    Error {
        diagnostics: Vec<Diagnostic>,
        message: String,
        already_reported: bool,
    },
}

/// Structured compile diagnostic with UTF-8 byte span inside the submitted phrase.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructuredDiag {
    pub code: String,
    pub severity: &'static str,
    pub message: String,
    pub start: u32,
    pub end: u32,
    /// Pre-rendered NDJSON line matching `flick --diagnostics json` when a
    /// [`SourceMap`] was available at capture time.
    pub json: Option<String>,
}

/// Converts compiler [`Diagnostic`]s into phrase-relative [`StructuredDiag`]s
/// together with canonical `--diagnostics json` lines rendered against `sources`.
#[must_use]
pub fn extract_structured_diags_with_sources(
    sources: &SourceMap,
    diagnostics: &[Diagnostic],
) -> Vec<StructuredDiag> {
    diagnostics
        .iter()
        .map(|d| {
            let (start, end) = d.span.map_or((0, 0), |s| (s.start, s.end));
            let severity = match d.severity {
                Severity::Error => "error",
                Severity::Warning => "warning",
                Severity::Note => "note",
            };
            let json = diag_render::render_json(sources, slice::from_ref(d))
                .trim_end_matches('\n')
                .to_owned();
            StructuredDiag {
                code: d.code.to_string(),
                severity,
                message: d.message.clone(),
                start,
                end,
                json: Some(json),
            }
        })
        .collect()
}

/// Converts compiler [`Diagnostic`]s into phrase-relative [`StructuredDiag`]s.
#[must_use]
#[allow(dead_code)]
pub fn extract_structured_diags(diagnostics: &[Diagnostic]) -> Vec<StructuredDiag> {
    diagnostics
        .iter()
        .map(|d| {
            let (start, end) = d.span.map_or((0, 0), |s| (s.start, s.end));
            StructuredDiag {
                code: d.code.to_string(),
                severity: severity_name(d.severity),
                message: d.message.clone(),
                start,
                end,
                json: None,
            }
        })
        .collect()
}

/// The protocol name of a diagnostic severity.
#[must_use]
pub const fn severity_name(severity: Severity) -> &'static str {
    match severity {
        Severity::Error => "error",
        Severity::Warning => "warning",
        Severity::Note => "note",
    }
}

/// Wall-clock timing breakdown reported for the most recent evaluated phrase.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
#[allow(clippy::struct_field_names)]
pub struct PhraseTiming {
    pub elapsed_ms: u64,
    pub build_ms: Option<u64>,
    pub run_ms: Option<u64>,
}

/// Structured outcome returned by a [`super::engine::ReplEngine`] for one command or phrase.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EngineResponse {
    /// Successful evaluation or command, with optional captured program stdout
    /// and optional formatted result line (such as `42 : Int`).
    Output {
        stdout: String,
        result: Option<String>,
    },
    /// A task failed with a typed Flick error; the session stays alive.
    TypedError { stdout: String, message: String },
    /// An expression performed an unhandled user effect.
    UnhandledEffect {
        stdout: String,
        effect: String,
        hint: String,
    },
    /// Evaluation was interrupted (Ctrl-C / `SIGINT`); scopes finalized cleanly.
    Interrupted { stdout: String },
    /// Compile diagnostic, invalid command, or runtime fault.
    Error { stdout: String, message: String },
}

/// Preview returned by [`super::engine::ReplEngine::prepare_fix`] for `:fix` / `:fix!`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FixPreview {
    /// No failed phrase is recorded in the session.
    NothingToFix,
    /// The last failed phrase has no safe fixes (report explains why and lists any unsafe fixes).
    NoSafeFixes { report: String },
    /// Safe fixes produced `rewritten` along with a human-readable diff report.
    Ready { report: String, rewritten: String },
}
