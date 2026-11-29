//! Diagnostic rendering, `:fix` preview construction, and VM error mapping for
//! [`super::vm_engine::VmReplEngine`].

use flick_core::diagnostics::Diagnostic;
use flick_core::repl::{Session, format_fix_report, render_diagnostics as render_repl_diagnostics};
use flick_vm::session::EvalOutcome;

use super::engine::{EngineResponse, FixPreview};

/// Renders REPL diagnostics against `session.sources()`, honoring `color` and
/// collapsing repeated identical notes without truncation.
pub(super) fn render_diagnostics(
    session: &Session,
    diagnostics: &[Diagnostic],
    color: bool,
) -> String {
    render_repl_diagnostics(session.sources(), diagnostics, color)
        .trim_end()
        .to_owned()
}

/// Builds a [`FixPreview`] for `:fix` / `:fix!` from the session's last failed
/// phrase.
pub(super) fn prepare_fix(session: &Session, color: bool) -> FixPreview {
    let Some(plan) = session.plan_last_fix() else {
        return FixPreview::NothingToFix;
    };
    let report = format_fix_report(&plan, color);
    match plan.rewritten {
        Some(rewritten) => FixPreview::Ready { report, rewritten },
        None => FixPreview::NoSafeFixes { report },
    }
}

/// Maps a non-success VM [`EvalOutcome`] into a backend-neutral [`EngineResponse`].
pub(super) fn map_error_outcome(outcome: EvalOutcome) -> EngineResponse {
    match outcome {
        EvalOutcome::Value { rendered, stdout } => EngineResponse::Output {
            stdout,
            result: Some(rendered),
        },
        EvalOutcome::Declaration { stdout } => EngineResponse::Output {
            stdout,
            result: None,
        },
        EvalOutcome::TypedError { rendered, stdout } => EngineResponse::TypedError {
            stdout,
            message: rendered,
        },
        EvalOutcome::UnhandledEffect { effect, op, stdout } => {
            let short = effect.rsplit('.').next().unwrap_or(&effect).to_owned();
            let hint = format!(
                "unhandled effect `{short}` (operation `{op}`); \
                 install a handler with `:handle <expr>`"
            );
            EngineResponse::UnhandledEffect {
                stdout,
                effect: short,
                hint,
            }
        }
        EvalOutcome::Interrupted { stdout } => EngineResponse::Interrupted { stdout },
        EvalOutcome::CapabilityDenied {
            capability,
            binding,
            span,
            stdout,
        } => {
            let loc = span.map_or_else(String::new, |s| {
                format!(" (file {}, bytes {}..{})", s.file, s.start, s.end)
            });
            EngineResponse::Error {
                stdout,
                message: format!("capability `{capability}` denied for `{binding}`{loc}"),
            }
        }
        EvalOutcome::LimitExceeded {
            message, stdout, ..
        } => EngineResponse::Error { stdout, message },
        EvalOutcome::Fault { message, stdout } => EngineResponse::Error {
            stdout,
            message: format!("runtime error: {message}"),
        },
    }
}
