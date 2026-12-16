//! Diagnostic rendering and `:fix` preview construction for REPL engines
//! backed by `flick_core::repl::Session`.

use flick_core::diagnostics::Diagnostic;
use flick_core::repl::{Session, format_fix_report, render_diagnostics as render_repl_diagnostics};

use super::engine::FixPreview;
#[cfg(feature = "vm")]
use super::engine::{EngineResponse, extract_structured_diags_with_sources};
#[cfg(feature = "vm")]
use super::vm_engine::VmReplEngine;

#[cfg(feature = "vm")]
impl VmReplEngine {
    pub(super) fn render_diagnostics(&self, diagnostics: &[Diagnostic]) -> String {
        render_diagnostics(&self.session, diagnostics, self.print_options.color)
    }

    pub(super) fn diagnostics_error(&mut self, diagnostics: &[Diagnostic]) -> EngineResponse {
        self.last_diagnostics =
            extract_structured_diags_with_sources(self.session.sources(), diagnostics);
        EngineResponse::Error {
            stdout: String::new(),
            message: self.render_diagnostics(diagnostics),
        }
    }
}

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
