//! CLI REPL breakpoint resolution and debugger command dispatch over
//! [`flick_vm::repl_host::ReplHost`].

use std::sync::atomic::AtomicBool;

use flick_core::iface::{Export, Interface};
use flick_core::ir::memory::Name as MemoryName;
use flick_core::repl::{Session, SessionPhraseKind, TypePrintContext};
use flick_core::types::Type;
use flick_vm::debug::BreakpointSpec;
use flick_vm::repl_host::DebugCommandReply;
use flick_vm::session::VmSession;

use super::compare::history::LetBangBinder;
use super::debug_command::{BreakTarget, DebugCommand};
use super::engine::{EngineResponse, ReloadOutcome};
use super::vm_engine::VmReplEngine;

/// Kind-specific commit metadata retained while a debugged phrase is paused.
pub(super) enum PausedKind {
    Expression {
        display_ty: Option<Type>,
        err_type: Option<Type>,
    },
    Declarations {
        module: String,
        decl_kind: SessionPhraseKind,
        phrase_names: Vec<Export>,
        phrase_iface: Interface,
    },
    LetBang {
        module: String,
        err_type: Option<Type>,
        phrase_names: Vec<Export>,
        phrase_iface: Interface,
        binders: Vec<LetBangBinder>,
    },
}

/// CLI-only metadata retained alongside the paused phrase managed by
/// [`flick_vm::repl_host::ReplHost`].
pub(super) struct PausedPhrase {
    pub(super) input: String,
    pub(super) type_ctx: TypePrintContext,
    pub(super) kind: PausedKind,
}

pub(super) fn error(message: impl Into<String>) -> EngineResponse {
    EngineResponse::Error {
        stdout: String::new(),
        message: message.into(),
    }
}

pub(super) fn output(result: String) -> EngineResponse {
    EngineResponse::Output {
        stdout: String::new(),
        result: Some(result),
    }
}

/// What a command that changes the session answers while a phrase is
/// paused: the paused evaluation holds the session's globals.
pub(super) const PAUSED: &str = super::engine_types::PAUSED_SESSION_REFUSAL;

/// Resolves a CLI `:break` target against `session`'s scope and loaded source files.
pub(super) fn resolve_cli_target(
    session: &Session,
    vm: &mut VmSession,
    target: &BreakTarget,
) -> Result<Option<BreakpointSpec>, String> {
    Ok(Some(match target {
        BreakTarget::Error => return Ok(None),
        BreakTarget::Function(name) => {
            let (module, function) = match name.rsplit_once('.') {
                Some((module, function)) => (module.to_owned(), function),
                None => (
                    session
                        .value_module(name)
                        .ok_or_else(|| format!("no function `{name}` in scope"))?,
                    name.as_str(),
                ),
            };
            BreakpointSpec::Function(MemoryName::new(&module, function))
        }
        BreakTarget::Line { file, line } => {
            let (module, id, starts) = session
                .loaded_source(file)
                .ok_or_else(|| format!("no loaded module was read from `{file}`"))?;
            vm.set_source_lines(id, starts);
            BreakpointSpec::Line {
                module,
                file: id,
                line: *line,
            }
        }
        BreakTarget::Operation { effect, op } => BreakpointSpec::Operation {
            effect: effect.clone(),
            op: op.clone(),
        },
        BreakTarget::Machine { module, refused } => BreakpointSpec::Machine {
            module: session.resolve_module_name(module),
            refused: *refused,
        },
    }))
}

impl VmReplEngine {
    /// The refusal of a command that changes the session, while paused.
    pub(super) fn refuse_while_paused(&self) -> Option<EngineResponse> {
        self.host.is_paused().then(|| error(PAUSED))
    }

    pub(super) fn debug_command(
        &mut self,
        command: DebugCommand,
        interrupt: &AtomicBool,
    ) -> EngineResponse {
        self.last_diagnostics.clear();
        match self.host.debug_command(command, |vm, target| {
            resolve_cli_target(&self.session, vm, target)
        }) {
            DebugCommandReply::Output(text) => output(text),
            DebugCommandReply::Error(message) => error(message),
            DebugCommandReply::Resume => self.drive_active_phrase(interrupt),
            DebugCommandReply::Abort => self.abort_paused_phrase(),
        }
    }

    /// Sets the breakpoints again in reloaded code, naming those whose
    /// function or line no longer exists.
    pub(super) fn rearm_after_reload(&mut self, outcome: ReloadOutcome) -> ReloadOutcome {
        if !matches!(
            outcome,
            ReloadOutcome::HotSwapped { .. } | ReloadOutcome::FullReloaded { .. }
        ) {
            return outcome;
        }
        let dropped = self
            .host
            .rearm_breakpoints(|vm, target| resolve_cli_target(&self.session, vm, target));
        if dropped.is_empty() {
            return outcome;
        }
        match outcome {
            ReloadOutcome::HotSwapped {
                revision,
                changed_modules,
                reused_modules,
                mut summary,
            } => {
                for line in dropped {
                    summary.push('\n');
                    summary.push_str(&line);
                }
                ReloadOutcome::HotSwapped {
                    revision,
                    changed_modules,
                    reused_modules,
                    summary,
                }
            }
            ReloadOutcome::FullReloaded {
                revision,
                changed_modules,
                reused_modules,
                summary,
                mut notices,
            } => {
                notices.extend(dropped);
                ReloadOutcome::FullReloaded {
                    revision,
                    changed_modules,
                    reused_modules,
                    summary,
                    notices,
                }
            }
            other => other,
        }
    }
}
