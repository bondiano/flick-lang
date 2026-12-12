//! `:handle` and `:provide`: session-wide handlers and layers on the VM.

use std::slice;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use flick_core::ir::memory::Name as MemoryName;
use flick_core::repl::{HandlerStyle, SessionPhraseKind};
use flick_vm::session::{EvalOutcome, HandlerKind};

use super::engine::EngineResponse;
use super::output::map_vm_outcome;
use super::vm_engine::VmReplEngine;
use crate::vm::lower;

impl VmReplEngine {
    pub(super) fn install_handle(
        &mut self,
        expr: &str,
        interrupt: Arc<AtomicBool>,
    ) -> EngineResponse {
        self.last_committed = None;
        let accepted = match self.session.enter_handle(expr) {
            Ok(accepted) => accepted,
            Err(diagnostics) => {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: self.render_diagnostics(&diagnostics),
                };
            }
        };
        let module = accepted.phrase.module.clone();
        let entry = MemoryName::new(&module, &accepted.global_name);
        let handled_effects = accepted.handled_effects.clone();
        let kind = match accepted.style {
            HandlerStyle::Thunk { returns_task } => HandlerKind::Thunk { returns_task },
            HandlerStyle::Task { returns_task } => HandlerKind::Task { returns_task },
        };
        let compilation = accepted.compilation;
        if let Some(err_resp) = self.check_vm_lost_binding(&compilation, &module) {
            return err_resp;
        }
        let lowered = match lower::lower(&compilation, slice::from_ref(&entry), false) {
            Ok(lowered) => lowered,
            Err(err) => {
                self.session.rollback_last();
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: format!("VM lowering failed: {err}"),
                };
            }
        };
        let outcome = self.host.install_handler(
            &lowered.program,
            &entry,
            lowered.root.as_ref(),
            kind,
            handled_effects.clone(),
            Some(interrupt),
        );
        match outcome {
            EvalOutcome::Declaration { stdout } => {
                self.compare_history.record_handle(module, expr.to_owned());
                self.record_vm_committed(SessionPhraseKind::Handle, expr);
                let names: Vec<&str> = handled_effects
                    .iter()
                    .map(|e| e.rsplit('.').next().unwrap_or(e.as_str()))
                    .collect();
                let label = if names.is_empty() {
                    "installed handler".to_owned()
                } else {
                    format!("handling {}", names.join(", "))
                };
                EngineResponse::Output {
                    stdout,
                    result: Some(label),
                }
            }
            other => {
                self.session.rollback_last();
                map_vm_outcome(other)
            }
        }
    }

    pub(super) fn install_provide(
        &mut self,
        expr: &str,
        interrupt: Arc<AtomicBool>,
    ) -> EngineResponse {
        self.last_committed = None;
        let accepted = match self.session.enter_provide(expr) {
            Ok(accepted) => accepted,
            Err(diagnostics) => {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: self.render_diagnostics(&diagnostics),
                };
            }
        };
        let module = accepted.phrase.module.clone();
        let entry = MemoryName::new(&module, &accepted.global_name);
        let provided_services = accepted.provided_services.clone();
        let compilation = accepted.compilation;
        if let Some(err_resp) = self.check_vm_lost_binding(&compilation, &module) {
            return err_resp;
        }
        let lowered = match lower::lower(&compilation, slice::from_ref(&entry), false) {
            Ok(lowered) => lowered,
            Err(err) => {
                self.session.rollback_last();
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: format!("VM lowering failed: {err}"),
                };
            }
        };
        let outcome = self.host.install_layer(
            &lowered.program,
            &entry,
            lowered.root.as_ref(),
            provided_services.clone(),
            Some(interrupt),
        );
        match outcome {
            EvalOutcome::Declaration { stdout } => {
                self.compare_history.record_provide(module, expr.to_owned());
                self.record_vm_committed(SessionPhraseKind::Provide, expr);
                let names: Vec<&str> = provided_services
                    .iter()
                    .map(|s| s.rsplit('.').next().unwrap_or(s.as_str()))
                    .collect();
                let label = if names.is_empty() {
                    "provided layer".to_owned()
                } else {
                    format!("provided {}", names.join(", "))
                };
                EngineResponse::Output {
                    stdout,
                    result: Some(label),
                }
            }
            other => {
                self.session.rollback_last();
                map_vm_outcome(other)
            }
        }
    }
}
