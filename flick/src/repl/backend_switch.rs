//! `:backend <name>` switching, `:restart`, `:rerun <N>`, and automatic
//! crash/interrupt recovery host engine (`#1016`).

use std::sync::{Arc, Mutex};
use std::time::Duration;

use flick_core::repl::PrintOptions;

#[cfg(test)]
pub use super::backend_catalog::resolve_cli_backend;
pub use super::backend_catalog::resolve_cli_backend_with_project;
use super::backend_engine::{BackendReplEngine, capability_label};
use super::config::{ProjectContext, RedefMode, ReplayEffectsPolicy};
use super::engine::{
    CompletionHandle, EngineResponse, ReplEngine, SignatureHandle, WatchReloadHandle,
};
use super::output::DEFAULT_MAX_VALUE_BYTES;
use super::recovery::{SessionLog, restore_session};
#[cfg(feature = "vm")]
use super::vm_engine::VmReplEngine;
#[cfg(feature = "vm")]
use super::worker::SessionWorker;
#[cfg(feature = "vm")]
use crate::toolchain;

/// Callback that opens a [`BackendReplEngine`] by user-facing backend name.
pub type BackendResolver =
    Box<dyn FnMut(&str, PrintOptions) -> Result<Box<BackendReplEngine>, String> + Send>;

#[cfg(feature = "vm")]
pub(super) type VmWorker = SessionWorker<VmReplEngine, Box<dyn Fn() -> VmReplEngine + Send + Sync>>;

pub(super) enum ActiveEngine {
    #[cfg(feature = "vm")]
    Vm(Box<VmWorker>),
    Backend(Box<BackendReplEngine>),
}

/// REPL host engine that delegates to the active engine, maintains the
/// canonical session phrase log, and applies one unified 3-step restore policy
/// across `:backend <name>`, `:restart`, and automatic crash/interrupt recovery.
pub struct SwitchingReplEngine {
    pub(super) active: ActiveEngine,
    pub(super) active_name: String,
    pub(super) print_options: PrintOptions,
    pub(super) max_value_bytes: usize,
    pub(super) timeout: Option<Duration>,
    pub(super) replay_effects: ReplayEffectsPolicy,
    pub(super) redef_mode: RedefMode,
    pub(super) resolver: BackendResolver,
    pub(super) completion_slot: Arc<Mutex<Option<CompletionHandle>>>,
    pub(super) signature_slot: Arc<Mutex<Option<SignatureHandle>>>,
    pub(super) watch_slot: Arc<Mutex<Option<WatchReloadHandle>>>,
    pub(super) project_context: Option<ProjectContext>,
    #[cfg(feature = "vm")]
    pub(super) vm_context_error: Option<String>,
    pub(super) log: SessionLog,
    pub(super) combined_notices: Vec<String>,
    pub(super) last_interrupt_note: Option<String>,
}

impl SwitchingReplEngine {
    #[cfg(all(feature = "vm", test))]
    pub fn new_vm(print_options: PrintOptions, resolver: BackendResolver) -> Self {
        Self::new_vm_inner(print_options, resolver, None)
    }

    #[cfg(feature = "vm")]
    pub fn new_vm_with_project(
        print_options: PrintOptions,
        resolver: BackendResolver,
        project_context: ProjectContext,
    ) -> Self {
        Self::new_vm_inner(print_options, resolver, Some(project_context))
    }

    #[cfg(feature = "vm")]
    fn new_vm_inner(
        print_options: PrintOptions,
        resolver: BackendResolver,
        project_context: Option<ProjectContext>,
    ) -> Self {
        let max_value_bytes = DEFAULT_MAX_VALUE_BYTES;
        let worker = spawn_vm_worker(
            print_options,
            max_value_bytes,
            None,
            project_context.clone(),
        );
        let handle = worker.completion_handle();
        let signature = worker.signature_handle();
        let watch_handle = worker.watch_reload_handle();
        Self {
            active: ActiveEngine::Vm(Box::new(worker)),
            active_name: "vm".to_owned(),
            print_options,
            max_value_bytes,
            timeout: None,
            replay_effects: ReplayEffectsPolicy::Warn,
            redef_mode: RedefMode::Shadow,
            resolver,
            completion_slot: Arc::new(Mutex::new(handle)),
            signature_slot: Arc::new(Mutex::new(signature)),
            watch_slot: Arc::new(Mutex::new(watch_handle)),
            project_context,
            vm_context_error: None,
            log: SessionLog::default(),
            combined_notices: Vec::new(),
            last_interrupt_note: None,
        }
    }

    #[allow(dead_code)]
    pub fn new_backend(
        engine: Box<BackendReplEngine>,
        print_options: PrintOptions,
        resolver: BackendResolver,
    ) -> Self {
        Self::new_backend_inner(engine, print_options, resolver, None)
    }

    pub fn new_backend_with_project(
        engine: Box<BackendReplEngine>,
        print_options: PrintOptions,
        resolver: BackendResolver,
        project_context: ProjectContext,
    ) -> Self {
        Self::new_backend_inner(engine, print_options, resolver, Some(project_context))
    }

    fn new_backend_inner(
        mut engine: Box<BackendReplEngine>,
        print_options: PrintOptions,
        resolver: BackendResolver,
        project_context: Option<ProjectContext>,
    ) -> Self {
        let max_value_bytes = DEFAULT_MAX_VALUE_BYTES;
        let active_name = engine.backend_name().to_owned();
        engine.set_print_options(print_options);
        engine.set_max_value_bytes(max_value_bytes);
        let handle = engine.completion_handle();
        let signature = engine.signature_handle();
        Self {
            active: ActiveEngine::Backend(engine),
            active_name,
            print_options,
            max_value_bytes,
            timeout: None,
            replay_effects: ReplayEffectsPolicy::Warn,
            redef_mode: RedefMode::Shadow,
            resolver,
            completion_slot: Arc::new(Mutex::new(handle)),
            signature_slot: Arc::new(Mutex::new(signature)),
            watch_slot: Arc::new(Mutex::new(None)),
            project_context,
            #[cfg(feature = "vm")]
            vm_context_error: None,
            log: SessionLog::default(),
            combined_notices: Vec::new(),
            last_interrupt_note: None,
        }
    }

    #[cfg(feature = "vm")]
    #[must_use]
    pub fn with_vm_context(mut self, context: Result<ProjectContext, String>) -> Self {
        match context {
            Ok(ctx) => {
                self.project_context = Some(ctx);
                self.vm_context_error = None;
            }
            Err(err) => {
                self.vm_context_error = Some(err);
            }
        }
        self
    }

    pub(super) fn sync_handles(&self) {
        let completion = self.active_ref().completion_handle();
        let watch = self.active_ref().watch_reload_handle();
        if let Ok(mut slot) = self.signature_slot.lock() {
            *slot = self.active_ref().signature_handle();
        }
        if let Ok(mut slot) = self.completion_slot.lock() {
            *slot = completion;
        }
        if let Ok(mut slot) = self.watch_slot.lock() {
            *slot = watch;
        }
    }

    #[cfg(test)]
    pub fn active_child_pid(&self) -> Option<u32> {
        match &self.active {
            ActiveEngine::Backend(backend) => backend.child_pid(),
            #[cfg(feature = "vm")]
            ActiveEngine::Vm(_) => None,
        }
    }

    pub(super) fn active_mut(&mut self) -> &mut dyn ReplEngine {
        match &mut self.active {
            #[cfg(feature = "vm")]
            ActiveEngine::Vm(vm) => vm.as_mut(),
            ActiveEngine::Backend(backend) => backend.as_mut(),
        }
    }

    pub(super) fn active_ref(&self) -> &dyn ReplEngine {
        match &self.active {
            #[cfg(feature = "vm")]
            ActiveEngine::Vm(vm) => vm.as_ref(),
            ActiveEngine::Backend(backend) => backend.as_ref(),
        }
    }

    pub(super) fn active_mode_and_version(&self) -> (&str, &str) {
        match &self.active {
            #[cfg(feature = "vm")]
            ActiveEngine::Vm(_) => ("live", toolchain::COMPILER),
            ActiveEngine::Backend(backend) => {
                (capability_label(backend.capability()), backend.version())
            }
        }
    }

    pub(super) fn open_and_restore(
        &mut self,
        name: &str,
        verb: &str,
        reuse_loaded: bool,
    ) -> Result<(ActiveEngine, String, Vec<String>), String> {
        if name == "vm" {
            #[cfg(feature = "vm")]
            {
                if let Some(err) = &self.vm_context_error {
                    return Err(err.clone());
                }
                let mut worker = spawn_vm_worker(
                    self.print_options,
                    self.max_value_bytes,
                    self.timeout,
                    self.project_context.clone(),
                );
                let report = restore_session(&mut worker, &self.log);
                worker.set_redef_mode(self.redef_mode);
                worker.sync_journal(self.log.clone());
                let summary = report.format_summary(&format!("{verb} vm"));
                return Ok((ActiveEngine::Vm(Box::new(worker)), summary, report.warnings));
            }
            #[cfg(not(feature = "vm"))]
            {
                return Err("this compiler was built without VM support".to_owned());
            }
        }
        let respawned = if reuse_loaded && self.active_name == name {
            match &self.active {
                ActiveEngine::Backend(backend) => backend.try_respawn_fresh(self.print_options),
                #[cfg(feature = "vm")]
                ActiveEngine::Vm(_) => None,
            }
        } else {
            None
        };
        let mut engine = match respawned {
            Some(res) => res?,
            None => (self.resolver)(name, self.print_options)?,
        };
        let cap = capability_label(engine.capability());
        engine.set_print_options(self.print_options);
        engine.set_max_value_bytes(self.max_value_bytes);
        engine.set_timeout(self.timeout);
        engine.set_replay_effects(self.replay_effects);
        let report = restore_session(engine.as_mut(), &self.log);
        let summary = report.format_summary(&format!("{verb} {name} ({cap})"));
        Ok((ActiveEngine::Backend(engine), summary, report.warnings))
    }

    fn preflight_crash_recovery(&mut self) -> Vec<String> {
        let cause = match &mut self.active {
            ActiveEngine::Backend(backend) => backend.check_crash(),
            #[cfg(feature = "vm")]
            ActiveEngine::Vm(_) => None,
        };
        let Some(cause) = cause else {
            return Vec::new();
        };
        self.recover_active_after_crash(&cause)
    }

    fn recover_active_after_crash(&mut self, cause: &str) -> Vec<String> {
        let name = self.active_name.clone();
        let _ = self.active_mut().shutdown();
        match self.open_and_restore(&name, "restarted", true) {
            Ok((fresh, summary, mut warnings)) => {
                self.active = fresh;
                self.sync_handles();
                let mut notices = Vec::with_capacity(1 + warnings.len());
                notices.push(format!("backend `{name}` crashed ({cause}); {summary}"));
                notices.append(&mut warnings);
                notices
            }
            Err(err) => vec![format!(
                "backend `{name}` crashed ({cause}); automatic restart failed: {err}"
            )],
        }
    }

    pub(super) fn run_tracked(
        &mut self,
        op: impl FnOnce(&mut dyn ReplEngine) -> EngineResponse,
    ) -> EngineResponse {
        self.combined_notices.clear();
        self.last_interrupt_note = None;

        let mut notices = self.preflight_crash_recovery();
        let response = op(self.active_mut());

        let (killed_after_grace, crash_cause) = match &mut self.active {
            ActiveEngine::Backend(backend) => {
                (backend.was_killed_after_grace(), backend.take_crash_cause())
            }
            #[cfg(feature = "vm")]
            ActiveEngine::Vm(_) => (false, None),
        };

        if killed_after_grace {
            let name = self.active_name.clone();
            let _ = self.active_mut().shutdown();
            match self.open_and_restore(&name, "restarted", true) {
                Ok((fresh, summary, mut warnings)) => {
                    self.active = fresh;
                    self.sync_handles();
                    self.last_interrupt_note = Some(format!(
                        "session runner terminated after grace period; {summary}"
                    ));
                    notices.append(&mut warnings);
                }
                Err(err) => {
                    self.last_interrupt_note = Some(format!(
                        "session runner terminated after grace period; restart failed: {err}"
                    ));
                }
            }
            self.combined_notices = notices;
            return response;
        }

        if let Some(cause) = crash_cause {
            let stdout = match response {
                EngineResponse::Error { stdout, .. }
                | EngineResponse::Output { stdout, .. }
                | EngineResponse::TypedError { stdout, .. }
                | EngineResponse::UnhandledEffect { stdout, .. }
                | EngineResponse::Interrupted { stdout } => stdout,
            };
            let rec = self.recover_active_after_crash(&cause);
            self.combined_notices = notices;
            return EngineResponse::Error {
                stdout,
                message: rec.join("\n"),
            };
        }

        notices.extend(self.active_ref().replay_notices().iter().cloned());
        self.combined_notices = notices;
        if matches!(response, EngineResponse::Output { .. })
            && let Some(committed) = self.active_mut().take_last_committed_phrase()
        {
            self.log.record(committed);
        }
        response
    }
}

#[cfg(feature = "vm")]
fn spawn_vm_worker(
    print_options: PrintOptions,
    max_value_bytes: usize,
    timeout: Option<Duration>,
    project_context: Option<ProjectContext>,
) -> VmWorker {
    let factory: Box<dyn Fn() -> VmReplEngine + Send + Sync> =
        Box::new(move || match project_context.clone() {
            Some(ctx) => VmReplEngine::with_project(print_options, ctx),
            None => VmReplEngine::with_print_options(print_options),
        });
    let mut worker = SessionWorker::new(factory, print_options, max_value_bytes);
    worker.set_timeout(timeout);
    worker
}
