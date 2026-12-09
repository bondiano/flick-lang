//! Constructors for [`BackendReplEngine`].

use std::collections::BTreeSet;
use std::env;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use flick_backend::session::protocol::PROTOCOL_VERSION;
use flick_backend::session::{BackendSession, SessionCapability, SessionConfig, open_session};
use flick_backend::{BackendPin, Environment, OptionValue, Profile};
use flick_core::repl::PrintOptions;

use super::backend_engine::BackendReplEngine;
use super::backend_prepare::session_for_backend;
use super::backend_replay::ReplayState;
use super::backend_session::{SessionRunner, TempSessionDir};
use super::backend_types::capability_label;
use super::compare::history::CompareHistory;
use super::output::DEFAULT_MAX_VALUE_BYTES;
use crate::sources::FsHost;

impl BackendReplEngine {
    #[cfg(test)]
    pub fn open(
        name: impl Into<String>,
        backend: Arc<dyn BackendSession + Send + Sync>,
        pin: BackendPin,
        environment: Environment,
        options: Vec<OptionValue>,
        print_options: PrintOptions,
        interrupt_grace: Duration,
    ) -> Result<Self, String> {
        Self::open_with_project(
            name,
            backend,
            pin,
            environment,
            options,
            print_options,
            interrupt_grace,
            None,
        )
    }

    #[allow(clippy::too_many_arguments)]
    #[cfg_attr(not(feature = "wasm-backends"), allow(dead_code))]
    pub fn open_with_project(
        name: impl Into<String>,
        backend: Arc<dyn BackendSession + Send + Sync>,
        pin: BackendPin,
        environment: Environment,
        options: Vec<OptionValue>,
        print_options: PrintOptions,
        interrupt_grace: Duration,
        project_root: Option<&Path>,
    ) -> Result<Self, String> {
        let name = name.into();
        let config = SessionConfig {
            backend: pin.clone(),
            environment: environment.clone(),
            tags: Vec::new(),
            profile: Profile::Debug,
            options: options.clone(),
            toolchains: Vec::new(),
            runtime_dependencies: Vec::new(),
            protocol_version: PROTOCOL_VERSION,
        };
        let (capability, plan) = open_session(&*backend, &config).map_err(|e| e.to_string())?;
        let session_dir = TempSessionDir::create(&name)?;
        session_dir.write_artifacts(&plan.bootstrap)?;
        let runner = SessionRunner::spawn(
            &plan,
            capability_label(capability),
            session_dir.path(),
            project_root,
            PROTOCOL_VERSION,
            interrupt_grace,
        )?;
        Ok(Self::from_parts(
            name,
            backend,
            pin,
            capability,
            environment,
            options,
            print_options,
            interrupt_grace,
            project_root.map(Path::to_path_buf),
            true,
            session_dir,
            runner,
        ))
    }

    #[cfg(test)]
    #[allow(clippy::too_many_arguments)]
    pub fn open_with_runner(
        name: impl Into<String>,
        backend: Arc<dyn BackendSession + Send + Sync>,
        pin: BackendPin,
        environment: Environment,
        options: Vec<OptionValue>,
        print_options: PrintOptions,
        session_dir: TempSessionDir,
        runner: SessionRunner,
    ) -> Result<Self, String> {
        let capability = backend.session_capability();
        if capability == SessionCapability::None {
            return Err(format!(
                "backend `{}` does not support interactive REPL sessions (session capability: none)",
                pin.identity.id
            ));
        }
        Ok(Self::from_parts(
            name.into(),
            backend,
            pin,
            capability,
            environment,
            options,
            print_options,
            super::backend_session::DEFAULT_INTERRUPT_GRACE,
            None,
            false,
            session_dir,
            runner,
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn from_parts(
        name: String,
        backend: Arc<dyn BackendSession + Send + Sync>,
        pin: BackendPin,
        capability: SessionCapability,
        environment: Environment,
        options: Vec<OptionValue>,
        print_options: PrintOptions,
        interrupt_grace: Duration,
        project_root: Option<PathBuf>,
        can_respawn: bool,
        session_dir: TempSessionDir,
        runner: SessionRunner,
    ) -> Self {
        let mut session = session_for_backend(&backend.describe(), environment.clone(), &options);
        // phrases see the graph of a run without a manifest, `std` with its
        // prelude, as the VM session's do outside a project
        if let Some(dir) = project_root.clone().or_else(|| env::current_dir().ok()) {
            session.attach_host(Arc::new(FsHost::without_backends_in(dir)));
        }
        Self {
            name,
            backend,
            pin,
            capability,
            environment,
            options,
            interrupt_grace,
            project_root,
            can_respawn,
            session: Arc::new(Mutex::new(session)),
            print_options,
            max_value_bytes: DEFAULT_MAX_VALUE_BYTES,
            prior_phrases: Vec::new(),
            emitted_builtins: BTreeSet::new(),
            replay: ReplayState::default(),
            chunk_seq: 0,
            session_dir,
            runner: Some(runner),
            verify_determinism: true,
            last_interrupt_finalized: None,
            last_killed_after_grace: false,
            last_elapsed_ms: None,
            last_timing: None,
            last_replay_notices: Vec::new(),
            compare_history: CompareHistory::default(),
            last_printable: None,
            ping_seq: 0,
            last_crash_cause: None,
            last_committed: None,
            last_diagnostics: Vec::new(),
            suppressing_show: false,
        }
    }

    pub fn version(&self) -> &str {
        &self.pin.identity.version
    }

    /// Spawns a fresh runner process reusing the already-loaded backend component
    /// (avoiding WASM recompilation during `:restart`, crash recovery, and Ctrl-C).
    pub fn try_respawn_fresh(
        &self,
        print_options: PrintOptions,
    ) -> Option<Result<Box<Self>, String>> {
        if !self.can_respawn {
            return None;
        }
        Some(
            Self::open_with_project(
                &self.name,
                Arc::clone(&self.backend),
                self.pin.clone(),
                self.environment.clone(),
                self.options.clone(),
                print_options,
                self.interrupt_grace,
                self.project_root.as_deref(),
            )
            .map(Box::new),
        )
    }

    pub fn was_killed_after_grace(&self) -> bool {
        self.last_killed_after_grace
    }

    pub fn take_crash_cause(&mut self) -> Option<String> {
        self.last_crash_cause.take()
    }

    #[cfg(test)]
    pub fn child_pid(&self) -> Option<u32> {
        self.runner.as_ref().and_then(SessionRunner::child_pid)
    }

    /// Probes the runner child (exit status, closed pipe, heartbeat ping) and
    /// returns the crash cause when the runner is dead or unresponsive.
    pub fn check_crash(&mut self) -> Option<String> {
        let Some(runner) = self.runner.as_mut() else {
            return Some(
                self.last_crash_cause
                    .take()
                    .unwrap_or_else(|| "session runner process is no longer running".to_owned()),
            );
        };
        self.ping_seq = self.ping_seq.saturating_add(1);
        let seq = self.ping_seq;
        match runner.check_health(seq) {
            Ok(()) => None,
            Err(cause) => {
                self.last_crash_cause = None;
                Some(cause)
            }
        }
    }

    pub(super) fn record_runner_crash_if_dead(&mut self, fallback: &str) {
        if self.runner.as_ref().is_none_or(|r| !r.is_alive()) {
            let cause = self
                .runner
                .as_ref()
                .and_then(|r| r.death_cause())
                .map_or_else(|| fallback.to_owned(), str::to_owned);
            self.last_crash_cause = Some(cause);
        }
    }
}
