use std::num::NonZeroU64;
use std::sync::{Arc, Mutex, PoisonError};
use std::time::Instant;

use flick_wasmtime_host::{
    Cancellation, MemoryLimits, describe_trap, memory_limits, verify_sha256_pin,
};
use wasmtime::{Engine, Error, Store};

use super::command as commands;
use super::session as host_session;
use crate::command;
use crate::request::validate_size;
use crate::session::{
    BackendSession, PhraseOutput, PhraseRequest, SessionCapability, SessionConfig, SessionPlan,
};
use crate::{
    Backend, BackendPin, BuildRequest, BuildResult, CallTimings, DeclaredInputs, Descriptor,
    Diagnostic, GenerateCall, Inputs, Limits, OptionValue, Packages, ProjectFile, Severity,
    TargetSupport,
};

#[allow(clippy::all, clippy::pedantic)]
pub mod bindings {
    wasmtime::component::bindgen!({ world: "backend", path: "wit", imports: { default: trappable } });
}

crate::wit_conversions!(bindings::flick::backend::types);

mod generation;
mod image;

use image::Image;

/// Limits are supplied by the host/project, never by the component.
#[derive(Clone, Copy, Debug)]
pub struct Budget {
    pub fuel: u64,
    pub memory: usize,
    pub output: usize,
    pub inputs: usize,
    pub input_calls: usize,
}

impl Default for Budget {
    fn default() -> Self {
        Self {
            // a whole-program emitter, as Go's, spends billions on a large module
            fuel: 10_000_000_000,
            // fits the inputs and output it may move
            memory: 256 << 20,
            output: 128 << 20,
            inputs: 256 << 20,
            input_calls: 100_000,
        }
    }
}

pub(super) struct State {
    pub(super) inputs: DeclaredInputs,
    remaining: u64,
    calls: usize,
    pub(super) violation: Option<String>,
    pub(super) limits: MemoryLimits,
}

pub(super) struct PreparedState {
    pub(super) state: State,
    pub(super) input_digests: usize,
    pub(super) request_size_checks: usize,
}

impl State {
    pub(super) fn from_verified(inputs: DeclaredInputs, budget: Budget) -> Self {
        Self {
            inputs,
            remaining: u64::try_from(budget.inputs).unwrap_or(u64::MAX),
            calls: budget.input_calls,
            violation: None,
            limits: memory_limits(budget.memory),
        }
    }

    pub(super) fn empty(budget: Budget, cancellation: &Cancellation) -> Result<Self, String> {
        cancellation.check()?;
        Ok(Self::from_verified(DeclaredInputs::empty(), budget))
    }

    pub(super) fn prepare(
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
        budget: Budget,
        cancellation: &Cancellation,
    ) -> Result<PreparedState, String> {
        cancellation.check()?;
        let manifest = request.inputs.as_slice();
        let limit = u64::try_from(budget.inputs).unwrap_or(u64::MAX);
        if let Some(declared) = inputs.declared()
            && declared.matches_manifest(manifest)
        {
            if declared.total_bytes() > limit || request.program.len() > budget.inputs {
                return Err("component input exceeds its host limit".into());
            }
            let request_size_checks = if let Some(bytes) = declared.verified_request_bytes(request)
            {
                if bytes > budget.inputs {
                    return Err("backend request exceeds its total input limit".into());
                }
                0
            } else {
                let sized = validate_size(
                    request,
                    Limits {
                        request_bytes: budget.inputs,
                        ..Limits::default()
                    },
                );
                cancellation.check()?;
                sized?;
                1
            };
            cancellation.check()?;
            return Ok(PreparedState {
                state: Self::from_verified(declared.clone(), budget),
                input_digests: 0,
                request_size_checks,
            });
        }
        if manifest
            .iter()
            .try_fold(0_u64, |n, input| n.checked_add(input.size))
            .is_none_or(|n| n > limit)
            || request.program.len() > budget.inputs
        {
            return Err("component input exceeds its host limit".into());
        }
        let sized = validate_size(
            request,
            Limits {
                request_bytes: budget.inputs,
                ..Limits::default()
            },
        );
        cancellation.check()?;
        sized?;
        let contents = DeclaredInputs::new(manifest, |id| {
            if cancellation.is_cancelled() {
                return None;
            }
            let bytes = inputs.read(id).ok();
            if cancellation.is_cancelled() {
                None
            } else {
                bytes
            }
        });
        cancellation.check()?;
        let contents = contents?;
        cancellation.check()?;
        Ok(PreparedState {
            input_digests: contents.digests(),
            request_size_checks: 1,
            state: Self::from_verified(contents, budget),
        })
    }
}

impl bindings::flick::backend::types::Host for State {}
impl bindings::flick::command::types::Host for State {}

impl bindings::flick::backend::inputs::Host for State {
    fn read(
        &mut self,
        id: String,
    ) -> wasmtime::Result<Result<Vec<u8>, bindings::flick::backend::types::InputError>> {
        let Some(calls) = self.calls.checked_sub(1) else {
            self.violation = Some("exceeded its side-input call limit".into());
            return Err(Error::msg("side-input call limit"));
        };
        self.calls = calls;
        let Some(size) = self.inputs.size_of(&id) else {
            self.violation = Some(format!("read an undeclared side input `{id}`"));
            return Err(Error::msg("undeclared side input"));
        };
        let Some(remaining) = self.remaining.checked_sub(size) else {
            self.violation = Some("exceeded its side-input transfer limit".into());
            return Err(Error::msg("side-input transfer limit"));
        };
        self.remaining = remaining;
        Ok(self.inputs.read(&id).map_err(convert::input_error))
    }
}

/// A pinned component, compiled by content hash. Calls always instantiate
/// a fresh store and instance; only immutable compiled code is retained.
pub struct WasmBackend {
    pin: BackendPin,
    descriptor: Descriptor,
    image: Arc<Image>,
    budget: Budget,
    generation_fuel: u64,
    cancellation: Cancellation,
    /// Where the last `check_target` or `generate` spent its time.
    last_call: Mutex<Option<CallTimings>>,
}

impl WasmBackend {
    pub fn load(
        engine: &Engine,
        pin: BackendPin,
        bytes: &[u8],
        budget: Budget,
    ) -> Result<Self, String> {
        Self::load_with_cancellation(engine, pin, bytes, budget, Cancellation::new(engine))
    }

    pub fn load_with_cancellation(
        engine: &Engine,
        pin: BackendPin,
        bytes: &[u8],
        budget: Budget,
        cancellation: Cancellation,
    ) -> Result<Self, String> {
        if cancellation.is_cancelled() {
            return Err("component call cancelled".into());
        }
        verify_sha256_pin(bytes, &pin.sha256)
            .map_err(|_| "backend component digest does not match its project pin".to_owned())?;
        let image = Image::load(engine, &pin.sha256, bytes)?;
        let state = State::empty(budget, &cancellation)?;
        let descriptor =
            convert::descriptor(image.call(state, budget, &cancellation, |i, store| {
                i.call_describe(store)
            })?);
        if descriptor.identity != pin.identity {
            return Err("backend descriptor does not match its pinned id and version".into());
        }
        crate::validate_options(&descriptor)?;
        Ok(Self {
            pin,
            descriptor,
            image,
            budget,
            generation_fuel: budget.fuel,
            cancellation,
            last_call: Mutex::new(None),
        })
    }

    pub fn cancellation(&self) -> Cancellation {
        self.cancellation.clone()
    }

    /// Share the verified image without changing the backend cached by pin.
    /// Only `generate` and its determinism replay use the new fuel limit.
    #[must_use]
    pub fn with_generation_fuel(&self, fuel: NonZeroU64) -> Self {
        Self {
            pin: self.pin.clone(),
            descriptor: self.descriptor.clone(),
            image: Arc::clone(&self.image),
            budget: self.budget,
            generation_fuel: fuel.get(),
            cancellation: self.cancellation.clone(),
            last_call: Mutex::new(None),
        }
    }

    /// Project templates the component provides, surfacing component errors.
    pub fn try_templates(&self) -> Result<Vec<command::TemplateDescriptor>, String> {
        self.command_call(&self.cancellation, |i, store| {
            i.flick_command_command().call_templates(store)
        })
        .map(commands::template_descriptors)
    }

    /// The project files the component reads to report its packages,
    /// surfacing a failed call (a trap, an exhausted budget or a
    /// cancellation) rather than an empty answer.
    pub fn try_package_files(&self) -> Result<Vec<String>, String> {
        self.command_call(&self.cancellation, |i, store| i.call_package_files(store))
    }

    /// The backend's packages, surfacing a failed call (a trap, an exhausted
    /// budget or a cancellation) rather than an answer with its diagnostic.
    pub fn try_packages(
        &self,
        files: &[ProjectFile],
        dependencies: &[command::Dependency],
        options: &[OptionValue],
    ) -> Result<Packages, String> {
        let (wire, options) = (convert::files(files), convert::options(options));
        let dependencies: Vec<_> = dependencies.iter().map(commands::dependency_wire).collect();
        self.command_call(&self.cancellation, |i, store| {
            i.call_packages(store, &wire, &dependencies, &options)
        })
        .map(convert::packages)
    }

    /// One request of a session, which `cancel` alone can stop.
    pub fn handle_cancellable(
        &self,
        state: &[u8],
        request: &[u8],
        answers: &[command::Answer],
        cancel: &Cancellation,
    ) -> Result<command::Handled, String> {
        let answers: Vec<_> = answers.iter().map(commands::answer_wire).collect();
        match self.command_call(cancel, |i, store| {
            i.flick_command_command()
                .call_handle(store, state, request, &answers)
        }) {
            Ok(Ok(handled)) => Ok(commands::handled(handled)),
            Ok(Err(error)) | Err(error) => Err(error),
        }
    }

    fn command_call<T: Send>(
        &self,
        cancel: &Cancellation,
        call: impl FnOnce(&bindings::Backend, &mut Store<State>) -> wasmtime::Result<T> + Send,
    ) -> Result<T, String> {
        let state = State::empty(self.budget, cancel)?;
        self.image.call(state, self.budget, cancel, call)
    }

    fn command_failure(&self, name: &str, error: &str) -> Vec<command::Diagnostic> {
        let message = format!(
            "backend {}@{}#{} command `{name}`: {error}",
            self.pin.identity.id, self.pin.identity.version, self.pin.sha256
        );
        vec![command::Diagnostic::error("P013", message)]
    }

    fn failure(&self, phase: &str, error: &str) -> Vec<Diagnostic> {
        vec![Diagnostic {
            code: "P013".into(),
            severity: Severity::Error,
            message: format!(
                "backend {}@{}#{} {phase}: {error}",
                self.pin.identity.id, self.pin.identity.version, self.pin.sha256
            ),
            span: None,
            notes: vec![],
        }]
    }
}

impl Backend for WasmBackend {
    fn loaded_pin(&self) -> Option<&BackendPin> {
        Some(&self.pin)
    }

    fn last_call_timings(&self) -> Option<CallTimings> {
        *self
            .last_call
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
    }

    fn check_cancelled(&self) -> Result<(), Vec<Diagnostic>> {
        self.cancellation
            .check()
            .map_err(|error| self.failure("preflight", &error))
    }

    fn describe(&self) -> Descriptor {
        self.descriptor.clone()
    }

    fn package_files(&self) -> Vec<String> {
        self.try_package_files().unwrap_or_default()
    }

    fn packages(
        &self,
        files: &[ProjectFile],
        dependencies: &[command::Dependency],
        options: &[OptionValue],
    ) -> Packages {
        match self.try_packages(files, dependencies, options) {
            Ok(packages) => packages,
            Err(error) => Packages {
                name: None,
                version: None,
                declared: Vec::new(),
                sources: Vec::new(),
                runtime: Vec::new(),
                inputs: Vec::new(),
                diagnostics: self.failure("packages", &error),
                needs: Vec::new(),
            },
        }
    }

    fn commands(&self) -> Vec<command::Descriptor> {
        self.command_call(&self.cancellation, |i, store| {
            i.flick_command_command().call_describe(store)
        })
        .map_or_default(commands::descriptors)
    }

    fn run(
        &self,
        invocation: &command::Invocation,
    ) -> Result<command::Plan, Vec<command::Diagnostic>> {
        let wire = commands::invocation(invocation);
        match self.command_call(&self.cancellation, |i, store| {
            i.flick_command_command().call_run(store, &wire)
        }) {
            Ok(Ok(plan)) => Ok(commands::plan(plan)),
            Ok(Err(diagnostics)) => Err(commands::diagnostics(diagnostics)),
            Err(error) => Err(self.command_failure(&invocation.name, &error)),
        }
    }

    fn resume(
        &self,
        state: Vec<u8>,
        outputs: Vec<command::File>,
        answers: Vec<command::Answer>,
    ) -> Result<command::Plan, Vec<command::Diagnostic>> {
        let wire: Vec<_> = outputs.iter().map(commands::file_wire).collect();
        let answers: Vec<_> = answers.iter().map(commands::answer_wire).collect();
        match self.command_call(&self.cancellation, |i, store| {
            i.flick_command_command()
                .call_resume(store, &state, &wire, &answers)
        }) {
            Ok(Ok(plan)) => Ok(commands::plan(plan)),
            Ok(Err(diagnostics)) => Err(commands::diagnostics(diagnostics)),
            Err(error) => Err(self.command_failure("resume", &error)),
        }
    }

    fn open(
        &self,
        invocation: &command::Invocation,
    ) -> Result<command::Opened, Vec<command::Diagnostic>> {
        let wire = commands::invocation(invocation);
        match self.command_call(&self.cancellation, |i, store| {
            i.flick_command_command().call_open(store, &wire)
        }) {
            Ok(Ok(opened)) => Ok(commands::opened(opened)),
            Ok(Err(diagnostics)) => Err(commands::diagnostics(diagnostics)),
            Err(error) => Err(self.command_failure(&invocation.name, &error)),
        }
    }

    fn handle(
        &self,
        state: Vec<u8>,
        request: Vec<u8>,
        answers: Vec<command::Answer>,
    ) -> Result<command::Handled, String> {
        self.handle_cancellable(&state, &request, &answers, &self.cancellation)
    }

    fn close(&self, state: Vec<u8>) -> command::Plan {
        match self.command_call(&self.cancellation, |i, store| {
            i.flick_command_command().call_close(store, &state)
        }) {
            Ok(plan) => commands::plan(plan),
            Err(error) => {
                let mut plan = command::Plan::empty();
                plan.diagnostics = self.command_failure("close", &error);
                plan
            }
        }
    }

    fn templates(&self) -> Vec<command::TemplateDescriptor> {
        self.try_templates().unwrap_or_default()
    }

    fn scaffold(
        &self,
        request: &command::TemplateRequest,
    ) -> Result<command::Plan, Vec<command::Diagnostic>> {
        let wire = commands::template_request(request);
        match self.command_call(&self.cancellation, |i, store| {
            i.flick_command_command().call_scaffold(store, &wire)
        }) {
            Ok(Ok(plan)) => Ok(commands::plan(plan)),
            Ok(Err(diagnostics)) => Err(commands::diagnostics(diagnostics)),
            Err(error) => {
                Err(self.command_failure(&format!("scaffold {}", request.template), &error))
            }
        }
    }

    fn check_target(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
    ) -> Result<TargetSupport, Vec<Diagnostic>> {
        if request.backend != self.pin {
            return Err(self.failure(
                "preflight",
                "request backend pin differs from the loaded component",
            ));
        }
        let started = Instant::now();
        let prepared = State::prepare(request, inputs, self.budget, &self.cancellation)
            .map_err(|e| self.failure("preflight", &e))?;
        self.cancellation
            .check()
            .map_err(|e| self.failure("preflight", &e))?;
        let request = convert::request(request);
        let mut timed = CallTimings {
            prepare: started.elapsed(),
            input_digests: prepared.input_digests,
            request_size_checks: prepared.request_size_checks,
            ..CallTimings::default()
        };
        let outcome = self.image.call_timed(
            prepared.state,
            self.budget,
            &self.cancellation,
            |i, store| i.call_check_target(store, &request),
            describe_trap,
            &mut timed,
        );
        *self
            .last_call
            .lock()
            .unwrap_or_else(PoisonError::into_inner) = Some(timed);
        match outcome {
            Ok(Ok(support)) => Ok(convert::support(support)),
            Ok(Err(diagnostics)) => Err(convert::diagnostics(diagnostics)),
            Err(error) => Err(self.failure("preflight", &error)),
        }
    }

    fn generate(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
    ) -> Result<BuildResult, Vec<Diagnostic>> {
        let started = Instant::now();
        let prepared = self.prepare_generation(request, inputs)?;
        let request = convert::request(request);
        let mut timed = CallTimings {
            prepare: started.elapsed(),
            input_digests: prepared.input_digests,
            request_size_checks: prepared.request_size_checks,
            ..CallTimings::default()
        };
        let outcome = self.call_generation(&request, prepared.state, &mut timed);
        *self
            .last_call
            .lock()
            .unwrap_or_else(PoisonError::into_inner) = Some(timed);
        outcome
    }

    fn generate_twice(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
    ) -> (GenerateCall, Option<GenerateCall>) {
        self.generate_at_once(request, inputs)
    }
}

impl BackendSession for WasmBackend {
    fn session_capability(&self) -> SessionCapability {
        host_session::call_capability(
            &self.image.component,
            self.image.session_linker.as_ref(),
            self.budget,
            &self.cancellation,
        )
    }

    fn session_open(&self, config: &SessionConfig) -> Result<SessionPlan, Vec<Diagnostic>> {
        host_session::call_open(
            &self.image.component,
            self.image.session_linker.as_ref(),
            &self.pin,
            self.budget,
            &self.cancellation,
            config,
        )
    }

    fn session_emit_phrase(
        &self,
        request: &PhraseRequest,
    ) -> Result<PhraseOutput, Vec<Diagnostic>> {
        host_session::call_emit_phrase(
            &self.image.component,
            self.image.session_linker.as_ref(),
            &self.pin,
            self.budget,
            &self.cancellation,
            request,
        )
    }
}
