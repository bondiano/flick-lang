//! The `generate` calls of a loaded component.

use std::sync::PoisonError;
use std::time::Instant;
use std::{panic, thread};

use flick_wasmtime_host::describe_trap;
use wasmtime::Trap;

use super::{Budget, PreparedState, State, WasmBackend, bindings, convert};
use crate::{BuildRequest, BuildResult, CallTimings, Diagnostic, GenerateCall, Inputs};

/// A call's stack, as large as the main thread's: Wasm may use 4 MiB of it.
const CALL_STACK: usize = 8 << 20;

impl WasmBackend {
    /// `generate` twice for the determinism replay. Both calls share one
    /// verified input snapshot while keeping independent stores and per-call
    /// read/transfer limits, and a cancellation stops both.
    pub(super) fn generate_at_once(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
    ) -> (GenerateCall, Option<GenerateCall>) {
        let started = Instant::now();
        let failed = |diagnostics| GenerateCall {
            outcome: Err(diagnostics),
            took: started.elapsed(),
            parts: None,
        };
        let first = match self.prepare_generation(request, inputs) {
            Ok(prepared) => prepared,
            Err(diagnostics) => return (failed(diagnostics), None),
        };
        let shared_inputs = first.state.inputs.clone();
        let wire = convert::request(request);
        let call = |state, prepare, input_digests, request_size_checks| {
            let mut parts = CallTimings {
                prepare,
                input_digests,
                request_size_checks,
                ..CallTimings::default()
            };
            let outcome = self.call_generation(&wire, state, &mut parts);
            GenerateCall {
                outcome,
                took: started.elapsed(),
                parts: Some(parts),
            }
        };
        let prepared = started.elapsed();
        let (first, replay) = thread::scope(|scope| {
            let first = thread::Builder::new()
                .stack_size(CALL_STACK)
                .spawn_scoped(scope, || {
                    call(
                        first.state,
                        prepared,
                        first.input_digests,
                        first.request_size_checks,
                    )
                })
                .expect("a thread for the first generation");
            let replay_started = Instant::now();
            let replay = match self
                .cancellation
                .check()
                .map_err(|e| self.failure("generation", &e))
            {
                Ok(()) => {
                    let state = State::from_verified(shared_inputs, self.budget);
                    call(state, replay_started.elapsed(), 0, 0)
                }
                Err(diagnostics) => failed(diagnostics),
            };
            (first.join(), replay)
        });
        let first = first.unwrap_or_else(|panic| panic::resume_unwind(panic));
        *self
            .last_call
            .lock()
            .unwrap_or_else(PoisonError::into_inner) = replay.parts;
        (first, Some(replay))
    }

    /// The store state of one `generate` of `request`, borrowing `inputs` when
    /// it is already a verified snapshot matching `request.inputs`.
    pub(super) fn prepare_generation(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
    ) -> Result<PreparedState, Vec<Diagnostic>> {
        if request.backend != self.pin {
            return Err(self.failure(
                "generation",
                "request backend pin differs from the loaded component",
            ));
        }
        let prepared = State::prepare(request, inputs, self.budget, &self.cancellation)
            .map_err(|e| self.failure("generation", &e))?;
        self.cancellation
            .check()
            .map_err(|e| self.failure("generation", &e))?;
        Ok(prepared)
    }

    pub(super) fn call_generation(
        &self,
        request: &bindings::flick::backend::types::BuildRequest,
        state: State,
        timed: &mut CallTimings,
    ) -> Result<BuildResult, Vec<Diagnostic>> {
        let fuel = self.generation_fuel;
        let outcome = self.image.call_timed(
            state,
            Budget { fuel, ..self.budget },
            &self.cancellation,
            |i, store| i.call_generate(store, request),
            |error| {
                let reason = describe_trap(error);
                if matches!(error.downcast_ref::<Trap>(), Some(Trap::OutOfFuel)) {
                    format!(
                        "{reason} (limit {fuel}). Increase `build.backend-fuel` or pass `--backend-fuel`."
                    )
                } else {
                    reason
                }
            },
            timed,
        );
        match outcome {
            Ok(Ok(result)) => Ok(convert::result(result)),
            Ok(Err(diagnostics)) => Err(convert::diagnostics(diagnostics)),
            Err(error) => Err(self.failure("generation", &error)),
        }
    }
}
