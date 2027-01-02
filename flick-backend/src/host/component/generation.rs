//! The `check_target` and `generate` calls of a loaded component.

use std::sync::PoisonError;
use std::time::{Duration, Instant};
use std::{panic, thread};

use flick_wasmtime_host::describe_trap;
use wasmtime::Trap;

use super::{Budget, PreparedState, State, WasmBackend, bindings, convert};
use crate::{
    BuildRequest, BuildResult, CallTimings, CheckCall, Checked, Diagnostic, GenerateCall, Inputs,
};

/// A call's stack, as large as the main thread's: Wasm may use 4 MiB of it.
const CALL_STACK: usize = 8 << 20;

type WireRequest = bindings::flick::backend::types::BuildRequest;

/// A call that failed before it reached the guest.
fn failed(started: Instant, diagnostics: Vec<Diagnostic>) -> GenerateCall {
    GenerateCall {
        outcome: Err(diagnostics),
        took: started.elapsed(),
        parts: None,
    }
}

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
        match self.prepare_generation(request, inputs) {
            Ok(first) => self.generations(&convert::request(request), first, true, started),
            Err(diagnostics) => (failed(started, diagnostics), None),
        }
    }

    /// The target preflight beside the generation and its replay. Every call
    /// has its own store and the guest keeps no state between calls, so the
    /// driver lets the preflight's verdict gate a generation that ran at once.
    pub(super) fn check_and_generate_at_once(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
        replay: bool,
    ) -> Checked {
        let started = Instant::now();
        let check = match self.prepare_check(request, inputs) {
            Ok(check) => check,
            Err(diagnostics) => {
                return Checked {
                    check: CheckCall {
                        outcome: Err(diagnostics),
                        took: started.elapsed(),
                        parts: None,
                    },
                    generated: None,
                    generation: Duration::ZERO,
                };
            }
        };
        let generation_started = Instant::now();
        let first = self.prepare_generation(request, inputs);
        let wire = convert::request(request);
        let check_prepared = started
            .elapsed()
            .saturating_sub(generation_started.elapsed());
        let (check, generated, generation) = thread::scope(|scope| {
            let check = thread::Builder::new()
                .stack_size(CALL_STACK)
                .spawn_scoped(scope, || {
                    self.run_check(&wire, check, check_prepared, started)
                })
                .expect("a thread for the target preflight");
            let generated = match first {
                Ok(first) => self.generations(&wire, first, replay, generation_started),
                Err(diagnostics) => (failed(generation_started, diagnostics), None),
            };
            let generation = generation_started.elapsed();
            let check = (check.join()).unwrap_or_else(|panic| panic::resume_unwind(panic));
            (check, generated, generation)
        });
        Checked {
            check,
            generated: Some(generated),
            generation,
        }
    }

    /// The store state of one `check_target` of `request`.
    pub(super) fn prepare_check(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
    ) -> Result<PreparedState, Vec<Diagnostic>> {
        if request.backend != self.pin {
            return Err(self.failure(
                "preflight",
                "request backend pin differs from the loaded component",
            ));
        }
        let prepared = State::prepare(request, inputs, self.budget, &self.cancellation)
            .map_err(|e| self.failure("preflight", &e))?;
        self.cancellation
            .check()
            .map_err(|e| self.failure("preflight", &e))?;
        Ok(prepared)
    }

    /// The `check_target` call of a prepared state, timed from `started`.
    pub(super) fn run_check(
        &self,
        request: &WireRequest,
        prepared: PreparedState,
        prepare: Duration,
        started: Instant,
    ) -> CheckCall {
        let mut timed = CallTimings {
            prepare,
            input_digests: prepared.input_digests,
            request_size_checks: prepared.request_size_checks,
            ..CallTimings::default()
        };
        let outcome = self.image.call_timed(
            prepared.state,
            self.budget,
            &self.cancellation,
            |i, store| i.call_check_target(store, request),
            describe_trap,
            &mut timed,
        );
        CheckCall {
            outcome: match outcome {
                Ok(Ok(support)) => Ok(convert::support(support)),
                Ok(Err(diagnostics)) => Err(convert::diagnostics(diagnostics)),
                Err(error) => Err(self.failure("preflight", &error)),
            },
            took: started.elapsed(),
            parts: Some(timed),
        }
    }

    /// The first generation of a prepared state, and with `replay` the
    /// replay beside it on a state that borrows the first one's verified
    /// inputs, timed from `started`.
    fn generations(
        &self,
        wire: &WireRequest,
        first: PreparedState,
        replay: bool,
        started: Instant,
    ) -> (GenerateCall, Option<GenerateCall>) {
        let call = |state, prepare, input_digests, request_size_checks| {
            let mut parts = CallTimings {
                prepare,
                input_digests,
                request_size_checks,
                ..CallTimings::default()
            };
            let outcome = self.call_generation(wire, state, &mut parts);
            GenerateCall {
                outcome,
                took: started.elapsed(),
                parts: Some(parts),
            }
        };
        let prepared = started.elapsed();
        if !replay {
            let first = call(
                first.state,
                prepared,
                first.input_digests,
                first.request_size_checks,
            );
            (self
                .last_call
                .lock()
                .unwrap_or_else(PoisonError::into_inner))
            .clone_from(&first.parts);
            return (first, None);
        }
        // the replay is not timed, so it also proves that timing changes nothing
        let mut shared_inputs = first.state.inputs.clone();
        shared_inputs.timed = false;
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
                Err(diagnostics) => failed(started, diagnostics),
            };
            (first.join(), replay)
        });
        let first = first.unwrap_or_else(|panic| panic::resume_unwind(panic));
        (self
            .last_call
            .lock()
            .unwrap_or_else(PoisonError::into_inner))
        .clone_from(&replay.parts);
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
