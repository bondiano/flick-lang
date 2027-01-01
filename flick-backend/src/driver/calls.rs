//! The timed calls of a backend: its target preflight and its generations.

use std::time::{Duration, Instant};

use crate::spans::SpanReport;
use crate::{Backend, BuildRequest, BuildResult, Diagnostic, Inputs, TargetSupport};

/// One `generate` call made for [`Backend::generate_twice`].
pub struct GenerateCall {
    pub outcome: Result<BuildResult, Vec<Diagnostic>>,
    /// From the start of the request's preparation to the call's return.
    pub took: Duration,
    /// Its parts, from a host that measures its calls.
    pub parts: Option<CallTimings>,
}

impl GenerateCall {
    /// One `generate` of `backend`, timed.
    pub fn run(
        backend: &(impl Backend + ?Sized),
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
    ) -> Self {
        let started = Instant::now();
        let outcome = backend.generate(request, inputs);
        Self {
            outcome,
            took: started.elapsed(),
            parts: backend.last_call_timings(),
        }
    }
}

/// One `check_target` call made for [`Backend::check_and_generate`].
pub struct CheckCall {
    pub outcome: Result<TargetSupport, Vec<Diagnostic>>,
    /// From the start of the request's preparation to the call's return.
    pub took: Duration,
    /// Its parts, from a host that measures its calls.
    pub parts: Option<CallTimings>,
}

impl CheckCall {
    /// One `check_target` of `backend`, timed.
    pub fn run(
        backend: &(impl Backend + ?Sized),
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
    ) -> Self {
        let started = Instant::now();
        let outcome = backend.check_target(request, inputs);
        Self {
            outcome,
            took: started.elapsed(),
            parts: backend.last_call_timings(),
        }
    }
}

/// The target preflight of a request and its generation, the replay
/// included when one was asked for.
pub struct Checked {
    pub check: CheckCall,
    /// `None` when the host generated nothing, which it may skip once the
    /// preflight has failed.
    pub generated: Option<(GenerateCall, Option<GenerateCall>)>,
    /// From the start of the generation's preparation to its last call's return.
    pub generation: Duration,
}

impl Checked {
    /// The preflight of `backend`, then, when it passes, its generation: once,
    /// or twice when `replay`.
    pub fn in_turn(
        backend: &(impl Backend + ?Sized),
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
        replay: bool,
    ) -> Self {
        let check = CheckCall::run(backend, request, inputs);
        let started = Instant::now();
        let generated = check.outcome.is_ok().then(|| {
            if replay {
                backend.generate_twice(request, inputs)
            } else {
                (GenerateCall::run(backend, request, inputs), None)
            }
        });
        Self {
            check,
            generated,
            generation: started.elapsed(),
        }
    }
}

/// Where one `check_target` or `generate` of a host that measures its calls
/// spent its time ([`Backend::last_call_timings`]).
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct CallTimings {
    /// Preparing the call's state and converting the request.
    pub prepare: Duration,
    /// A fresh store and instance of the component.
    pub instantiate: Duration,
    /// The guest's own work, from the call to its return.
    pub guest: Duration,
    /// How long the guest's thread ran for it, where the system says so: less
    /// than `guest` when the thread had to wait for a processor.
    pub cpu: Option<Duration>,
    /// The phases the guest told of, in a call that is timed.
    pub spans: Option<SpanReport>,
    /// Declared inputs hashed by SHA-256 during this call's preparation
    /// (`0` when borrowing a verified snapshot).
    pub input_digests: usize,
    /// Request CBOR size checks performed during this call's preparation
    /// (`0` when the driver already checked the request size).
    pub request_size_checks: usize,
}

/// The calls of one operation of the guest in one generation, together.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OperationCalls {
    pub operation: &'static str,
    pub calls: u64,
    /// The sum of [`CallTimings::guest`], also of calls that ran at once.
    pub guest: Duration,
    /// `None` when the system does not say it of one call.
    pub cpu: Option<Duration>,
    /// The phases of the calls that were listened to.
    pub spans: SpanReport,
}

impl OperationCalls {
    #[must_use]
    pub fn new(operation: &'static str) -> Self {
        Self {
            operation,
            calls: 0,
            guest: Duration::ZERO,
            cpu: Some(Duration::ZERO),
            spans: SpanReport::default(),
        }
    }

    pub fn add(&mut self, call: CallTimings) {
        self.calls += 1;
        self.guest += call.guest;
        self.cpu = (self.cpu.zip(call.cpu)).map(|(all, one)| all + one);
        self.spans.add(call.spans.unwrap_or_default());
    }
}
