#[cfg(not(target_arch = "wasm32"))]
mod calls;
#[cfg(not(target_arch = "wasm32"))]
mod units;
#[cfg(target_arch = "wasm32")]
mod wasm;

#[cfg(not(target_arch = "wasm32"))]
use std::panic;
#[cfg(not(target_arch = "wasm32"))]
use std::thread;
#[cfg(not(target_arch = "wasm32"))]
use std::time::{Duration, Instant};
use std::{error, fmt};

use flick_ir::ProgramView;

use crate::request::measure_size;
#[cfg(not(target_arch = "wasm32"))]
use crate::request::{validate_request_program_sized, validate_request_sized};
#[cfg(not(target_arch = "wasm32"))]
use crate::validate::diagnostics;
#[cfg(not(target_arch = "wasm32"))]
use crate::validate_result;
use crate::{
    Backend, BuildRequest, BuildResult, DeclaredInputs, Descriptor, Diagnostic, Policy, Severity,
    cache_key, handshake,
};
#[cfg(not(target_arch = "wasm32"))]
pub use calls::{CallTimings, CheckCall, Checked, GenerateCall, OperationCalls};
#[cfg(not(target_arch = "wasm32"))]
pub(crate) use units::Reader;
#[cfg(not(target_arch = "wasm32"))]
pub use units::{UnitCounts, UnitStore, emits_units, generate_units};

#[derive(Debug)]
pub enum Failure {
    Protocol(String),
    Rejected(Vec<Diagnostic>),
    Unstable,
}

impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Protocol(why) => f.write_str(why),
            Self::Rejected(diagnostics) => write!(
                f,
                "backend rejected the request ({} diagnostics)",
                diagnostics.len()
            ),
            Self::Unstable => f.write_str(
                "backend generated different results for the same request; caching is disabled",
            ),
        }
    }
}

impl error::Error for Failure {}

/// Only this driver can construct a validated generation. It performs no
/// filesystem writes and starts no tools; publication consumes this result.
pub struct Generated {
    result: BuildResult,
    order: Vec<usize>,
    replayed: bool,
}

impl Generated {
    pub fn result(&self) -> &BuildResult {
        &self.result
    }
    pub fn execution_order(&self) -> &[usize] {
        &self.order
    }
    /// The cache key of `request`, the request this generation answered,
    /// once a replay of it gave an equal result. Computed on each call.
    pub fn cache_key(&self, request: &BuildRequest) -> Option<String> {
        self.replayed.then(|| cache_key(request))
    }
}

/// Per-stage durations collected by [`generate_with_timings`] and
/// [`generate_program_with_timings`].
#[cfg(not(target_arch = "wasm32"))]
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct StageTimings {
    /// Pin check, request size bound, `describe()`, and static `handshake()`.
    pub handshake: Duration,
    /// Host side-input snapshot and SHA-256 verification (`DeclaredInputs::new`).
    pub input_snapshot: Duration,
    /// Host request validation (`validate_request` or pre-encode `validate_request_program`).
    pub request_validation: Duration,
    /// CBOR encoding of a host-built [`ProgramView`] after pre-encode validation
    /// (`Duration::ZERO` when `request.program` was already encoded).
    pub program_encode: Duration,
    /// Target preflight (`check_target`, guest CBOR decode).
    pub check_target: Duration,
    /// First `generate` call (guest CBOR decode and emission).
    pub generate_first: Duration,
    /// Host validation of the first `BuildResult` (`validate_result`).
    pub result_validation: Duration,
    /// How much longer the determinism replay (guest CBOR decode and
    /// emission) kept the build waiting after the first call returned. A
    /// host that runs both calls at once makes it the difference between them.
    pub generate_replay: Duration,
    /// Host validation of the replay `BuildResult` and equality comparison.
    pub replay_validation: Duration,
    /// Whether the generation was replayed.
    pub replayed: bool,
    /// The whole call. The stages above overlap where they run at once, so
    /// together they take this, not their sum.
    pub total: Duration,
    /// The parts of `check_target`, when the backend measures its calls.
    pub check_target_call: Option<CallTimings>,
    /// The parts of the first `generate`, when the backend measures its calls.
    pub generate_first_call: Option<CallTimings>,
    /// The parts of the replayed `generate`, when the backend measures its calls.
    pub generate_replay_call: Option<CallTimings>,
    /// Total inputs verified with SHA-256 across the driver snapshot and all backend calls.
    pub input_digests: usize,
    /// Total reads that copied bytes out of the driver's verified input snapshot.
    pub input_copies: usize,
    /// Total full request CBOR size checks across the driver and all backend calls.
    pub request_size_checks: usize,
    /// Number of times the host decoded `request.program` from CBOR
    /// (`1` for [`generate_with_timings`], `0` for [`generate_program_with_timings`]).
    pub host_program_decodes: usize,
}

#[cfg(not(target_arch = "wasm32"))]
impl StageTimings {
    /// The calls of the guest whose parts are known.
    pub fn calls(&self) -> impl Iterator<Item = &CallTimings> {
        [
            &self.check_target_call,
            &self.generate_first_call,
            &self.generate_replay_call,
        ]
        .into_iter()
        .flatten()
    }

    /// The same calls by operation, the replay as one of its own.
    #[must_use]
    pub fn operations(&self) -> Vec<OperationCalls> {
        [
            ("check-target", &self.check_target_call),
            ("generate", &self.generate_first_call),
            ("replay", &self.generate_replay_call),
        ]
        .into_iter()
        .filter_map(|(operation, call)| {
            let mut all = OperationCalls::new(operation);
            all.add(call.clone()?);
            Some(all)
        })
        .collect()
    }
}

/// Run the static handshake, then the target preflight and the generation.
/// The preflight gates generation: a host may run both at once
/// ([`Backend::check_and_generate`]), and a refused preflight discards
/// whatever the generation made. Cache eligibility requires a second independent, identical generation:
/// `verify_determinism` asks for it, which only a result that may be
/// stored needs.
pub fn generate(
    backend: &dyn Backend,
    request: &BuildRequest,
    policy: &Policy,
    read: impl FnMut(&str) -> Option<Vec<u8>>,
    verify_determinism: bool,
) -> Result<Generated, Failure> {
    #[cfg(not(target_arch = "wasm32"))]
    {
        generate_inner(backend, request, policy, read, verify_determinism, None)
    }
    #[cfg(target_arch = "wasm32")]
    {
        wasm::generate_wasm(backend, request, policy, read, verify_determinism)
    }
}

/// Same contract as [`generate`], validating a host-built [`ProgramView`]
/// before encoding `request.program` so the host never decodes its own CBOR.
pub fn generate_program(
    backend: &dyn Backend,
    request: &mut BuildRequest,
    program: &ProgramView<'_>,
    policy: &Policy,
    read: impl FnMut(&str) -> Option<Vec<u8>>,
    verify_determinism: bool,
) -> Result<Generated, Failure> {
    #[cfg(not(target_arch = "wasm32"))]
    {
        generate_program_inner(
            backend,
            request,
            program,
            policy,
            read,
            verify_determinism,
            None,
        )
    }
    #[cfg(target_arch = "wasm32")]
    {
        wasm::generate_program_wasm(backend, request, program, policy, read, verify_determinism)
    }
}

/// Same contract as [`generate`], while capturing opt-in per-stage durations.
#[cfg(not(target_arch = "wasm32"))]
pub fn generate_with_timings(
    backend: &dyn Backend,
    request: &BuildRequest,
    policy: &Policy,
    read: impl FnMut(&str) -> Option<Vec<u8>>,
    verify_determinism: bool,
) -> Result<(Generated, StageTimings), Failure> {
    let started = Instant::now();
    let mut timings = StageTimings::default();
    let generated = generate_inner(
        backend,
        request,
        policy,
        read,
        verify_determinism,
        Some(&mut timings),
    )?;
    timings.total = started.elapsed();
    Ok((generated, timings))
}

/// Same contract as [`generate_program`], while capturing opt-in per-stage durations.
#[cfg(not(target_arch = "wasm32"))]
pub fn generate_program_with_timings(
    backend: &dyn Backend,
    request: &mut BuildRequest,
    program: &ProgramView<'_>,
    policy: &Policy,
    read: impl FnMut(&str) -> Option<Vec<u8>>,
    verify_determinism: bool,
) -> Result<(Generated, StageTimings), Failure> {
    let started = Instant::now();
    let mut timings = StageTimings::default();
    let generated = generate_program_inner(
        backend,
        request,
        program,
        policy,
        read,
        verify_determinism,
        Some(&mut timings),
    )?;
    timings.total = started.elapsed();
    Ok((generated, timings))
}

fn preflight_handshake(
    backend: &dyn Backend,
    request: &BuildRequest,
    policy: &Policy,
    check_size: bool,
) -> Result<(Descriptor, Option<usize>), Failure> {
    let protocol = Failure::Protocol;
    if let Some(pin) = backend.loaded_pin()
        && pin != &request.backend
    {
        return Err(Failure::Rejected(vec![Diagnostic {
            code: "P013".into(),
            severity: Severity::Error,
            message: format!(
                "backend {}@{}#{} preflight: request backend pin differs from the loaded component",
                pin.identity.id, pin.identity.version, pin.sha256
            ),
            span: None,
            notes: vec![],
        }]));
    }
    backend.check_cancelled().map_err(Failure::Rejected)?;
    let request_bytes = if check_size {
        let sized = measure_size(request, policy.limits);
        backend.check_cancelled().map_err(Failure::Rejected)?;
        Some(sized.map_err(protocol)?)
    } else {
        None
    };
    let descriptor = backend.describe();
    handshake(&request.backend, &descriptor, &request.target).map_err(protocol)?;
    // Bound declarations before reading content supplied by the host.
    let size = request
        .inputs
        .iter()
        .try_fold(0_u64, |n, i| n.checked_add(i.size));
    if size.is_none_or(|n| n > u64::try_from(policy.limits.request_bytes).unwrap_or(u64::MAX)) {
        return Err(protocol(
            "backend side inputs exceed their total input limit".into(),
        ));
    }
    Ok((descriptor, request_bytes))
}

#[cfg(not(target_arch = "wasm32"))]
fn generate_inner(
    backend: &dyn Backend,
    request: &BuildRequest,
    policy: &Policy,
    mut read: impl FnMut(&str) -> Option<Vec<u8>>,
    verify_determinism: bool,
    mut timings: Option<&mut StageTimings>,
) -> Result<Generated, Failure> {
    let protocol = Failure::Protocol;
    let t_handshake = timings.is_some().then(Instant::now);
    let (descriptor, request_bytes) = preflight_handshake(backend, request, policy, true)?;
    if let (Some(t), Some(record)) = (t_handshake, timings.as_deref_mut()) {
        record.handshake = t.elapsed();
    }

    let t_snapshot = timings.is_some().then(Instant::now);
    let mut inputs = snapshot(backend, request, request_bytes, &mut read)?;
    inputs.timed = timings.is_some();
    if let (Some(t), Some(record)) = (t_snapshot, timings.as_deref_mut()) {
        record.input_snapshot = t.elapsed();
    }

    let t_validate_req = timings.is_some().then(Instant::now);
    let validated = validate_request_sized(request, &mut inputs, policy.limits);
    backend.check_cancelled().map_err(Failure::Rejected)?;
    validated.map_err(protocol)?;
    if let (Some(t), Some(record)) = (t_validate_req, timings.as_deref_mut()) {
        record.request_validation = t.elapsed();
        record.host_program_decodes = 1;
    }

    execute_validated(
        backend,
        request,
        &descriptor,
        policy,
        &mut inputs,
        verify_determinism,
        timings,
    )
}

/// The encoder's stack: it recurses as deep as the IR, so as deep as the
/// deepest thread that builds, the REPL worker's.
#[cfg(not(target_arch = "wasm32"))]
const ENCODE_STACK: usize = 16 << 20;

#[cfg(not(target_arch = "wasm32"))]
fn generate_program_inner(
    backend: &dyn Backend,
    request: &mut BuildRequest,
    program: &ProgramView<'_>,
    policy: &Policy,
    mut read: impl FnMut(&str) -> Option<Vec<u8>>,
    verify_determinism: bool,
    mut timings: Option<&mut StageTimings>,
) -> Result<Generated, Failure> {
    let protocol = Failure::Protocol;
    let t_handshake = timings.is_some().then(Instant::now);
    let (descriptor, _) = preflight_handshake(backend, request, policy, false)?;
    if let (Some(t), Some(record)) = (t_handshake, timings.as_deref_mut()) {
        record.handshake = t.elapsed();
    }

    let t_snapshot = timings.is_some().then(Instant::now);
    let mut inputs = snapshot(backend, request, None, &mut read)?;
    inputs.timed = timings.is_some();
    if let (Some(t), Some(record)) = (t_snapshot, timings.as_deref_mut()) {
        record.input_snapshot = t.elapsed();
    }

    // The encoding reads only the program, so it runs beside the validation;
    // the bytes of a program that fails validation are dropped unsent.
    let (validated, validation, (encoded, encoding)) = thread::scope(|scope| {
        let encoding = thread::Builder::new()
            .stack_size(ENCODE_STACK)
            .spawn_scoped(scope, || {
                let started = Instant::now();
                (program.to_cbor(), started.elapsed())
            })
            .expect("a thread to encode the program");
        let started = Instant::now();
        let validated =
            validate_request_program_sized(request, program, &mut inputs, policy.limits);
        let validation = started.elapsed();
        let encoded = (encoding.join()).unwrap_or_else(|payload| panic::resume_unwind(payload));
        (validated, validation, encoded)
    });
    backend.check_cancelled().map_err(Failure::Rejected)?;
    validated.map_err(protocol)?;
    if let Some(record) = timings.as_deref_mut() {
        record.request_validation = validation;
        record.host_program_decodes = 0;
    }

    let t_encode = timings.is_some().then(Instant::now);
    request.program = encoded;
    let request_bytes = measure_size(request, policy.limits).map_err(protocol)?;
    inputs.set_verified_request_size(request, request_bytes);
    if let (Some(t), Some(record)) = (t_encode, timings.as_deref_mut()) {
        record.program_encode = encoding + t.elapsed();
    }

    execute_validated(
        backend,
        request,
        &descriptor,
        policy,
        &mut inputs,
        verify_determinism,
        timings,
    )
}

#[cfg(not(target_arch = "wasm32"))]
fn execute_validated(
    backend: &dyn Backend,
    request: &BuildRequest,
    descriptor: &Descriptor,
    policy: &Policy,
    inputs: &mut DeclaredInputs,
    verify_determinism: bool,
    mut timings: Option<&mut StageTimings>,
) -> Result<Generated, Failure> {
    let protocol = Failure::Protocol;
    let refused = |found: Vec<Diagnostic>, inputs: &mut DeclaredInputs| match diagnostics(
        request,
        &found,
        inputs,
        policy.limits,
    ) {
        Ok(()) if !found.is_empty() => Failure::Rejected(found),
        Ok(()) => protocol("backend refused a request without a diagnostic".into()),
        Err(why) => protocol(why),
    };

    let checked = backend.check_and_generate(request, inputs, verify_determinism);
    // the preflight's verdict gates the generation, whichever ran first
    let check = checked.check;
    let support = check.outcome.map_err(|d| refused(d, inputs))?;
    if request
        .target
        .required_capabilities
        .iter()
        .any(|c| !support.capabilities.contains(c))
        || support
            .capabilities
            .iter()
            .any(|c| !descriptor.capabilities.contains(c))
    {
        return Err(protocol(
            "target preflight returned inconsistent capabilities".into(),
        ));
    }
    let (first, replay) = (checked.generated)
        .ok_or_else(|| protocol("backend generated nothing after its preflight passed".into()))?;
    if let Some(record) = timings.as_deref_mut() {
        record.check_target = check.took;
        record.check_target_call = check.parts;
        record.generate_first = first.took;
        record.generate_first_call = first.parts;
        record.generate_replay = checked.generation.saturating_sub(first.took);
        record.generate_replay_call = replay.as_ref().and_then(|r| r.parts.clone());
        record.replayed = replay.is_some();
    }
    // the first call's failure wins, so the reported error stays deterministic
    let result = first.outcome.map_err(|d| refused(d, inputs))?;

    let t_val1 = timings.is_some().then(Instant::now);
    if result
        .diagnostics
        .iter()
        .any(|d| d.severity == crate::Severity::Error)
    {
        diagnostics(request, &result.diagnostics, inputs, policy.limits).map_err(protocol)?;
        return Err(Failure::Rejected(result.diagnostics));
    }
    let order = validate_result(request, &result, policy, inputs).map_err(protocol)?;
    if let (Some(t), Some(record)) = (t_val1, timings.as_deref_mut()) {
        record.result_validation = t.elapsed();
    }

    if verify_determinism {
        let t_val2 = timings.is_some().then(Instant::now);
        let repeated = replay
            .ok_or_else(|| protocol("backend skipped the determinism replay".into()))?
            .outcome
            .map_err(|d| refused(d, inputs))?;
        validate_result(request, &repeated, policy, inputs).map_err(protocol)?;
        if result != repeated {
            return Err(Failure::Unstable);
        }
        if let (Some(t), Some(record)) = (t_val2, timings.as_deref_mut()) {
            record.replay_validation = t.elapsed();
        }
    }

    if let Some(record) = timings {
        record_input_counts(record, inputs);
    }

    Ok(Generated {
        result,
        order,
        replayed: verify_determinism,
    })
}

#[cfg(not(target_arch = "wasm32"))]
fn record_input_counts(record: &mut StageTimings, inputs: &DeclaredInputs) {
    let digests: usize = record.calls().map(|c| c.input_digests).sum();
    let size_checks: usize = record.calls().map(|c| c.request_size_checks).sum();
    record.input_digests = inputs.digests() + digests;
    record.input_copies = inputs.copies();
    record.request_size_checks = 1 + size_checks;
}

/// Cancellation takes priority over an unavailable input or a digest error.
fn snapshot(
    backend: &dyn Backend,
    request: &BuildRequest,
    request_bytes: Option<usize>,
    mut read: impl FnMut(&str) -> Option<Vec<u8>>,
) -> Result<DeclaredInputs, Failure> {
    backend.check_cancelled().map_err(Failure::Rejected)?;
    let inputs = DeclaredInputs::new_for_request(request, request_bytes, |id| {
        backend.check_cancelled().ok()?;
        let bytes = read(id);
        backend.check_cancelled().ok()?;
        bytes
    });
    backend.check_cancelled().map_err(Failure::Rejected)?;
    inputs.map_err(Failure::Protocol)
}
