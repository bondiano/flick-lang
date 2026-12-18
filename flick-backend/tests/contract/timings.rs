use std::cell::Cell;
use std::time::Duration;

use flick_backend::*;

use super::common::{self, descriptor, request, result};

struct TimedMock {
    calls: Cell<usize>,
    unstable: bool,
}

impl Backend for TimedMock {
    fn describe(&self) -> Descriptor {
        descriptor()
    }

    fn check_target(
        &self,
        _request: &BuildRequest,
        _inputs: &mut dyn Inputs,
    ) -> Result<TargetSupport, Vec<Diagnostic>> {
        Ok(TargetSupport {
            capabilities: descriptor().capabilities,
        })
    }

    fn generate(
        &self,
        _request: &BuildRequest,
        _inputs: &mut dyn Inputs,
    ) -> Result<BuildResult, Vec<Diagnostic>> {
        let n = self.calls.get() + 1;
        self.calls.set(n);
        let mut out = result();
        if self.unstable && n > 1 {
            out.artifacts[0].bytes.push(1);
        }
        Ok(out)
    }
}

#[test]
fn timed_generation_records_stages_and_detects_unstable_replay() {
    let request = request();
    let policy = Policy {
        authorize_step: &common::authorize,
        authorize_launch: &common::authorize_launch,
        toolchains: &[],
        environment: &[],
        reserved_paths: &[],
        limits: Limits::default(),
    };
    let expected = generate(
        &TimedMock {
            calls: Cell::new(0),
            unstable: false,
        },
        &request,
        &policy,
        |_| Some(common::TEXT.as_bytes().to_vec()),
        true,
    )
    .expect("stable generation");

    let timed_backend = TimedMock {
        calls: Cell::new(0),
        unstable: false,
    };
    let (timed_generated, timings) = generate_with_timings(
        &timed_backend,
        &request,
        &policy,
        |_| Some(common::TEXT.as_bytes().to_vec()),
        true,
    )
    .expect("timed stable generation");
    assert_eq!(timed_backend.calls.get(), 2);
    assert_eq!(timed_generated.result(), expected.result());
    assert_eq!(
        timed_generated.cache_key(&request),
        expected.cache_key(&request)
    );
    assert_eq!(timings.input_digests, request.inputs.len());
    assert_eq!(timings.input_copies, 0);
    assert_eq!(timings.request_size_checks, 1);
    assert_eq!(timings.host_program_decodes, 1);
    assert_eq!(timings.program_encode, Duration::ZERO);
    assert!(
        timings.handshake
            + timings.input_snapshot
            + timings.request_validation
            + timings.check_target
            + timings.generate_first
            + timings.result_validation
            + timings.generate_replay
            + timings.replay_validation
            > Duration::ZERO
    );

    let unstable_backend = TimedMock {
        calls: Cell::new(0),
        unstable: true,
    };
    assert!(matches!(
        generate_with_timings(
            &unstable_backend,
            &request,
            &policy,
            |_| Some(common::TEXT.as_bytes().to_vec()),
            true,
        ),
        Err(Failure::Unstable)
    ));
}

/// Reports the number of `generate` calls so far as its guest time.
struct MeasuredMock(TimedMock);

impl Backend for MeasuredMock {
    fn last_call_timings(&self) -> Option<CallTimings> {
        Some(CallTimings {
            guest: Duration::from_micros(self.0.calls.get() as u64),
            ..CallTimings::default()
        })
    }

    fn describe(&self) -> Descriptor {
        self.0.describe()
    }

    fn check_target(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
    ) -> Result<TargetSupport, Vec<Diagnostic>> {
        self.0.check_target(request, inputs)
    }

    fn generate(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
    ) -> Result<BuildResult, Vec<Diagnostic>> {
        self.0.generate(request, inputs)
    }
}

#[test]
fn each_timed_call_keeps_the_parts_its_backend_measured_right_after_it() {
    let request = request();
    let policy = Policy {
        authorize_step: &common::authorize,
        authorize_launch: &common::authorize_launch,
        toolchains: &[],
        environment: &[],
        reserved_paths: &[],
        limits: Limits::default(),
    };
    let read = |_: &str| Some(common::TEXT.as_bytes().to_vec());
    let mock = |unstable| TimedMock {
        calls: Cell::new(0),
        unstable,
    };
    let (_, timings) =
        generate_with_timings(&MeasuredMock(mock(false)), &request, &policy, read, true)
            .expect("timed generation");
    let guest = |call: Option<CallTimings>| call.expect("measured").guest.as_micros();
    assert_eq!(guest(timings.check_target_call), 0);
    assert_eq!(guest(timings.generate_first_call), 1);
    assert_eq!(guest(timings.generate_replay_call), 2);

    // a backend that does not measure its calls leaves them out
    let (_, timings) = generate_with_timings(&mock(false), &request, &policy, read, true)
        .expect("timed generation");
    assert_eq!(timings.check_target_call, None);
    assert_eq!(timings.generate_first_call, None);
    assert_eq!(timings.generate_replay_call, None);
}

#[test]
fn host_built_program_validates_before_encoding_without_decoding_its_own_cbor() {
    let encoded_request = request();
    let program = flick_ir::Program::from_cbor(&encoded_request.program).expect("decode program");
    let expected_cbor = program.to_cbor();
    let policy = Policy {
        authorize_step: &common::authorize,
        authorize_launch: &common::authorize_launch,
        toolchains: &[],
        environment: &[],
        reserved_paths: &[],
        limits: Limits::default(),
    };
    let read = |_: &str| Some(common::TEXT.as_bytes().to_vec());

    let mut unencoded = encoded_request.clone();
    unencoded.program.clear();
    let backend = TimedMock {
        calls: Cell::new(0),
        unstable: false,
    };
    let (generated, timings) = generate_program_with_timings(
        &backend,
        &mut unencoded,
        &program.as_view(),
        &policy,
        read,
        true,
    )
    .expect("host-built program generation");
    assert_eq!(backend.calls.get(), 2);
    assert_eq!(unencoded.program, expected_cbor);
    assert_eq!(timings.host_program_decodes, 0);
    assert_eq!(timings.request_size_checks, 1);
    assert_eq!(timings.input_digests, unencoded.inputs.len());
    assert_eq!(timings.input_copies, 0);
    assert!(generated.cache_key(&unencoded).is_some());

    // An invalid host program fails validation before CBOR encoding runs.
    let mut bad_request = encoded_request;
    bad_request.program.clear();
    bad_request.modules.clear();
    let bad_backend = TimedMock {
        calls: Cell::new(0),
        unstable: false,
    };
    assert!(matches!(
        generate_program_with_timings(
            &bad_backend,
            &mut bad_request,
            &program.as_view(),
            &policy,
            read,
            false,
        ),
        Err(Failure::Protocol(_))
    ));
    assert!(
        bad_request.program.is_empty(),
        "invalid request must fail before encoding request.program"
    );
    assert_eq!(bad_backend.calls.get(), 0);
}
