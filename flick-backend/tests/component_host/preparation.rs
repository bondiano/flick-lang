//! Direct component calls obey input budgets and cancellation during preparation.

use super::{common, fixture};
use flick_backend::host::runtime::Cancellation;
use flick_backend::host::{Budget, WasmBackend};
use flick_backend::{
    Backend, BuildRequest, DeclaredInputs, Diagnostic, Failure, Input, InputError, InputKind,
    Inputs, Limits, OptionValue, Policy, generate, generate_with_timings, sha256,
};
use flick_ir::Program;
use flick_test_backend::Literal;

#[derive(Default)]
struct RecordingInputs(usize);

impl Inputs for RecordingInputs {
    fn read(&mut self, _: &str) -> Result<Vec<u8>, InputError> {
        self.0 += 1;
        Ok(common::TEXT.as_bytes().to_vec())
    }
}

fn refused(
    backend: &WasmBackend,
    request: &BuildRequest,
    inputs: &mut dyn Inputs,
    generation: bool,
) -> Vec<Diagnostic> {
    if generation {
        backend.generate(request, inputs).expect_err("refused call")
    } else {
        backend
            .check_target(request, inputs)
            .expect_err("refused call")
    }
}

#[test]
#[ignore = "build the real component fixture with `just wasm-backends`"]
fn direct_call_metadata_is_bounded_before_inputs_are_read() {
    for generation in [false, true] {
        let (backend, mut request) = fixture(Budget {
            inputs: 4096,
            ..Budget::default()
        });
        let mut input = RecordingInputs::default();
        // The ordinary envelope fits and is callable with this host budget.
        assert!(backend.check_target(&request, &mut input).is_ok());
        request.target.options.push(OptionValue {
            key: "padding".into(),
            value: "x".repeat(8192),
        });
        let mut input = RecordingInputs::default();
        let diagnostics = refused(&backend, &request, &mut input, generation);
        assert_eq!(diagnostics[0].code, "P013");
        assert!(diagnostics[0].message.contains("input"));
        assert_eq!(input.0, 0);
    }
}

#[test]
#[ignore = "build the real component fixture with `just wasm-backends`"]
fn cancelled_calls_do_not_prepare_inputs() {
    for generation in [false, true] {
        let (backend, request) = fixture(Budget::default());
        backend.cancellation().cancel();
        let mut input = RecordingInputs::default();
        let diagnostics = refused(&backend, &request, &mut input, generation);
        assert_eq!(diagnostics[0].code, "P013");
        assert!(diagnostics[0].message.contains("cancelled"));
        assert_eq!(input.0, 0);
    }
}

struct CancelDuringRead {
    cancellation: Cancellation,
    reads: usize,
    unavailable: bool,
}

impl Inputs for CancelDuringRead {
    fn read(&mut self, id: &str) -> Result<Vec<u8>, InputError> {
        self.reads += 1;
        self.cancellation.cancel();
        if self.unavailable {
            Err(InputError::Unavailable)
        } else {
            Ok(if id == "source/App" {
                common::TEXT.as_bytes().to_vec()
            } else {
                vec![]
            })
        }
    }
}

#[test]
#[ignore = "build the real component fixture with `just wasm-backends`"]
fn cancellation_stops_preparation_and_takes_priority_over_input_errors() {
    for generation in [false, true] {
        for unavailable in [false, true] {
            let (backend, mut request) = fixture(Budget::default());
            request.inputs.push(Input {
                id: "unused".into(),
                kind: InputKind::Resource,
                sha256: sha256(b""),
                size: 0,
            });
            let mut inputs = CancelDuringRead {
                cancellation: backend.cancellation(),
                reads: 0,
                unavailable,
            };
            let diagnostics = refused(&backend, &request, &mut inputs, generation);
            assert_eq!(diagnostics[0].code, "P013");
            assert!(
                diagnostics[0].message.contains("cancelled"),
                "{diagnostics:?}"
            );
            assert_eq!(inputs.reads, 1);
        }
    }
}

fn empty_read_request(mut request: BuildRequest) -> BuildRequest {
    let mut program = Program::from_cbor(&request.program).expect("program");
    program.modules.clear();
    program.files.clear();
    request.program = program.to_cbor();
    request.modules.clear();
    request.sources.clear();
    request.entries.clear();
    request.inputs.clear();
    request.target.options.push(OptionValue {
        key: "fixture.case".into(),
        value: "reads".into(),
    });
    request
}

#[test]
fn native_read_case_without_sources_returns_a_diagnostic() {
    let request = empty_read_request(common::request());
    let mut inputs = RecordingInputs::default();
    let diagnostics = Literal
        .generate(&request, &mut inputs)
        .expect_err("missing read input");
    assert_eq!(diagnostics[0].code, "P012");
    assert_eq!(
        diagnostics[0].message,
        "literal read case requires a source input"
    );
    assert_eq!(inputs.0, 0);
}

#[test]
#[ignore = "build the real component fixture with `just wasm-backends`"]
fn component_read_case_without_sources_returns_a_diagnostic() {
    let (backend, request) = fixture(Budget::default());
    let request = empty_read_request(request);
    for generation in [false, true] {
        let mut inputs = RecordingInputs::default();
        let diagnostics = refused(&backend, &request, &mut inputs, generation);
        assert_eq!(diagnostics[0].code, "P012");
        assert_eq!(
            diagnostics[0].message,
            "literal read case requires a source input"
        );
        assert_eq!(inputs.0, 0);
    }
}

#[test]
#[ignore = "build the real component fixture with `just wasm-backends`"]
fn driver_cancellation_stops_input_snapshots_and_preserves_the_diagnostic() {
    for already_cancelled in [true, false] {
        for unavailable in [false, true] {
            let (backend, mut request) = fixture(Budget::default());
            request.inputs.push(Input {
                id: "unused".into(),
                kind: InputKind::Resource,
                sha256: sha256(b""),
                size: 0,
            });
            let token = backend.cancellation();
            if already_cancelled {
                token.cancel();
            }
            let policy = Policy {
                toolchains: &request.toolchains,
                environment: &[],
                reserved_paths: &[],
                authorize_step: &common::authorize,
                authorize_launch: &common::authorize_launch,
                limits: Limits::default(),
            };
            let mut reads = 0;
            let result = generate(
                &backend,
                &request,
                &policy,
                |id| {
                    reads += 1;
                    token.cancel();
                    (!unavailable).then(|| {
                        if id == "source/App" {
                            common::TEXT.as_bytes().to_vec()
                        } else {
                            vec![]
                        }
                    })
                },
                true,
            );
            let Failure::Rejected(diagnostics) = result.err().expect("cancelled build") else {
                panic!("input availability must not mask cancellation")
            };
            assert_eq!(diagnostics[0].code, "P013");
            assert!(
                diagnostics[0].message.contains("cancelled"),
                "{diagnostics:?}"
            );
            assert_eq!(reads, usize::from(!already_cancelled));
        }
    }
}

const UNUSED_INPUT_BYTES: &[u8] = b"declared-but-never-read-by-literal";

fn request_with_unused(mut request: BuildRequest) -> BuildRequest {
    request.inputs.push(Input {
        id: "resource/unused".into(),
        kind: InputKind::Resource,
        sha256: sha256(UNUSED_INPUT_BYTES),
        size: UNUSED_INPUT_BYTES.len() as u64,
    });
    request
}

fn read_with_unused(id: &str) -> Option<Vec<u8>> {
    match id {
        "source/App" => Some(common::TEXT.as_bytes().to_vec()),
        "resource/unused" => Some(UNUSED_INPUT_BYTES.to_vec()),
        _ => None,
    }
}

#[test]
#[ignore = "build the real component fixture with `just wasm-backends`"]
fn each_input_is_digested_once_and_copied_only_when_guest_reads_it() {
    let (backend, request) = fixture(Budget::default());
    let request = request_with_unused(request);
    let policy = Policy {
        toolchains: &request.toolchains,
        environment: &[],
        reserved_paths: &[],
        authorize_step: &common::authorize,
        authorize_launch: &common::authorize_launch,
        limits: Limits::default(),
    };
    let mut reader_calls = 0usize;
    let (generated, timings) = generate_with_timings(
        &backend,
        &request,
        &policy,
        |id| {
            reader_calls += 1;
            read_with_unused(id)
        },
        true,
    )
    .expect("replayed generation succeeds");
    assert!(generated.cache_key(&request).is_some());
    assert_eq!(reader_calls, 2, "each declared input read once by driver");
    assert_eq!(
        timings.input_digests, 2,
        "each declared input digested once per generation across check_target, generate and replay"
    );
    assert_eq!(
        timings.request_size_checks, 1,
        "request CBOR size checked once per generation"
    );
    assert_eq!(
        timings.input_copies, 2,
        "only guest reads copy from the snapshot: 0 in check_target, 1 in generate, 1 in replay, 0 for unread inputs"
    );
    for (name, call) in [
        ("check_target", timings.check_target_call),
        ("generate_first", timings.generate_first_call),
        ("generate_replay", timings.generate_replay_call),
    ] {
        let call = call.unwrap_or_else(|| panic!("missing timings for {name}"));
        assert_eq!(call.input_digests, 0, "{name} must not re-digest inputs");
        assert_eq!(
            call.request_size_checks, 0,
            "{name} must not re-check request CBOR size"
        );
    }

    let mut check_reads = request.clone();
    check_reads.target.options.push(OptionValue {
        key: "fixture.case".into(),
        value: "check-reads".into(),
    });
    let mut reader_calls = 0usize;
    let (_, timings) = generate_with_timings(
        &backend,
        &check_reads,
        &policy,
        |id| {
            reader_calls += 1;
            read_with_unused(id)
        },
        true,
    )
    .expect("check-reads generation succeeds");
    assert_eq!(reader_calls, 2);
    assert_eq!(timings.input_digests, 2);
    assert_eq!(timings.request_size_checks, 1);
    assert_eq!(
        timings.input_copies, 3,
        "1 copy in check_target + 1 in generate + 1 in replay; unread input still 0"
    );
}

#[test]
#[ignore = "build the real component fixture with `just wasm-backends`"]
fn shared_snapshot_keeps_per_call_limits_and_rejects_stale_manifests() {
    let (backend, request) = fixture(Budget::default());
    let request = request_with_unused(request);
    let mut declared =
        DeclaredInputs::new(&request.inputs, read_with_unused).expect("declared snapshot");
    assert_eq!(declared.digests(), 2);
    assert_eq!(declared.copies(), 0);
    backend
        .check_target(&request, &mut declared)
        .expect("direct check_target");
    assert_eq!(declared.copies(), 0, "check_target did not read any input");
    assert_eq!(
        backend
            .last_call_timings()
            .expect("check_target timings")
            .input_digests,
        0
    );
    let (first, replay) = backend.generate_twice(&request, &mut declared);
    assert!(first.outcome.is_ok(), "{:?}", first.outcome);
    let replay = replay.expect("replay ran");
    assert!(replay.outcome.is_ok(), "{:?}", replay.outcome);
    assert_eq!(declared.digests(), 2);
    assert_eq!(declared.copies(), 2);
    assert_eq!(first.parts.expect("first parts").input_digests, 0);
    assert_eq!(replay.parts.expect("replay parts").input_digests, 0);

    let (tight_ok, tight_req) = fixture(Budget {
        input_calls: 1,
        inputs: 4096,
        ..Budget::default()
    });
    let mut tight_req = request_with_unused(tight_req);
    tight_req.target.options.push(OptionValue {
        key: "fixture.case".into(),
        value: "check-reads".into(),
    });
    let tight_policy = Policy {
        toolchains: &tight_req.toolchains,
        environment: &[],
        reserved_paths: &[],
        authorize_step: &common::authorize,
        authorize_launch: &common::authorize_launch,
        limits: Limits::default(),
    };
    let (_, tight_timings) =
        generate_with_timings(&tight_ok, &tight_req, &tight_policy, read_with_unused, true)
            .expect("1 call per operation fits input_calls=1 across 3 calls");
    assert_eq!(tight_timings.input_copies, 3);

    let (tight_fail, zero_req) = fixture(Budget {
        input_calls: 0,
        ..Budget::default()
    });
    let zero_req = request_with_unused(zero_req);
    let Failure::Rejected(diags) = generate(
        &tight_fail,
        &zero_req,
        &tight_policy,
        read_with_unused,
        true,
    )
    .err()
    .expect("0 calls fails") else {
        panic!("expected component rejection")
    };
    assert!(
        diags[0].message.contains("side-input call limit"),
        "{diags:?}"
    );

    let mut stale_req = request;
    stale_req.inputs[0].sha256 = sha256(b"different bytes");
    let err = backend
        .check_target(&stale_req, &mut declared)
        .expect_err("stale snapshot must not satisfy a different manifest");
    assert_eq!(err[0].code, "P013");
    assert!(err[0].message.contains("digest"), "{err:?}");
}
