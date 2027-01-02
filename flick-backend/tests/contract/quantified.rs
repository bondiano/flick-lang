use std::cell::Cell;
use std::fs;
use std::path::Path;

use flick_backend::*;
use flick_test_backend::Literal;

use super::common::{self, request};

struct FixedIrRange {
    minimum: &'static str,
    maximum_exclusive: &'static str,
    calls: Cell<usize>,
}

impl Backend for FixedIrRange {
    fn describe(&self) -> Descriptor {
        let mut descriptor = Literal.describe();
        descriptor.ir = VersionRange {
            minimum: self.minimum.into(),
            maximum_exclusive: self.maximum_exclusive.into(),
        };
        descriptor
    }

    fn check_target(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
    ) -> Result<TargetSupport, Vec<Diagnostic>> {
        self.calls.set(self.calls.get() + 1);
        Literal.check_target(request, inputs)
    }

    fn generate(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
    ) -> Result<BuildResult, Vec<Diagnostic>> {
        self.calls.set(self.calls.get() + 1);
        Literal.generate(request, inputs)
    }
}

fn quantified_ir_request() -> (flick_ir::Program, BuildRequest) {
    let fixture_path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/compat/quantified/ir_0_38_quantified.json");
    let fixture_json = fs::read_to_string(&fixture_path).expect("read quantified IR fixture");
    let program: flick_ir::Program =
        serde_json::from_str(&fixture_json).expect("valid 0.38.0 quantified IR");
    assert_eq!(program.ir_version, flick_ir::VERSION);

    let mut request = request();
    request.backend.identity = Literal.describe().identity;
    request.program = program.to_cbor();
    request.modules = vec![ModuleInput {
        name: "Compat.Quant".into(),
        role: ModuleRole::Own,
        package: None,
        output: "Compat/Quant.js".into(),
        interface: None,
    }];
    request.sources = vec![Source {
        name: "Compat/Quant.fl".into(),
        input: "source/App".into(),
        line_starts: vec![0, 17],
    }];
    request.target.options.push(OptionValue {
        key: "option.case".into(),
        value: "library".into(),
    });
    request.entries.clear();
    (program, request)
}

#[test]
fn quantified_ir_version_handshake_matrix_and_cbor_roundtrip() {
    let (program, request) = quantified_ir_request();

    // BuildRequest carrying Dict::Lambda and Dict::Apply CBOR roundtrips cleanly.
    let mut encoded_request = Vec::new();
    ciborium::into_writer(&request, &mut encoded_request).expect("encode BuildRequest");
    let decoded_request: BuildRequest =
        ciborium::from_reader(encoded_request.as_slice()).expect("decode BuildRequest");
    assert_eq!(decoded_request, request);
    assert_eq!(
        flick_ir::Program::from_cbor(&decoded_request.program),
        Ok(program.clone())
    );

    let policy = Policy {
        authorize_step: &common::authorize,
        authorize_launch: &common::authorize_launch,
        toolchains: &[],
        environment: &[],
        reserved_paths: &[],
        limits: Limits::default(),
    };
    let text = |_: &str| Some(common::TEXT.as_bytes().to_vec());

    // Every IR minor, from 0.24.0 before #1965 to the future 0.39.0.
    let versions = [
        "0.24.0", "0.25.0", "0.26.0", "0.27.0", "0.28.0", "0.29.0", "0.30.0", "0.31.0", "0.32.0",
        "0.33.0", "0.34.0", "0.35.0", "0.36.0", "0.37.0", "0.38.0", "0.39.0",
    ];
    // Old backend components, one per minor before the current 0.38.0 ([0.24.0,
    // 0.25.0) pre-#1965, [0.25.0, 0.26.0) #1965, [0.26.0, 0.27.0) before
    // quantified constructor constraints, [0.27.0, 0.28.0) before inline hints,
    // [0.28.0, 0.29.0) before `Pat::As`, ...), must be rejected before reading
    // inputs or invoking generate.
    for pair in versions[..versions.len() - 1].windows(2) {
        let (min, max) = (pair[0], pair[1]);
        let old_backend = FixedIrRange {
            minimum: min,
            maximum_exclusive: max,
            calls: Cell::new(0),
        };
        match generate(&old_backend, &request, &policy, text, true) {
            Err(Failure::Protocol(why)) => {
                assert!(
                    why.contains("incompatible IR version"),
                    "{min}..{max}: {why}"
                );
            }
            other => panic!(
                "expected IR version refusal for {min}..{max}, got {:?}",
                other.map(|g| g.result().clone())
            ),
        }
        assert_eq!(
            old_backend.calls.get(),
            0,
            "no backend hook ran for {min}..{max}"
        );
    }

    // Current backend component ([0.38.0, 0.39.0)) rejects older/future target IR versions.
    for target_ir in versions.into_iter().filter(|&v| v != "0.38.0") {
        let mut stale_request = request.clone();
        stale_request.target.ir_version = target_ir.to_owned();
        let current_backend = FixedIrRange {
            minimum: "0.38.0",
            maximum_exclusive: "0.39.0",
            calls: Cell::new(0),
        };
        match generate(&current_backend, &stale_request, &policy, text, true) {
            Err(Failure::Protocol(why)) => {
                assert!(
                    why.contains("incompatible IR version"),
                    "{target_ir}: {why}"
                );
            }
            other => panic!(
                "expected refusal for target IR {target_ir}, got {:?}",
                other.map(|g| g.result().clone())
            ),
        }
        assert_eq!(
            current_backend.calls.get(),
            0,
            "no backend hook ran for {target_ir}"
        );
    }

    // Matching [0.38.0, 0.39.0) backend accepts the quantified CBOR program and tracks mutations in cache_key.
    let key_before = cache_key(&request);
    let generated = generate(&Literal, &request, &policy, text, true).expect("matching 0.38.0");
    assert!(!generated.result().artifacts.is_empty());

    let mut mutated_program = program;
    if let flick_ir::ItemKind::Value { body, .. } = &mut mutated_program.modules[0].items[2].kind
        && let flick_ir::ExprKind::Method {
            dict: flick_ir::Dict::Apply { args, .. },
            ..
        } = &mut body.kind
    {
        args[0] = flick_ir::Dict::Given("Monad n".into());
    }
    let mut mutated_request = request;
    mutated_request.program = mutated_program.to_cbor();
    assert_ne!(
        cache_key(&mutated_request),
        key_before,
        "mutating quantified Dict::Apply evidence must invalidate backend cache_key"
    );
}
