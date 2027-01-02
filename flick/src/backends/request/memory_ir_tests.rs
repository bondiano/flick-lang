use std::io;
use std::path::Path;

use flick_backend::{
    Abi, Backend, BackendId, DeclaredInputs, Descriptor, Environment, Inputs, Limits, Mode,
    Profile, VersionRange, validate_request,
};
use flick_backend_js::Javascript;
use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{
    Name as MemoryName, TYPED_MEMORY_IR_SCHEMA, TYPED_MEMORY_IR_VERSION, TypedMemoryProgram,
    validate_typed_memory_program,
};
use flick_core::ir::{IrType, Stage};

use super::*;
use crate::backends::Selected;
use crate::backends::options::ResolvedOptions;

struct SingleModule(&'static str);

impl project::Host for SingleModule {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        if path == Path::new("/fixture/Main.fl") {
            Ok(self.0.as_bytes().to_vec())
        } else {
            Err(io::ErrorKind::NotFound.into())
        }
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }
}

const SAMPLE_SOURCE: &str = r"module Main exposing (add, choose)

add : Int -> Int -> Int
let add x y = x + y

choose : Bool -> Int -> Option Int
let choose flag v =
  if flag then Some v else None
";

fn compile_sample(sources: &mut SourceMap) -> Compilation {
    let host = SingleModule(SAMPLE_SOURCE);
    let (diagnostics, compilation) =
        project::compile(&host, sources, None, &["/fixture/Main.fl".into()]);
    assert!(
        !diagnostics.iter().any(|d| d.severity == Severity::Error),
        "{diagnostics:?}"
    );
    compilation
}

fn memory_ir_descriptor(platform: &str) -> Descriptor {
    let mut descriptor = Javascript.describe();
    descriptor.identity = BackendId {
        id: "flick/test-memory-ir".into(),
        version: "0.1.0".into(),
    };
    descriptor.backend_api = VersionRange {
        minimum: "0.1.0".into(),
        maximum_exclusive: "0.2.0".into(),
    };
    descriptor.environments = vec![Environment {
        backend: "native".into(),
        platform: platform.into(),
    }];
    descriptor.tags = vec!["native".into()];
    descriptor.axes.clear();
    descriptor.modes = vec![Mode::WholeProgram];
    descriptor.profiles = vec![Profile::Debug, Profile::Release];
    descriptor.projections = vec![Abi {
        name: TYPED_MEMORY_IR_SCHEMA.into(),
        version: TYPED_MEMORY_IR_VERSION.into(),
    }];
    descriptor.value_abi = None;
    descriptor
}

#[test]
fn existing_backends_do_not_receive_memory_ir_projection() {
    let mut sources = SourceMap::default();
    let compilation = compile_sample(&mut sources);
    let js_plan = BuildPlan {
        purpose: Purpose::Build,
        backend: Selected::Native,
        target: "js".into(),
        target_overridden: false,
        options: ResolvedOptions::js(false, false, false, false, false),
        inspect_module: None,
        out_dir: "unused-out".into(),
        entries: vec![],
        typescript: false,
        stages_by_class: false,
        suites: vec![],
        extras: build::Extras::default(),
        release: false,
        cacheable: false,
    };
    let js_prepared = Prepared::new(
        &FsHost::new(),
        &mut sources,
        None,
        &compilation,
        &js_plan,
        BackendPin {
            identity: BackendId {
                id: "flick/js".into(),
                version: "0.5.0".into(),
            },
            sha256: flick_backend::sha256(b"js"),
        },
        &Javascript.describe(),
    );
    assert!(
        js_prepared
            .request
            .projections
            .iter()
            .all(|p| p.schema.name != TYPED_MEMORY_IR_SCHEMA),
        "backends not declaring flick.memory-ir must not receive it"
    );
}

#[test]
fn typed_memory_ir_projection_crosses_component_boundary_for_32_and_64_bit_targets() {
    let mut sources = SourceMap::default();
    let compilation = compile_sample(&mut sources);
    for (platform, expected_bits) in [("linux-x86_64", 64u8), ("wasm32", 32u8)] {
        let descriptor = memory_ir_descriptor(platform);
        let plan = BuildPlan {
            purpose: Purpose::Build,
            backend: Selected::Native,
            target: "native".into(),
            target_overridden: true,
            options: ResolvedOptions::default(),
            inspect_module: None,
            out_dir: "unused-out".into(),
            entries: vec![],
            typescript: false,
            stages_by_class: false,
            suites: vec![],
            extras: build::Extras::default(),
            release: false,
            cacheable: false,
        };
        let prepared = Prepared::new(
            &FsHost::new(),
            &mut sources,
            None,
            &compilation,
            &plan,
            BackendPin {
                identity: descriptor.identity.clone(),
                sha256: flick_backend::sha256(b"native-test"),
            },
            &descriptor,
        );
        assert!(
            !prepared
                .diagnostics
                .iter()
                .any(|d| d.severity == Severity::Error),
            "{:?}",
            prepared.diagnostics
        );
        let mut inputs = DeclaredInputs::new(&prepared.request.inputs, |id| {
            prepared.bytes.get(id).cloned()
        })
        .expect("verified declared inputs");
        validate_request(&prepared.request, &mut inputs, Limits::default())
            .expect("request validates against backend protocol");

        let proj = prepared
            .request
            .projections
            .iter()
            .find(|p| p.schema.name == TYPED_MEMORY_IR_SCHEMA)
            .expect("flick.memory-ir projection present");
        let bytes = inputs.read(&proj.input).expect("read CBOR projection");
        let decoded = TypedMemoryProgram::from_cbor(&bytes).expect("decode TypedMemoryProgram");
        validate_typed_memory_program(&decoded).expect("decoded TypedMemoryProgram validates");
        assert_eq!(decoded.target_profile.pointer_bits, expected_bits);

        let add_ty = decoded
            .global_type(&MemoryName::new("Main", "add"))
            .expect("Main.add global type");
        match &**add_ty {
            IrType::Fun {
                param: p1,
                stage: Stage::Pure,
                result,
            } => {
                assert_eq!(p1.to_string(), "Prelude.Int");
                match &**result {
                    IrType::Fun {
                        param: p2,
                        stage: Stage::Pure,
                        result: ret,
                    } => {
                        assert_eq!(p2.to_string(), "Prelude.Int");
                        assert_eq!(ret.to_string(), "Prelude.Int");
                    }
                    other => panic!("expected curried second Int -> Int stage, got {other:?}"),
                }
            }
            other => panic!("expected Int -> Int -> Int function type, got {other:?}"),
        }
    }
}
