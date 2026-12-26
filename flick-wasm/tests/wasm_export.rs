//! Integration tests for browser Wasm export preparation (`TypedMemoryProgram`),
//! narrow binary result validation, and `#2530` end-to-end compilation (`#2538`).

#![cfg(not(target_arch = "wasm32"))]

use std::collections::BTreeMap;
use std::process::Command;
use std::{env, fs, process};

use flick_backend::{
    Artifact, ArtifactKind, Backend, BuildRequest, BuildResult, DeclaredInputs, Launch, LaunchKind,
    Toolchain, ToolchainStep,
};
use flick_backend_native::Native;
use flick_ir::memory::{TYPED_MEMORY_IR_SCHEMA, TypedMemoryProgram, validate_typed_memory_program};
use flick_wasm::Session;
use serde_json::Value;
use wasmtime::{Engine, Instance, Module, Store};

const CONTROL_PROBE_SOURCE: &str = r#"module Main exposing (score)

effect Policy =
  control adjust : Int -> Int

@export "score"
score : Int -> Int -> Int
let score n seed =
  try
    let mut i = 0
    let mut x = seed
    while i < n do
      x = Policy.adjust ((x * 173 + 13849) % 65521)
      i = i + 1
    x
  with
  | Policy.adjust x -> resume (if x < 16384 then x + 23 else x - 7)
"#;

fn probe_source(add_const: i32) -> String {
    CONTROL_PROBE_SOURCE.replace("x + 23", &format!("x + {add_const}"))
}

fn as_usize(val: &Value) -> usize {
    usize::try_from(val.as_u64().expect("u64 range value")).expect("fits usize")
}

fn unpack_request(session: &Session, profile: &str) -> (BuildRequest, BTreeMap<String, Vec<u8>>) {
    let prep_json = session.prepare_wasm_export(profile);
    let blob = session.take_prepared_wasm_blob();
    let prep: Value = serde_json::from_str(&prep_json).expect("prepare json");
    assert_eq!(prep["status"], "ready", "unexpected prepare reply: {prep}");
    let mut req: BuildRequest =
        serde_json::from_value(prep["request"].clone()).expect("BuildRequest");
    let prog_off = as_usize(&prep["program_range"][0]);
    let prog_len = as_usize(&prep["program_range"][1]);
    req.program = blob[prog_off..prog_off + prog_len].to_vec();

    let mut inputs = BTreeMap::new();
    for (id, range) in prep["input_ranges"].as_object().expect("input_ranges") {
        let off = as_usize(&range[0]);
        let len = as_usize(&range[1]);
        inputs.insert(id.clone(), blob[off..off + len].to_vec());
    }
    (req, inputs)
}

fn compile_llvm_ir_to_wasm(ir: &str, stem: &str) -> Option<Vec<u8>> {
    for tool in ["opt", "llc", "wasm-ld"] {
        if Command::new(tool).arg("--version").output().is_err() {
            return None;
        }
    }
    let tmp = env::temp_dir().join(format!("flick-wasm-export-2538-{}-{stem}", process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("tmp dir");
    let ll = tmp.join("module.ll");
    let bc = tmp.join("module.bc");
    let obj = tmp.join("module.o");
    let wasm = tmp.join("module.wasm");
    fs::write(&ll, ir).expect("write ll");
    for (cmd, args) in [
        (
            "opt",
            vec![
                "-passes=verify,default<O2>",
                ll.to_str().expect("ll path"),
                "-o",
                bc.to_str().expect("bc path"),
            ],
        ),
        (
            "llc",
            vec![
                "-mtriple=wasm32-unknown-unknown",
                "-filetype=obj",
                "-O2",
                bc.to_str().expect("bc path"),
                "-o",
                obj.to_str().expect("obj path"),
            ],
        ),
        (
            "wasm-ld",
            vec![
                "--no-entry",
                "--export=score",
                "--strip-all",
                obj.to_str().expect("obj path"),
                "-o",
                wasm.to_str().expect("wasm path"),
            ],
        ),
    ] {
        let out = Command::new(cmd).args(&args).output().expect("run tool");
        assert!(
            out.status.success(),
            "{cmd} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    let bytes = fs::read(&wasm).expect("read wasm");
    let _ = fs::remove_dir_all(&tmp);
    Some(bytes)
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "end-to-end #2530 control_probe TypedMemoryProgram -> LLVM -> Wasmtime test"
)]
fn prepare_wasm_export_emits_typed_memory_ir_and_compiles_control_probe_end_to_end() {
    let mut session = Session::new();
    let diags_json = session.update(&probe_source(23));
    let diags: Value = serde_json::from_str(&diags_json).expect("diags json");
    assert_eq!(diags.as_array().expect("diag array").len(), 0);

    let (req, inputs) = unpack_request(&session, "release");
    assert_eq!(req.target.environment.backend, "native");
    assert_eq!(req.target.environment.platform, "wasm32");

    let mem_proj = req
        .projections
        .iter()
        .find(|p| p.schema.name == TYPED_MEMORY_IR_SCHEMA)
        .expect("TypedMemoryProgram projection must be attached");
    let mem_bytes = inputs.get(&mem_proj.input).expect("projection input bytes");
    let typed = TypedMemoryProgram::from_cbor(mem_bytes).expect("decode TypedMemoryProgram");
    validate_typed_memory_program(&typed).expect("TypedMemoryProgram validates");

    let mut declared =
        DeclaredInputs::new(&req.inputs, |id| inputs.get(id).cloned()).expect("declared inputs");
    let backend = Native;
    let gen_result = backend
        .generate(&req, &mut declared)
        .expect("native ir-only generate");
    let ir_art = gen_result
        .artifacts
        .iter()
        .find(|a| a.path == "module.ll")
        .expect("module.ll artifact");
    let ir_text = String::from_utf8(ir_art.bytes.clone()).expect("utf8 ir");
    assert!(ir_text.contains("target triple = \"wasm32-unknown-unknown\""));

    if let Some(wasm_bytes) = compile_llvm_ir_to_wasm(&ir_text, "const23") {
        let wire_result = BuildResult {
            artifacts: vec![
                Artifact {
                    id: "wasm".into(),
                    path: "module.wasm".into(),
                    kind: ArtifactKind::Object,
                    bytes: Vec::new(),
                },
                Artifact {
                    id: "ir".into(),
                    path: "module.ll".into(),
                    kind: ArtifactKind::Source,
                    bytes: Vec::new(),
                },
            ],
            steps: Vec::new(),
            launches: Vec::new(),
            runtime_dependencies: Vec::new(),
            diagnostics: Vec::new(),
        };
        let mut blob = wasm_bytes.clone();
        let ir_off = blob.len();
        blob.extend_from_slice(ir_text.as_bytes());
        let reply_json = serde_json::json!({
            "status": "ok",
            "descriptor": backend.describe(),
            "result": wire_result,
            "artifact_ranges": [[0, wasm_bytes.len()], [ir_off, ir_text.len()]],
        })
        .to_string();

        let finished_json = session.finish_wasm_export_with_bytes("release", &reply_json, &blob);
        let finished: Value = serde_json::from_str(&finished_json).expect("finish json");
        assert_eq!(
            finished["diagnostics"].as_array().expect("diags").len(),
            0,
            "{finished}"
        );
        assert_eq!(finished["wasm_bytes"], wasm_bytes.len());

        let engine = Engine::default();
        let module = Module::new(&engine, &wasm_bytes).expect("valid wasm");
        assert_eq!(module.imports().len(), 0, "0 imports on control_probe");
        let mut vm_store = Store::new(&engine, ());
        let inst = Instance::new(&mut vm_store, &module, &[]).expect("instantiate");
        let score_fn = inst
            .get_typed_func::<(i32, i32), i32>(&mut vm_store, "score")
            .expect("score export");
        assert_eq!(
            score_fn
                .call(&mut vm_store, (1_048_576, 12_345))
                .expect("call score"),
            15_158
        );

        // Edit the handler constant (+23 -> +29) and verify the resulting Wasm changes output.
        session.update(&probe_source(29));
        let (req2, inputs2) = unpack_request(&session, "release");
        let mut decl2 = DeclaredInputs::new(&req2.inputs, |id| inputs2.get(id).cloned())
            .expect("declared inputs 2");
        let gen2 = backend
            .generate(&req2, &mut decl2)
            .expect("generate edited");
        let ir2 = String::from_utf8(
            gen2.artifacts
                .iter()
                .find(|a| a.path == "module.ll")
                .expect("ir2")
                .bytes
                .clone(),
        )
        .expect("utf8 ir2");
        let wasm2 = compile_llvm_ir_to_wasm(&ir2, "const29").expect("compile edited");
        let mod2 = Module::new(&engine, &wasm2).expect("valid edited wasm");
        let inst2 = Instance::new(&mut vm_store, &mod2, &[]).expect("instantiate edited");
        let score_fn2 = inst2
            .get_typed_func::<(i32, i32), i32>(&mut vm_store, "score")
            .expect("score export");
        let out2 = score_fn2
            .call(&mut vm_store, (1_048_576, 12_345))
            .expect("call edited score");
        assert_ne!(out2, 15_158, "edited handler constant must change output");
    }
}

fn assert_rejected(
    session: &Session,
    backend: &Native,
    result: &BuildResult,
    ranges: &Value,
    blob: &[u8],
    needle: &str,
) {
    let _ = unpack_request(session, "release");
    let reply = serde_json::json!({
        "status": "ok",
        "descriptor": backend.describe(),
        "result": result,
        "artifact_ranges": ranges,
    })
    .to_string();
    let res: Value =
        serde_json::from_str(&session.finish_wasm_export_with_bytes("release", &reply, blob))
            .expect("json");
    assert_eq!(res["wasm_bytes"], 0);
    let msg = res["diagnostics"][0]["message"]
        .as_str()
        .expect("error message");
    assert!(msg.contains(needle), "expected `{needle}` in `{msg}`");
}

#[test]
fn narrow_binary_validator_refuses_steps_launches_and_corrupted_objects() {
    let mut session = Session::new();
    session.update(&probe_source(23));
    let backend = Native;

    assert_rejected(
        &session,
        &backend,
        &BuildResult {
            artifacts: Vec::new(),
            steps: vec![ToolchainStep {
                id: "bad".into(),
                dependencies: Vec::new(),
                toolchain: Toolchain {
                    id: "opt".into(),
                    version: "21.1.8".into(),
                    sha256: "0".repeat(64),
                },
                arguments: Vec::new(),
                environment: Vec::new(),
                inputs: Vec::new(),
                outputs: Vec::new(),
            }],
            launches: Vec::new(),
            runtime_dependencies: Vec::new(),
            diagnostics: Vec::new(),
        },
        &serde_json::json!([]),
        &[],
        "unapproved toolchain",
    );

    for (path, payload, needle) in [
        (
            "module.o",
            b"\0asm\x01\0\0\0".as_slice(),
            "`.wasm` extension",
        ),
        (
            "module.wasm",
            b"not-wasm-bytes".as_slice(),
            "WebAssembly binary header",
        ),
    ] {
        assert_rejected(
            &session,
            &backend,
            &BuildResult {
                artifacts: vec![Artifact {
                    id: "obj".into(),
                    path: path.into(),
                    kind: ArtifactKind::Object,
                    bytes: Vec::new(),
                }],
                steps: Vec::new(),
                launches: Vec::new(),
                runtime_dependencies: Vec::new(),
                diagnostics: Vec::new(),
            },
            &serde_json::json!([[0, payload.len()]]),
            payload,
            needle,
        );
    }

    let magic = b"\0asm\x01\0\0\0";
    assert_rejected(
        &session,
        &backend,
        &BuildResult {
            artifacts: vec![Artifact {
                id: "w".into(),
                path: "module.wasm".into(),
                kind: ArtifactKind::Executable,
                bytes: Vec::new(),
            }],
            steps: Vec::new(),
            launches: vec![Launch {
                name: "main".into(),
                kind: LaunchKind::Run,
                artifact: "w".into(),
                runtime: None,
                runtime_arguments: Vec::new(),
                arguments: Vec::new(),
                environment: Vec::new(),
            }],
            runtime_dependencies: Vec::new(),
            diagnostics: Vec::new(),
        },
        &serde_json::json!([[0, magic.len()]]),
        magic,
        "no native launches",
    );
}
