use std::collections::BTreeSet;
use std::fs;
use std::io::BufReader;
use std::net::TcpStream;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;
use std::time::Duration;

use flick_core::ir::memory::Name;
use flick_core::repl::framing::{read_json_frame, write_json_frame};
use flick_core::repl::{PrintLimits, PrintableValue};
use serde_json::{Value, json};

use crate::image::{
    compiler_hash, execute_image_main_engine_with_sink, execute_image_main_native_with_sink,
    memory_ir_hash,
};
use crate::reference::{Heap, HostMode, ProgramOutcome, Value as VmValue};
use crate::sandbox::{CapabilitySet, ResourceLimits, SandboxConfig, verify_image_bytes};
use crate::session::VmSession;
use crate::stdlib::ConsoleSink;

use super::tests::{RecordingSink, make_env_program, make_infinite_loop_program, make_int_program};
use super::*;

struct StopOnDrop(Arc<AtomicBool>);

impl Drop for StopOnDrop {
    fn drop(&mut self) {
        self.0.store(true, Ordering::Release);
    }
}

#[test]
fn safe_point_eval_enforces_fuel_capabilities_and_secret_free_swap_logs() {
    let sink = Arc::new(RecordingSink::default());
    let attach_sandbox = SandboxConfig {
        capabilities: CapabilitySet::pure(),
        limits: ResourceLimits::unlimited().with_fuel(5_000),
    };
    let config = AttachConfig::tcp("127.0.0.1:0", None)
        .with_sandbox(attach_sandbox)
        .with_diagnostics(Arc::clone(&sink) as Arc<dyn AttachDiagnosticSink>);
    let server = AttachServer::bind(config).expect("bind server");
    let (addr, token_path) = server.endpoint().tcp_info().expect("tcp");
    let token = fs::read_to_string(token_path)
        .expect("token")
        .trim()
        .to_owned();

    let mut session = VmSession::new();
    let base_prog = make_int_program("App.Main", "secret_num", 424_242);
    let _ = session.eval_declarations(
        &base_prog,
        "App.Main",
        &[Name::new("App.Main", "secret_num")],
        None,
        None,
    );

    let stop = Arc::new(AtomicBool::new(false));
    let stop_bg = Arc::clone(&stop);
    let client_thread = thread::spawn(move || {
        let _guard = StopOnDrop(stop_bg);
        let mut stream = TcpStream::connect(addr).expect("connect");
        write_json_frame(
            &mut stream,
            &json!({"jsonrpc": "2.0", "id": 1, "method": "auth", "params": {"token": token}}),
        )
        .expect("send auth");
        let mut reader = BufReader::new(stream.try_clone().expect("clone"));
        let auth_resp: Value = read_json_frame(&mut reader).expect("read").expect("auth");
        assert_eq!(auth_resp["result"]["authenticated"], json!(true));

        assert_show_int(&mut stream, &mut reader, 2, "424242");
        assert_fuel_and_capability_sandbox(&mut stream, &mut reader);
        assert_hot_swap_updates_value(&mut stream, &mut reader);
    });

    while !stop.load(Ordering::Acquire) {
        if session.service_attach_pending(&server, Some("App.Main")) == 0 {
            thread::sleep(Duration::from_millis(2));
        }
    }
    client_thread.join().expect("client thread");

    let logs = sink.rendered_lines().join("\n");
    assert!(
        logs.contains("hot swap committed: App.Main.secret_num"),
        "expected hot swap symbol log:\n{logs}"
    );
    assert!(
        !logs.contains("424242") && !logs.contains("999999"),
        "diagnostic logs MUST NOT contain runtime values:\n{logs}"
    );
    session.shutdown().expect("clean heap shutdown");
}

fn assert_show_int(
    stream: &mut TcpStream,
    reader: &mut BufReader<TcpStream>,
    id: u64,
    expected: &str,
) {
    let show_req = AttachShowValueRequest {
        module: "App.Main".to_owned(),
        name: "secret_num".to_owned(),
        limits: PrintLimits::default(),
    };
    write_json_frame(
        stream,
        &json!({"jsonrpc": "2.0", "id": id, "method": "showValue", "params": show_req}),
    )
    .expect("send showValue");
    let show_val: Value = read_json_frame(reader).expect("read").expect("showValue");
    let parsed_show: AttachShowValueResponse =
        serde_json::from_value(show_val["result"].clone()).expect("parse show");
    assert_eq!(
        parsed_show.value,
        Some(PrintableValue::Number(expected.to_owned()))
    );
}

fn assert_fuel_and_capability_sandbox(stream: &mut TcpStream, reader: &mut BufReader<TcpStream>) {
    let loop_prog = make_infinite_loop_program("Repl.P1", "it");
    let loop_entry = Name::new("Repl.P1", "it");
    let verified = prepare_client_bytecode(&loop_prog, &loop_entry, &BTreeSet::new())
        .expect("verify loop bytecode");
    assert!(verified);
    let eval_loop = AttachEvalRequest {
        compiler_hash: hash_to_hex(&compiler_hash()),
        memory_ir_hash: hash_to_hex(&memory_ir_hash()),
        module: "Repl.P1".to_owned(),
        entry: loop_entry,
        program_b64: encode_cbor_b64(&loop_prog).expect("cbor"),
        bytecode_verified: verified,
        interface_b64: None,
        kind: AttachEvalKind::Expression {
            await_task: false,
            show_fn: None,
            value_type_b64: None,
        },
        limits: PrintLimits::default(),
    };
    write_json_frame(
        stream,
        &json!({"jsonrpc": "2.0", "id": 3, "method": "eval", "params": eval_loop}),
    )
    .expect("send loop eval");
    let loop_resp: Value = read_json_frame(reader).expect("read").expect("loop");
    assert!(
        loop_resp.get("result").is_some(),
        "unexpected loop error frame: {loop_resp}"
    );
    let parsed_loop: AttachEvalResponse =
        serde_json::from_value(loop_resp["result"].clone()).expect("parse loop");
    assert!(
        matches!(
            parsed_loop.outcome,
            AttachEvalOutcomeWire::LimitExceeded { ref kind, .. } if kind == "fuel"
        ),
        "expected fuel limit exceeded, got: {:?}",
        parsed_loop.outcome
    );

    let env_prog = make_env_program("Repl.P2", "it");
    let eval_env = AttachEvalRequest {
        compiler_hash: hash_to_hex(&compiler_hash()),
        memory_ir_hash: hash_to_hex(&memory_ir_hash()),
        module: "Repl.P2".to_owned(),
        entry: Name::new("Repl.P2", "it"),
        program_b64: encode_cbor_b64(&env_prog).expect("cbor"),
        bytecode_verified: true,
        interface_b64: None,
        kind: AttachEvalKind::Expression {
            await_task: false,
            show_fn: None,
            value_type_b64: None,
        },
        limits: PrintLimits::default(),
    };
    write_json_frame(
        stream,
        &json!({"jsonrpc": "2.0", "id": 4, "method": "eval", "params": eval_env}),
    )
    .expect("send env eval");
    let env_resp: Value = read_json_frame(reader).expect("read").expect("env");
    let parsed_env: AttachEvalResponse =
        serde_json::from_value(env_resp["result"].clone()).expect("parse env");
    assert!(
        matches!(
            parsed_env.outcome,
            AttachEvalOutcomeWire::CapabilityDenied { ref capability, .. } if capability == "env"
        ),
        "expected env capability denial, got: {:?}",
        parsed_env.outcome
    );
}

fn assert_hot_swap_updates_value(stream: &mut TcpStream, reader: &mut BufReader<TcpStream>) {
    let swap_prog = make_int_program("App.Main", "secret_num", 999_999);
    let swap_payload = AttachSwapPayload {
        incoming: swap_prog,
        targets: vec![(Name::new("App.Main", "secret_num"), None, None)],
        updated_interfaces: Vec::new(),
        eager_initialize: true,
    };
    let swap_req = AttachHotSwapRequest {
        compiler_hash: hash_to_hex(&compiler_hash()),
        memory_ir_hash: hash_to_hex(&memory_ir_hash()),
        swap_b64: Some(encode_cbor_b64(&swap_payload).expect("cbor")),
        migration_b64: None,
        commit_interface_b64: None,
        alias_global: None,
    };
    write_json_frame(
        stream,
        &json!({"jsonrpc": "2.0", "id": 5, "method": "hotSwap", "params": swap_req}),
    )
    .expect("send hotSwap");
    let swap_resp: Value = read_json_frame(reader).expect("read").expect("swap");
    let parsed_swap: AttachHotSwapResponse =
        serde_json::from_value(swap_resp["result"].clone()).expect("parse swap");
    assert_eq!(
        parsed_swap.swapped_bindings,
        vec![Name::new("App.Main", "secret_num")]
    );
    assert!(parsed_swap.bytecode_verified);
    assert_show_int(stream, reader, 6, "999999");
}

#[test]
fn interrupt_method_cancels_inflight_attach_eval_without_stopping_vm_session() {
    let attach_sandbox = SandboxConfig {
        capabilities: CapabilitySet::pure(),
        limits: ResourceLimits::unlimited().with_fuel(u64::MAX / 2),
    };
    let config = AttachConfig::tcp("127.0.0.1:0", None).with_sandbox(attach_sandbox);
    let server = AttachServer::bind(config).expect("bind server");
    let (addr, token_path) = server.endpoint().tcp_info().expect("tcp");
    let token = fs::read_to_string(token_path)
        .expect("token")
        .trim()
        .to_owned();

    let mut session = VmSession::new();
    let base_prog = make_int_program("App.Main", "alive", 77);
    let _ = session.eval_declarations(
        &base_prog,
        "App.Main",
        &[Name::new("App.Main", "alive")],
        None,
        None,
    );

    let stop = Arc::new(AtomicBool::new(false));
    let stop_bg = Arc::clone(&stop);
    let client_thread = thread::spawn(move || {
        let _guard = StopOnDrop(stop_bg);
        let mut stream = TcpStream::connect(addr).expect("connect");
        write_json_frame(
            &mut stream,
            &json!({"jsonrpc": "2.0", "id": 1, "method": "auth", "params": {"token": token}}),
        )
        .expect("send auth");
        let mut reader = BufReader::new(stream.try_clone().expect("clone"));
        let _: Value = read_json_frame(&mut reader).expect("read").expect("auth");

        let loop_prog = make_infinite_loop_program("Repl.Spin", "it");
        let loop_entry = Name::new("Repl.Spin", "it");
        let eval_loop = AttachEvalRequest {
            compiler_hash: hash_to_hex(&compiler_hash()),
            memory_ir_hash: hash_to_hex(&memory_ir_hash()),
            module: "Repl.Spin".to_owned(),
            entry: loop_entry,
            program_b64: encode_cbor_b64(&loop_prog).expect("cbor"),
            bytecode_verified: true,
            interface_b64: None,
            kind: AttachEvalKind::Expression {
                await_task: false,
                show_fn: None,
                value_type_b64: None,
            },
            limits: PrintLimits::default(),
        };
        write_json_frame(
            &mut stream,
            &json!({"jsonrpc": "2.0", "id": 2, "method": "eval", "params": eval_loop}),
        )
        .expect("send spin eval");

        thread::sleep(Duration::from_millis(30));
        write_json_frame(
            &mut stream,
            &json!({"jsonrpc": "2.0", "method": "interrupt", "params": {}}),
        )
        .expect("send out-of-band interrupt");

        let spin_resp: Value = read_json_frame(&mut reader).expect("read").expect("spin");
        assert!(
            spin_resp.get("result").is_some(),
            "unexpected spin error frame: {spin_resp}"
        );
        let parsed_spin: AttachEvalResponse =
            serde_json::from_value(spin_resp["result"].clone()).expect("parse spin");
        assert!(
            matches!(
                parsed_spin.outcome,
                AttachEvalOutcomeWire::Interrupted { .. }
            ),
            "expected Interrupted outcome, got: {:?}",
            parsed_spin.outcome
        );

        let show_req = AttachShowValueRequest {
            module: "App.Main".to_owned(),
            name: "alive".to_owned(),
            limits: PrintLimits::default(),
        };
        write_json_frame(
            &mut stream,
            &json!({"jsonrpc": "2.0", "id": 3, "method": "showValue", "params": show_req}),
        )
        .expect("send showValue");
        let show_val: Value = read_json_frame(&mut reader).expect("read").expect("alive");
        let parsed_show: AttachShowValueResponse =
            serde_json::from_value(show_val["result"].clone()).expect("parse alive");
        assert_eq!(
            parsed_show.value,
            Some(PrintableValue::Number("77".to_owned()))
        );
    });

    while !stop.load(Ordering::Acquire) {
        if session.service_attach_pending(&server, Some("App.Main")) == 0 {
            thread::sleep(Duration::from_millis(2));
        }
    }
    client_thread.join().expect("client thread");
    session.shutdown().expect("clean heap shutdown");
}

#[derive(Debug, Default)]
struct NullSink;

impl ConsoleSink for NullSink {
    fn write_stdout(&mut self, _text: &str) {}
    fn write_stderr(&mut self, _text: &str) {}
}

#[test]
fn attach_save_image_returns_verified_warm_image_runnable_on_engine_and_native() {
    let config = AttachConfig::tcp("127.0.0.1:0", None);
    let server = AttachServer::bind(config).expect("bind server");
    let (addr, token_path) = server.endpoint().tcp_info().expect("tcp");
    let token = fs::read_to_string(token_path)
        .expect("token")
        .trim()
        .to_owned();

    let mut session = VmSession::new();
    let main_prog = make_int_program("App.Main", "main", 99);
    let _ = session.eval_declarations(
        &main_prog,
        "App.Main",
        &[Name::new("App.Main", "main")],
        None,
        None,
    );

    let stop = Arc::new(AtomicBool::new(false));
    let stop_client = Arc::clone(&stop);
    let client_thread = thread::spawn(move || {
        let _guard = StopOnDrop(stop_client);
        let mut stream = TcpStream::connect(addr).expect("connect");
        let mut reader = BufReader::new(stream.try_clone().expect("clone"));
        write_json_frame(
            &mut stream,
            &json!({"jsonrpc": "2.0", "id": 1, "method": "auth", "params": {"token": token}}),
        )
        .expect("auth");
        let _: Value = read_json_frame(&mut reader).expect("read").expect("ack");

        write_json_frame(
            &mut stream,
            &json!({"jsonrpc": "2.0", "id": 2, "method": "saveImage", "params": {}}),
        )
        .expect("send saveImage");
        let reply: Value = read_json_frame(&mut reader)
            .expect("read")
            .expect("saveImage reply");
        assert!(reply.get("error").is_none(), "saveImage failed: {reply}");
        let parsed: AttachSaveImageResponse =
            serde_json::from_value(reply["result"].clone()).expect("parse saveImage response");
        assert_eq!(parsed.entry, Some(Name::new("App.Main", "main")));
        assert!(parsed.global_count >= 1);
        let bytes = decode_bytes_b64(&parsed.image_b64, "saveImage.image").expect("base64");
        let image = verify_image_bytes(&bytes).expect("verify saved image");
        let entry = Name::new("App.Main", "main");
        for tier in ["engine", "native code"] {
            let mut heap = Heap::new();
            let mut sink = NullSink;
            let report = if tier == "engine" {
                execute_image_main_engine_with_sink(
                    &mut heap,
                    &image,
                    &entry,
                    u64::MAX,
                    HostMode::Deterministic,
                    Vec::new(),
                    &mut sink,
                )
            } else {
                execute_image_main_native_with_sink(
                    &mut heap,
                    &image,
                    &entry,
                    u64::MAX,
                    HostMode::Deterministic,
                    Vec::new(),
                    &mut sink,
                )
            }
            .expect("run saved image");
            assert!(matches!(
                report.outcome,
                ProgramOutcome::Returned(VmValue::Int(99))
            ));
            if let ProgramOutcome::Returned(val) = report.outcome {
                heap.drop_value(val).expect("drop");
            }
            heap.finish().expect("zero leaks");
        }
    });

    while !stop.load(Ordering::Acquire) {
        if session.service_attach_pending(&server, Some("App.Main")) == 0 {
            thread::sleep(Duration::from_millis(2));
        }
    }
    client_thread.join().expect("client thread");
    session.shutdown().expect("clean heap shutdown");
}
