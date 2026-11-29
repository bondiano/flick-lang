//! End-to-end native unit tests for [`crate::repl::ReplVmSession`] driving real
//! Flick REPL phrases compiled via `flick_core::repl::Session` and CBOR memory IR.

use std::mem;
use std::slice;
use std::sync::{Arc, Mutex};

use base64::Engine as _;
use base64::engine::general_purpose::STANDARD as BASE64;
use flick_core::iface::Namespace;
use flick_core::ir::memory::{Name, Program};
use flick_core::repl::{HandlerStyle, Session as CoreSession, lower_compilation};
use flick_vm::sandbox::{MockWallClock, WallClock};
use flick_vm::stdlib::{HostCallbacks, HostFetchRequest, HostFetchResponse};
use serde_json::{Value, json};

use crate::repl::ReplVmSession;

#[derive(Debug, Default)]
struct RecordingHost {
    stdout: Arc<Mutex<String>>,
    stderr: Arc<Mutex<String>>,
    fetch_calls: Arc<Mutex<Vec<String>>>,
}

impl HostCallbacks for RecordingHost {
    fn write_stdout(&mut self, text: &str) {
        self.stdout.lock().expect("stdout lock").push_str(text);
    }

    fn write_stderr(&mut self, text: &str) {
        self.stderr.lock().expect("stderr lock").push_str(text);
    }

    fn current_time_millis(&mut self) -> Option<f64> {
        Some(1_700_000_000_000.0)
    }

    fn monotonic_time_nanos(&mut self) -> Option<u128> {
        Some(42_000_000)
    }

    fn random_next(&mut self) -> Option<f64> {
        Some(0.25)
    }

    fn fetch(&mut self, req: &HostFetchRequest) -> Result<HostFetchResponse, String> {
        self.fetch_calls
            .lock()
            .expect("fetch lock")
            .push(req.url.clone());
        Ok(HostFetchResponse {
            status: 200,
            headers: vec![("content-type".to_owned(), "text/plain".to_owned())],
            body: b"browser-ok".to_vec(),
        })
    }
}

fn encode_program_b64(program: &Program) -> String {
    let mut buf = Vec::new();
    ciborium::into_writer(program, &mut buf).expect("CBOR encode");
    BASE64.encode(&buf)
}

fn name_json(n: &Name) -> Value {
    json!({ "module": n.module, "name": n.name })
}

struct TestDriver {
    core: CoreSession,
    vm: ReplVmSession,
}

impl TestDriver {
    fn new(config_json: Option<&str>) -> Self {
        Self {
            core: CoreSession::with_target("vm"),
            vm: ReplVmSession::new_native(config_json).expect("create ReplVmSession"),
        }
    }

    fn eval(&mut self, input: &str) -> Value {
        self.eval_with_limits(input, None)
    }

    fn eval_with_limits(&mut self, input: &str, limits: Option<&Value>) -> Value {
        let accepted = self.core.enter(input).unwrap_or_else(|diags| {
            panic!("phrase `{input}` failed to typecheck: {diags:?}");
        });
        let module = accepted.phrase.module.clone();
        if let Some(plan) = &accepted.let_bang {
            let rhs = Name::new(&module, &plan.rhs_binding);
            let val = Name::new(&module, &plan.val_binding);
            let binders: Vec<Name> = plan.binders.iter().map(|b| Name::new(&module, b)).collect();
            let mut entries = vec![rhs.clone()];
            entries.extend(binders.iter().cloned());
            let lowered =
                lower_compilation(&accepted.compilation, &entries, false).expect("lower let_bang");
            let cbor_b64 = encode_program_b64(&lowered.program);
            let req = json!({
                "kind": "let_bang",
                "module": module,
                "root": lowered.root.as_ref().map(name_json),
                "await_task": accepted.is_task,
                "limits": limits,
                "let_bang": {
                    "rhs_entry": name_json(&rhs),
                    "val_entry": name_json(&val),
                    "binder_entries": binders.iter().map(name_json).collect::<Vec<_>>(),
                },
            });
            return self.run_cooperative(&cbor_b64, &req);
        }
        if accepted.expression {
            let entry = Name::new(&module, "it");
            let show_entry = accepted.show_fn.as_deref().map(|n| Name::new(&module, n));
            let mut entries = vec![entry.clone()];
            if let Some(sf) = show_entry.as_ref() {
                entries.push(sf.clone());
            }
            let lowered = lower_compilation(&accepted.compilation, &entries, false)
                .expect("lower expression");
            let cbor_b64 = encode_program_b64(&lowered.program);
            let req = json!({
                "kind": "expression",
                "module": module,
                "entry": name_json(&entry),
                "show_entry": show_entry.as_ref().map(name_json),
                "root": lowered.root.as_ref().map(name_json),
                "await_task": accepted.is_task,
                "limits": limits,
            });
            return self.run_cooperative(&cbor_b64, &req);
        }
        let entries: Vec<Name> = accepted
            .phrase
            .names
            .iter()
            .filter(|e| e.entity.module == module && e.entity.namespace == Namespace::Value)
            .map(|e| Name::new(&module, &e.entity.name))
            .collect();
        if entries.is_empty() {
            return json!({ "kind": "declaration", "stdout": "" });
        }
        let lowered =
            lower_compilation(&accepted.compilation, &entries, false).expect("lower decls");
        let cbor_b64 = encode_program_b64(&lowered.program);
        let entries_json = json!(entries.iter().map(name_json).collect::<Vec<_>>()).to_string();
        let root_json = lowered.root.as_ref().map(|r| name_json(r).to_string());
        let raw = self
            .vm
            .eval_declarations(&cbor_b64, &module, &entries_json, root_json);
        serde_json::from_str(&raw).expect("valid decl outcome JSON")
    }

    fn run_cooperative(&mut self, cbor_b64: &str, req: &Value) -> Value {
        let started: Value =
            serde_json::from_str(&self.vm.start_phrase(cbor_b64, &req.to_string()))
                .expect("start_phrase JSON");
        if started["ok"] != Value::Bool(true) {
            return started["outcome"].clone();
        }
        loop {
            let stepped: Value =
                serde_json::from_str(&self.vm.step_phrase(2_000)).expect("step_phrase JSON");
            match stepped["status"].as_str() {
                Some("yielded") => {}
                Some("completed") => return stepped["outcome"].clone(),
                _ => return stepped,
            }
        }
    }

    fn handle(&mut self, expr: &str) -> Value {
        let accepted = self.core.enter_handle(expr).expect("enter_handle");
        let entry = Name::new(&accepted.phrase.module, &accepted.global_name);
        let lowered = lower_compilation(&accepted.compilation, slice::from_ref(&entry), false)
            .expect("lower handle");
        let cbor_b64 = encode_program_b64(&lowered.program);
        let style_json = match accepted.style {
            HandlerStyle::Thunk { returns_task } => {
                json!({ "kind": "thunk", "returns_task": returns_task })
            }
            HandlerStyle::Task { returns_task } => {
                json!({ "kind": "task", "returns_task": returns_task })
            }
        };
        let raw = self.vm.install_handler(
            &cbor_b64,
            &name_json(&entry).to_string(),
            lowered.root.as_ref().map(|r| name_json(r).to_string()),
            &style_json.to_string(),
            &json!(accepted.handled_effects).to_string(),
        );
        serde_json::from_str(&raw).expect("install_handler JSON")
    }

    fn provide(&mut self, expr: &str) -> Value {
        let accepted = self.core.enter_provide(expr).expect("enter_provide");
        let entry = Name::new(&accepted.phrase.module, &accepted.global_name);
        let lowered = lower_compilation(&accepted.compilation, slice::from_ref(&entry), false)
            .expect("lower provide");
        let cbor_b64 = encode_program_b64(&lowered.program);
        let raw = self.vm.install_layer(
            &cbor_b64,
            &name_json(&entry).to_string(),
            lowered.root.as_ref().map(|r| name_json(r).to_string()),
            &json!(accepted.provided_services).to_string(),
        );
        serde_json::from_str(&raw).expect("install_layer JSON")
    }
}

#[test]
fn live_ref_counter_persists_across_phrases_and_extracts_let_bang_binders() {
    let mut d = TestDriver::new(None);
    let lb = d.eval("let! c = Ref.make 0");
    assert_eq!(lb["kind"], "letBang");
    assert_eq!(lb["binders"][0]["name"], "c");
    assert_eq!(lb["binders"][0]["wireValue"]["kind"], "ref");
    assert_eq!(lb["binders"][0]["wireValue"]["inner"]["text"], "0");

    assert_eq!(d.eval("Ref.update c (fun n -> n + 1)")["kind"], "value");
    let v1 = d.eval("Ref.get c");
    assert_eq!(v1["kind"], "value");
    assert_eq!(v1["wireValue"], json!({ "kind": "number", "text": "1" }));

    assert_eq!(d.eval("Ref.update c (fun n -> n + 1)")["kind"], "value");
    let v2 = d.eval("Ref.get c");
    assert_eq!(v2["wireValue"], json!({ "kind": "number", "text": "2" }));

    d.vm.shutdown_native().expect("zero leaked heap slots");
}

#[test]
fn fuel_limit_stops_infinite_recursion_and_preserves_live_heap() {
    let mut d = TestDriver::new(Some(r#"{ "fuel": 5000, "maxStackDepth": 4096 }"#));
    assert_eq!(d.eval("let! c = Ref.make 41")["kind"], "letBang");
    assert_eq!(
        d.eval("spin : Int -> Int\nlet rec spin n = spin (n + 1)")["kind"],
        "declaration"
    );

    let runaway = d.eval("spin 0");
    assert_eq!(runaway["kind"], "limitExceeded");
    assert_eq!(runaway["limit"], "fuel");
    d.core.rollback_last();

    // Live Ref heap survived the runaway phrase intact.
    assert_eq!(d.eval("Ref.update c (fun n -> n + 1)")["kind"], "value");
    let live = d.eval("Ref.get c");
    assert_eq!(live["wireValue"], json!({ "kind": "number", "text": "42" }));

    d.vm.shutdown_native().expect("zero leaked heap slots");
}

#[test]
fn wall_time_limit_stops_runaway_phrase_and_preserves_session() {
    let clock = Arc::new(MockWallClock::new(100));
    let mut d = TestDriver::new(Some(r#"{ "fuel": 500000, "wallTimeMs": 50 }"#));
    d.vm.set_wall_clock(Arc::clone(&clock) as Arc<dyn WallClock>);

    assert_eq!(d.eval("let! x = task { 7 }")["kind"], "letBang");
    assert_eq!(
        d.eval("loop : Int -> Int\nlet rec loop n = loop (n + 1)")["kind"],
        "declaration"
    );

    let accepted = d.core.enter("loop 0").expect("enter loop");
    let entry = Name::new(&accepted.phrase.module, "it");
    let lowered = lower_compilation(&accepted.compilation, slice::from_ref(&entry), false)
        .expect("lower loop");
    let cbor_b64 = encode_program_b64(&lowered.program);
    let req = json!({
        "kind": "expression",
        "module": accepted.phrase.module,
        "entry": name_json(&entry),
        "root": lowered.root.as_ref().map(name_json),
        "await_task": false,
    });
    let started: Value =
        serde_json::from_str(&d.vm.start_phrase(&cbor_b64, &req.to_string())).expect("start");
    assert_eq!(started["ok"], Value::Bool(true));

    let first: Value = serde_json::from_str(&d.vm.step_phrase(500)).expect("step 1");
    assert_eq!(first["status"], "yielded");

    // Advance wall clock past the 50ms deadline before the next slice.
    clock.advance(100);
    let second: Value = serde_json::from_str(&d.vm.step_phrase(500)).expect("step 2");
    assert_eq!(second["status"], "completed");
    assert_eq!(second["outcome"]["kind"], "limitExceeded");
    assert_eq!(second["outcome"]["limit"], "wall_time");
    d.core.rollback_last();

    let after = d.eval("x + 1");
    assert_eq!(after["wireValue"], json!({ "kind": "number", "text": "8" }));
    d.vm.shutdown_native().expect("zero leaked heap slots");
}

#[test]
fn heap_cap_stops_runaway_allocation_and_preserves_session() {
    let mut d = TestDriver::new(Some(r#"{ "heapBytes": 16384, "fuel": 500000 }"#));
    assert_eq!(d.eval("let base = 10")["kind"], "declaration");
    assert_eq!(
        d.eval(
            "grow : Int -> List Int -> List Int\nlet rec grow n acc = if n == 0 then acc else grow (n - 1) (List.append [n] acc)"
        )["kind"],
        "declaration"
    );
    let oom = d.eval("grow 5000 []");
    assert_eq!(oom["kind"], "limitExceeded");
    assert_eq!(oom["limit"], "heap_memory");
    d.core.rollback_last();

    let survived = d.eval("base + 5");
    assert_eq!(
        survived["wireValue"],
        json!({ "kind": "number", "text": "15" })
    );
    d.vm.shutdown_native().expect("zero leaked heap slots");
}

#[test]
fn browser_host_streams_console_allows_clock_random_and_gates_fetch_and_fs() {
    let stdout = Arc::new(Mutex::new(String::new()));
    let stderr = Arc::new(Mutex::new(String::new()));
    let fetch_calls = Arc::new(Mutex::new(Vec::new()));
    let host = RecordingHost {
        stdout: Arc::clone(&stdout),
        stderr: Arc::clone(&stderr),
        fetch_calls: Arc::clone(&fetch_calls),
    };

    let mut d = TestDriver::new(None);
    d.vm.set_native_host_callbacks(Some(Box::new(host)));

    // Console output streams via host callbacks.
    let printed = d.eval(r#"Host.Console.stdout_line "hello browser""#);
    assert_eq!(printed["kind"], "value");
    assert_eq!(stdout.lock().expect("lock").as_str(), "hello browser\n");

    // Browser clock and random are allowed by default.
    let ts = d.eval("Host.Clock.current_time_millis ()");
    assert_eq!(ts["kind"], "value");
    assert_eq!(
        ts["wireValue"],
        json!({ "kind": "number", "text": "1700000000000.0" })
    );

    let rnd = d.eval("Host.Random.next ()");
    assert_eq!(rnd["kind"], "value");
    assert_eq!(
        rnd["wireValue"],
        json!({ "kind": "number", "text": "0.25" })
    );

    // `env` and `fs` are denied in the browser sandbox.
    let env_denied = d.eval(r#"Host.Environment.env "HOME""#);
    assert_eq!(env_denied["kind"], "capabilityDenied");
    assert_eq!(env_denied["capability"], "env");
    d.core.rollback_last();

    let fs_denied = d.eval(r#"FileSystem.read_file_string "/etc/hosts""#);
    assert_eq!(fs_denied["kind"], "capabilityDenied");
    assert_eq!(fs_denied["capability"], "fs");
    d.core.rollback_last();

    // `fetch` (`net`) is OFF by default and surfaces as capability denied.
    assert!(!d.vm.fetch_enabled());
    let denied_fetch = d.vm.host_fetch_native(r#"{"url":"https://example.test"}"#);
    assert!(
        denied_fetch.is_err(),
        "fetch must be denied while net capability is off"
    );

    // Explicitly enabling `fetch` grants Capability::Net and invokes the callback.
    d.vm.set_fetch_enabled(true);
    assert!(d.vm.fetch_enabled());
    let ok_fetch =
        d.vm.host_fetch_native(r#"{"url":"https://example.test"}"#)
            .expect("fetch allowed after explicit grant");
    assert_eq!(ok_fetch["status"], 200);
    assert_eq!(ok_fetch["bodyText"], "browser-ok");
    assert_eq!(
        fetch_calls.lock().expect("lock").as_slice(),
        ["https://example.test"]
    );

    d.vm.shutdown_native().expect("zero leaked heap slots");
}

#[test]
fn explicit_show_wins_and_truncation_matches_cli() {
    let mut d = TestDriver::new(None);
    assert_eq!(d.eval("type Box = Box Int")["kind"], "declaration");
    assert_eq!(
        d.eval("instance Show Box =\n  let show (Box n) = \"Box#\" ++ show n")["kind"],
        "declaration"
    );
    let shown = d.eval("Box 9");
    assert_eq!(shown["kind"], "value");
    assert_eq!(
        shown["wireValue"],
        json!({ "kind": "shown", "text": "Box#9" })
    );

    // List truncation honors PrintLimits.
    let truncated = d.eval_with_limits(
        "[1, 2, 3, 4, 5]",
        Some(&json!({ "max_depth": 16, "max_list_items": 3, "max_record_fields": 64 })),
    );
    assert_eq!(truncated["kind"], "value");
    assert_eq!(truncated["wireValue"]["kind"], "list");
    assert_eq!(
        truncated["wireValue"]["items"].as_array().map(Vec::len),
        Some(3)
    );
    assert_eq!(truncated["wireValue"]["truncated"], 2);

    d.vm.shutdown_native().expect("zero leaked heap slots");
}

#[test]
fn handle_and_provide_persist_across_phrases() {
    let mut d = TestDriver::new(None);
    assert_eq!(
        d.eval("effect Ask =\n  ask : Unit ->{} Int")["kind"],
        "declaration"
    );
    let h = d.handle("fun body -> try body () with | Ask.ask () -> 99");
    assert_eq!(h["kind"], "declaration");
    let got = d.eval("Ask.ask ()");
    assert_eq!(got["kind"], "value");
    assert_eq!(got["wireValue"], json!({ "kind": "number", "text": "99" }));

    assert_eq!(
        d.eval("service Cfg =\n  port : Unit ->{} Int")["kind"],
        "declaration"
    );
    let p = d.provide("Layer.succeed Cfg { port = fun () -> 8080 }");
    assert_eq!(p["kind"], "declaration");
    let port = d.eval("Cfg.port ()");
    assert_eq!(port["kind"], "value");
    assert_eq!(
        port["wireValue"],
        json!({ "kind": "number", "text": "8080" })
    );

    d.vm.shutdown_native().expect("zero leaked heap slots");
}

#[test]
fn cooperative_abandon_interrupts_loop_cleanly_and_preserves_session() {
    let mut d = TestDriver::new(None);
    assert_eq!(d.eval("let! keep = Ref.make 123")["kind"], "letBang");
    assert_eq!(
        d.eval("loop : Int -> Int\nlet rec loop n = loop (n + 1)")["kind"],
        "declaration"
    );

    let accepted = d.core.enter("loop 0").expect("enter loop");
    let entry = Name::new(&accepted.phrase.module, "it");
    let lowered = lower_compilation(&accepted.compilation, slice::from_ref(&entry), false)
        .expect("lower loop");
    let cbor_b64 = encode_program_b64(&lowered.program);
    let req = json!({
        "kind": "expression",
        "module": accepted.phrase.module,
        "entry": name_json(&entry),
        "root": lowered.root.as_ref().map(name_json),
        "await_task": false,
    });
    let started: Value =
        serde_json::from_str(&d.vm.start_phrase(&cbor_b64, &req.to_string())).expect("start");
    assert_eq!(started["ok"], Value::Bool(true));

    let slice1: Value = serde_json::from_str(&d.vm.step_phrase(200)).expect("slice1");
    assert_eq!(slice1["status"], "yielded");
    assert!(d.vm.has_active_eval());

    let abandoned: Value = serde_json::from_str(&d.vm.abandon()).expect("abandon");
    assert_eq!(abandoned["kind"], "interrupted");
    assert!(!d.vm.has_active_eval());
    d.core.rollback_last();

    let after = d.eval("Ref.get keep");
    assert_eq!(after["kind"], "value");
    assert_eq!(
        after["wireValue"],
        json!({ "kind": "number", "text": "123" })
    );
    d.vm.shutdown_native().expect("zero leaked heap slots");
}

#[test]
fn image_save_and_load_round_trip_preserves_live_heap() {
    let mut d = TestDriver::new(None);
    assert_eq!(d.eval("let! c = Ref.make 10")["kind"], "letBang");
    assert_eq!(d.eval("Ref.update c (fun n -> n + 32)")["kind"], "value");
    let bytes = d.vm.save_image_native().expect("save_image");
    assert!(!bytes.is_empty());

    // Restore snapshot into a brand-new ReplVmSession and read the live Ref.
    let mut restored = ReplVmSession::new_native(None).expect("new ReplVmSession");
    let report = restored.load_image_native(&bytes).expect("load_image");
    assert!(
        report["restoredValues"].as_u64().unwrap_or(0) > 0,
        "snapshot should restore live persistent values"
    );

    // Swap restored VM into driver and evaluate a new phrase reading `c`.
    let old_vm = mem::replace(&mut d.vm, restored);
    drop(old_vm);
    let read = d.eval("Ref.get c");
    assert_eq!(read["kind"], "value");
    assert_eq!(read["wireValue"], json!({ "kind": "number", "text": "42" }));

    d.vm.shutdown_native().expect("zero leaked heap slots");
}
