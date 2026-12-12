//! The browser REPL's debugger on the VM's side, driven as the worker
//! drives it: commands, stops, frames and phrases run in a frame.

use std::slice;

use base64::Engine as _;
use base64::engine::general_purpose::STANDARD as BASE64;
use flick_core::ir::memory::Name;
use flick_core::repl::lower_compilation;
use serde_json::{Value, json};

use crate::repl_tests::TestDriver;

fn command(driver: &mut TestDriver, input: &str) -> Value {
    let raw = driver.vm.debug_command(input);
    serde_json::from_str(&raw).expect("debug_command JSON")
}

fn text(driver: &mut TestDriver, input: &str) -> String {
    let answer = command(driver, input);
    assert_eq!(answer["ok"], true, "{answer}");
    answer["text"].as_str().expect("text").to_owned()
}

/// Steps the paused phrase on to its next stop or its outcome.
fn resume(driver: &mut TestDriver, input: &str) -> Value {
    assert_eq!(command(driver, input)["resume"], true);
    loop {
        let stepped: Value =
            serde_json::from_str(&driver.vm.step_phrase(2_000)).expect("step_phrase JSON");
        if stepped["status"] != "yielded" {
            return stepped;
        }
    }
}

fn in_frame(driver: &mut TestDriver, input: &str) -> Value {
    let function: Value =
        serde_json::from_str(&driver.vm.debug_frame_function(input)).expect("frame JSON");
    let source = function["source"].as_str().expect("source");
    let checked = (driver.core.check_view(source, None)).expect("a frame phrase checks");
    let entry = Name::new(&checked.module, "it");
    let lowered = lower_compilation(&checked.compilation, slice::from_ref(&entry), false)
        .expect("lower frame phrase");
    let mut cbor = Vec::new();
    ciborium::into_writer(&lowered.program, &mut cbor).expect("CBOR encode");
    let request = json!({
        "entry": { "module": entry.module, "name": entry.name },
        "names": function["names"],
    });
    let raw = driver
        .vm
        .debug_eval_in_frame(&BASE64.encode(&cbor), &request.to_string());
    serde_json::from_str(&raw).expect("frame outcome JSON")
}

#[test]
fn a_function_breakpoint_stops_each_call_and_a_phrase_sees_the_frame() {
    let mut driver = TestDriver::new(None);
    driver.eval("let rec fact n = if n <= 1 then 1 else n * fact (n - 1)");
    let sources: Vec<Value> = (driver.core.debug_sources())
        .map(|source| {
            let input = (source.input).map(|(file, runs)| json!({ "file": file, "runs": runs }));
            json!({ "file": source.file, "path": source.path, "starts": source.starts, "input": input })
        })
        .collect();
    driver
        .vm
        .debug_set_sources(&json!(sources).to_string())
        .expect("sources");
    assert_eq!(
        text(&mut driver, ":break Repl.P1.fact"),
        "breakpoint 1 at Repl.P1.fact"
    );
    assert!(driver.vm.debugging());

    let stop = driver.eval("fact 3");
    assert_eq!(stop["status"], "stopped", "{stop}");
    let report = stop["report"].as_str().expect("report");
    assert!(
        report.starts_with("stopped at breakpoint 1 in Repl.P1.fact (<repl:1>:1)\n  n = 3"),
        "{report}"
    );
    assert_eq!(
        driver.vm.debug_location().as_deref(),
        Some("Repl.P1.fact:1")
    );

    let stop = resume(&mut driver, ":continue");
    assert!(
        stop["report"]
            .as_str()
            .is_some_and(|r| r.contains("\n  n = 2")),
        "{stop}"
    );
    assert_eq!(in_frame(&mut driver, "n * 10")["wireValue"]["text"], "20");
    let stack = text(&mut driver, ":stack");
    assert_eq!(stack.lines().count(), 2, "{stack}");
    assert!(text(&mut driver, ":frame 1").contains("\n  n = 3"));
    assert_eq!(in_frame(&mut driver, "n")["wireValue"]["text"], "3");

    assert_eq!(text(&mut driver, ":breaks"), "1  at Repl.P1.fact");
    assert_eq!(text(&mut driver, ":delete 1"), "deleted breakpoint 1");
    let done = resume(&mut driver, ":continue");
    assert_eq!(done["status"], "completed", "{done}");
    assert_eq!(done["outcome"]["wireValue"]["text"], "6");
    assert_eq!(driver.vm.debug_location(), None);
    assert!(!driver.vm.debugging());
    let paused = command(&mut driver, ":locals");
    assert_eq!(paused["message"], "no phrase is paused");
}

#[test]
fn abort_ends_the_paused_phrase_and_forgets_where_it_stopped() {
    let mut driver = TestDriver::new(None);
    driver.eval("let rec fact n = if n <= 1 then 1 else n * fact (n - 1)");
    text(&mut driver, ":break Repl.P1.fact");
    assert_eq!(driver.eval("fact 2")["status"], "stopped");
    assert_eq!(command(&mut driver, ":abort")["abort"], true);
    let outcome: Value = serde_json::from_str(&driver.vm.abandon()).expect("abandon JSON");
    assert_eq!(outcome["kind"], "interrupted", "{outcome}");
    assert_eq!(driver.vm.debug_location(), None);
    assert!(!driver.vm.has_active_eval());
}
