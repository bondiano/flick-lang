//! Native unit tests for [`crate::repl::ReplVmSession::measure_alloc`].

use std::slice;

use base64::Engine as _;
use base64::engine::general_purpose::STANDARD as BASE64;
use flick_core::iface::Namespace;
use flick_core::ir::memory::{Name, Program};
use flick_core::repl::{Session as CoreSession, lower_compilation};
use serde_json::{Value, json};

use crate::repl::ReplVmSession;

fn encode_program_b64(program: &Program) -> String {
    let mut buf = Vec::new();
    ciborium::into_writer(program, &mut buf).expect("CBOR encode");
    BASE64.encode(&buf)
}

fn name_json(name: &Name) -> Value {
    json!({ "module": name.module, "name": name.name })
}

#[test]
fn measure_alloc_reports_exact_stats_without_mutating_session() {
    let mut core = CoreSession::with_target("vm");
    let mut vm = ReplVmSession::new(None).expect("vm session");

    // Declare `let test = 10 - 10` (exact scenario from bug report).
    let decl = core.enter("let test = 10 - 10").expect("enter decl");
    let entries: Vec<Name> = decl
        .phrase
        .names
        .iter()
        .filter(|e| e.entity.module == decl.phrase.module && e.entity.namespace == Namespace::Value)
        .map(|e| Name::new(&decl.phrase.module, &e.entity.name))
        .collect();
    let lowered_decl = lower_compilation(&decl.compilation, &entries, false).expect("lower decl");
    let decl_res: Value = serde_json::from_str(&vm.eval_declarations(
        &encode_program_b64(&lowered_decl.program),
        &decl.phrase.module,
        &serde_json::to_string(&entries.iter().map(name_json).collect::<Vec<_>>()).expect("json"),
        lowered_decl.root.as_ref().map(|r| name_json(r).to_string()),
    ))
    .expect("eval_declarations");
    assert_eq!(decl_res["kind"], "declaration", "{decl_res}");

    // Measure pure expression referencing the earlier declaration (`:alloc test`).
    let accepted = core.enter("test").expect("enter test");
    let entry = Name::new(&accepted.phrase.module, "it");
    let lowered =
        lower_compilation(&accepted.compilation, slice::from_ref(&entry), false).expect("lower");
    let cbor = encode_program_b64(&lowered.program);
    let req = json!({
        "entry": name_json(&entry),
        "root": lowered.root.as_ref().map(name_json),
        "await_task": false,
    });
    let report: Value =
        serde_json::from_str(&vm.measure_alloc(&cbor, &req.to_string())).expect("measure");
    core.rollback_last();

    assert_eq!(report["outcome"]["kind"], "value", "{report}");
    assert_eq!(
        report["outcome"]["wireValue"],
        json!({ "kind": "number", "text": "0" })
    );
    assert_eq!(report["stats"]["allocations"], 0);
    assert_eq!(report["stats"]["leaked_objects"], 0);
    assert_eq!(report["leak_check_error"], Value::Null);

    // Measure an allocating list expression and verify zero leaks.
    let accepted_list = core.enter("[1, 2, 3]").expect("enter list");
    let entry_list = Name::new(&accepted_list.phrase.module, "it");
    let lowered_list = lower_compilation(
        &accepted_list.compilation,
        slice::from_ref(&entry_list),
        false,
    )
    .expect("lower list");
    let cbor_list = encode_program_b64(&lowered_list.program);
    let req_list = json!({
        "entry": name_json(&entry_list),
        "root": lowered_list.root.as_ref().map(name_json),
        "await_task": false,
    });
    let report_list: Value =
        serde_json::from_str(&vm.measure_alloc(&cbor_list, &req_list.to_string()))
            .expect("measure list");
    core.rollback_last();

    assert_eq!(report_list["outcome"]["kind"], "value", "{report_list}");
    assert!(
        report_list["stats"]["allocations"]
            .as_u64()
            .is_some_and(|n| n > 0),
        "{report_list}"
    );
    assert_eq!(report_list["stats"]["leaked_objects"], 0);
    assert_eq!(report_list["leak_check_error"], Value::Null);

    // Session state remains intact after ephemeral measurement.
    let accepted_after = core.enter("test + 7").expect("enter after");
    let entry_after = Name::new(&accepted_after.phrase.module, "it");
    let lowered_after = lower_compilation(
        &accepted_after.compilation,
        slice::from_ref(&entry_after),
        false,
    )
    .expect("lower after");
    let after_req = json!({
        "kind": "expression",
        "module": accepted_after.phrase.module,
        "entry": name_json(&entry_after),
        "root": lowered_after.root.as_ref().map(name_json),
        "await_task": false,
    });
    let started: Value = serde_json::from_str(&vm.start_phrase(
        &encode_program_b64(&lowered_after.program),
        &after_req.to_string(),
    ))
    .expect("start after");
    assert_eq!(started["ok"], Value::Bool(true));
    let stepped: Value = serde_json::from_str(&vm.step_phrase(50_000)).expect("step after");
    assert_eq!(stepped["status"], "completed");
    assert_eq!(
        stepped["outcome"]["wireValue"],
        json!({ "kind": "number", "text": "7" })
    );

    vm.shutdown_native().expect("zero leaked heap slots");
}
