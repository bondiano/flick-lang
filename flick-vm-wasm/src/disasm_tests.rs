//! Native unit tests for [`crate::disassemble_bytecode`] Tier-1 disassembly bridge.

use std::slice;

use base64::Engine as _;
use base64::engine::general_purpose::STANDARD as BASE64;
use flick_core::ir::memory::{Name, Program};
use flick_core::repl::{Session as CoreSession, lower_compilation};
use serde_json::{Value, from_str, json};

use crate::disassemble_bytecode;

fn encode_program_b64(program: &Program) -> String {
    let mut bytes = Vec::new();
    ciborium::into_writer(program, &mut bytes).expect("CBOR encode");
    BASE64.encode(bytes)
}

fn name_json(name: &Name) -> Value {
    json!({
        "module": name.module.as_str(),
        "name": name.name.as_str(),
    })
}

#[test]
fn disassemble_bytecode_returns_structured_view_and_rejects_bad_inputs() {
    let mut core = CoreSession::with_target("vm");
    core.enter("let sq n = n * n").expect("enter sq");
    let checked = core.check_view("sq 9 + 1", None).expect("check_view");
    let entry = Name::new(&checked.module, "it");
    let lowered =
        lower_compilation(&checked.compilation, slice::from_ref(&entry), false).expect("lower");
    let cbor_b64 = encode_program_b64(&lowered.program);
    let entry_json = name_json(&entry).to_string();
    let root_json = lowered.root.as_ref().map(|r| name_json(r).to_string());

    let res: Value = from_str(&disassemble_bytecode(
        &cbor_b64,
        &checked.module,
        &entry_json,
        root_json,
    ))
    .expect("valid JSON");
    assert_eq!(res["ok"], true, "{res}");
    assert_eq!(res["view"]["phrase_module"], checked.module);
    assert!(
        res["view"]["functions"]
            .as_array()
            .is_some_and(|fns| fns.len() >= 2),
        "{res}"
    );
    assert!(
        res["view"]["text_phrase"]
            .as_str()
            .is_some_and(|t| t.contains("fn f") && t.contains("slots=")),
        "{res}"
    );

    let bad: Value = from_str(&disassemble_bytecode(
        "not-valid-base64!!!",
        "Repl.P1",
        r#"{"module":"Repl.P1","name":"it"}"#,
        None,
    ))
    .expect("valid error JSON");
    assert_eq!(bad["ok"], false, "{bad}");
}
