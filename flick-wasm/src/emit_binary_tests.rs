//! Tests for IR cache reuse, packed binary blob transfer, and manual
//! `ComponentReply` JSON parsing on [`Session`].

use serde_json::Value;

use crate::Session;

const SOURCE: &str = "module Main exposing (answer, main)\n\nimport Host\nimport Platform\n// привет 😀\nanswer : String\nlet answer = \"first\"\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line answer\n";

fn json(text: &str) -> Value {
    serde_json::from_str(text).expect("JSON")
}

#[test]
fn update_keeps_ir_so_prepare_emit_and_emit_reuse_cache_without_recheck() {
    let mut session = Session::new();
    session.cache.borrow_mut().explain(true);

    let diags = json(&session.update(SOURCE));
    assert_eq!(diags, serde_json::json!([]));
    assert!(session.analysis.compilation.modules.is_empty());
    assert_eq!(
        session.cache.borrow().reasons(),
        [("Main".to_owned(), "source".to_owned())]
    );

    let prepared = json(&session.prepare_emit("debug", false));
    assert_eq!(prepared["status"], "ready");
    assert_eq!(
        session.cache.borrow().reasons(),
        [("Main".to_owned(), "reused".to_owned())],
        "prepare_emit after update must reuse cached IR with zero re-check/re-lower"
    );
    let _ = session.take_prepared_blob();
}

#[test]
fn prepare_emit_blob_and_finish_emit_with_bytes_validate_ranges() {
    let mut session = Session::new();
    assert_eq!(json(&session.update(SOURCE)), serde_json::json!([]));

    let prepared = json(&session.prepare_emit("debug", false));
    assert_eq!(prepared["status"], "ready", "{prepared}");
    assert_eq!(prepared["request"]["program"], serde_json::json!([]));

    let blob = session.take_prepared_blob();
    assert!(!blob.is_empty());
    assert!(
        session.take_prepared_blob().is_empty(),
        "second take_prepared_blob must return empty"
    );

    let prog_range = prepared["program_range"].as_array().expect("program_range");
    let prog_off = usize::try_from(prog_range[0].as_u64().expect("off")).expect("usize");
    let prog_len = usize::try_from(prog_range[1].as_u64().expect("len")).expect("usize");
    {
        let stored = session.prepared.borrow();
        let stored = stored.as_ref().expect("stored prepared state");
        assert_eq!(
            &blob[prog_off..prog_off + prog_len],
            stored.request.program.as_slice()
        );
        let input_ranges = prepared["input_ranges"].as_object().expect("input_ranges");
        assert_eq!(input_ranges.len(), stored.inputs.len());
        for (id, expected_bytes) in &stored.inputs {
            let range = input_ranges[id].as_array().expect("input range");
            let off = usize::try_from(range[0].as_u64().expect("off")).expect("usize");
            let len = usize::try_from(range[1].as_u64().expect("len")).expect("usize");
            assert_eq!(&blob[off..off + len], expected_bytes.as_slice());
        }
    }

    // Run the real JS backend to get valid artifacts, then pack them into an artifact_blob.
    let generated = {
        let stored = session.prepared.borrow();
        let stored = stored.as_ref().expect("stored prepared state");
        let backend = flick_backend_js::Javascript;
        let reserved_paths: Vec<String> =
            stored.shared_dts.iter().map(|a| a.path.clone()).collect();
        let deny_step = |_: &flick_backend::ToolchainStep| Err("denied".to_owned());
        let deny_launch = |_: &flick_backend::Launch| Err("denied".to_owned());
        let policy = flick_backend::Policy {
            toolchains: &[],
            environment: &[],
            reserved_paths: &reserved_paths,
            authorize_step: &deny_step,
            authorize_launch: &deny_launch,
            limits: flick_backend::Limits::default(),
        };
        flick_backend::generate(
            &backend,
            &stored.request,
            &policy,
            |id| stored.inputs.get(id).cloned(),
            false,
        )
        .expect("backend generates")
    };
    let mut raw_result = generated.result().clone();
    let mut artifact_blob = Vec::new();
    let mut artifact_ranges = Vec::new();
    for artifact in &mut raw_result.artifacts {
        let off = artifact_blob.len();
        let len = artifact.bytes.len();
        artifact_blob.extend_from_slice(&artifact.bytes);
        artifact.bytes.clear();
        artifact_ranges.push([off, len]);
    }
    let reply_json = serde_json::json!({
        "result": raw_result,
        "artifact_ranges": artifact_ranges,
        "status": "ok",
        "extra_ignored": { "nested": true },
    })
    .to_string();

    let finished =
        json(&session.finish_emit_with_bytes("debug", false, &reply_json, &artifact_blob));
    assert_eq!(finished["diagnostics"], serde_json::json!([]));
    assert!(finished["js"].is_string(), "{finished}");
    assert_eq!(finished["entry"], "flick-main.js");

    // Bounds mismatch and length mismatch must return FLICK-P013 without panicking.
    let _ = session.prepare_emit("debug", false);
    let _ = session.take_prepared_blob();
    let bad_oob = serde_json::json!({
        "status": "ok",
        "result": raw_result,
        "artifact_ranges": vec![[artifact_blob.len(), 10]; raw_result.artifacts.len()],
    })
    .to_string();
    let oob_out = json(&session.finish_emit_with_bytes("debug", false, &bad_oob, &artifact_blob));
    assert_eq!(oob_out["diagnostics"][0]["code"], "FLICK-P013", "{oob_out}");
    assert!(oob_out["js"].is_null());

    let _ = session.prepare_emit("debug", false);
    let _ = session.take_prepared_blob();
    let bad_len = serde_json::json!({
        "status": "ok",
        "result": raw_result,
        "artifact_ranges": [[0, 0]],
    })
    .to_string();
    let len_out = json(&session.finish_emit_with_bytes("debug", false, &bad_len, &artifact_blob));
    assert_eq!(len_out["diagnostics"][0]["code"], "FLICK-P013", "{len_out}");
    assert!(len_out["js"].is_null());
}

#[test]
fn component_reply_manual_parser_handles_key_order_unknown_fields_and_errors() {
    use crate::component::ComponentReply;

    // `"err"` with keys before `"status"` and unknown field.
    let err_reply = ComponentReply::from_json_str(
        r#"{"diagnostics":[{"code":"F011","severity":"Error","message":"bad","span":null,"notes":[]}],"ignored":42,"status":"err"}"#,
    )
    .expect("err reply parses");
    assert!(matches!(err_reply, ComponentReply::Err { .. }));

    // `"transport_error"`
    let transport =
        ComponentReply::from_json_str(r#"{"message":"worker crashed","status":"transport_error"}"#)
            .expect("transport_error parses");
    assert!(matches!(
        transport,
        ComponentReply::TransportError { message } if message == "worker crashed"
    ));

    // Malformed cases return Err rather than panicking.
    assert!(ComponentReply::from_json_str("[]").is_err());
    assert!(ComponentReply::from_json_str(r#"{"status":"unknown"}"#).is_err());
    assert!(ComponentReply::from_json_str(r#"{"status":"ok"}"#).is_err());
    assert!(ComponentReply::from_json_str(r#"{"status":null}"#).is_err());
    assert!(ComponentReply::from_json_str(r#"{"result":{}}"#).is_err());
    assert!(ComponentReply::from_json_str(r#"{"status":"err"}"#).is_err());
    assert!(ComponentReply::from_json_str(r#"{"status":"transport_error"}"#).is_err());
    assert!(
        ComponentReply::from_json_str(r#"{"status":"transport_error","message":123}"#).is_err()
    );
    assert!(
        ComponentReply::from_json_str(r#"{"status":"ok","result":{},"artifact_ranges":"bad"}"#)
            .is_err()
    );
    assert!(
        ComponentReply::from_json_str(r#"{"status":"ok","result":{"artifacts":[],"diagnostics":[],"runtime_dependencies":[]},"artifact_ranges":[[-1,2]]}"#)
            .is_err()
    );
    assert!(
        ComponentReply::from_json_str(r#"{"status":"ok","result":{"artifacts":[],"diagnostics":[],"runtime_dependencies":[]},"artifact_ranges":[[0]]}"#)
            .is_err()
    );
    assert!(
        ComponentReply::from_json_str(r#"{"status":"ok","result":{"artifacts":[],"diagnostics":[],"runtime_dependencies":[]},"artifact_ranges":[[0,1,2]]}"#)
            .is_err()
    );
}

#[test]
fn session_update_invalidate_and_overflow_artifact_range_are_safe() {
    let mut session = Session::new();
    assert_eq!(json(&session.update(SOURCE)), serde_json::json!([]));
    let ready1 = json(&session.prepare_emit("debug", false));
    assert_eq!(ready1["status"], "ready");
    assert!(!session.take_prepared_blob().is_empty());

    // Editing after prepare_emit invalidates pending prepared state.
    let changed = SOURCE.replace("first", "second");
    assert_eq!(json(&session.update(&changed)), serde_json::json!([]));
    let stale_fin = json(&session.finish_emit_with_bytes(
        "debug",
        false,
        r#"{"status":"ok","result":{"artifacts":[],"diagnostics":[],"runtime_dependencies":[]},"artifact_ranges":[]}"#,
        &[],
    ));
    assert_eq!(stale_fin["diagnostics"][0]["code"], "FLICK-P013");

    // Arithmetic overflow in artifact_ranges [usize::MAX, 1] returns FLICK-P013 without panicking.
    let ready2 = json(&session.prepare_emit("debug", false));
    assert_eq!(ready2["status"], "ready");
    let _ = session.take_prepared_blob();
    let overflow_reply = serde_json::json!({
        "status": "ok",
        "result": {
            "artifacts": [{ "id": "a", "path": "Main.js", "kind": "Source", "bytes": [] }],
            "diagnostics": [],
            "runtime_dependencies": []
        },
        "artifact_ranges": [[usize::MAX, 1]]
    })
    .to_string();
    let overflow_out =
        json(&session.finish_emit_with_bytes("debug", false, &overflow_reply, b"hi"));
    assert_eq!(overflow_out["diagnostics"][0]["code"], "FLICK-P013");

    // Broken update returns "done" with diagnostics and empty blob.
    let broken_diags = json(&session.update("module Main\nlet broken = 1 + \"x\"\n"));
    assert!(
        broken_diags
            .as_array()
            .expect("diags")
            .iter()
            .any(|d| d["severity"] == "error")
    );
    let broken_prep = json(&session.prepare_emit("debug", false));
    assert_eq!(broken_prep["status"], "done");
    assert!(session.take_prepared_blob().is_empty());
}
