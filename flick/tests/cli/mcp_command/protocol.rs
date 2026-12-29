//! The messages: what they may look like, and what no answer survives.

use super::*;

#[test]
fn a_version_is_the_asked_one_or_the_newest() {
    let dir = project("mcp_versions");
    let mut mcp = Mcp::spawn(&dir, &[]);
    for (asked, given) in [
        ("2025-06-18", "2025-06-18"),
        ("2024-11-05", "2024-11-05"),
        ("2999-01-01", "2025-11-25"),
    ] {
        let reply = mcp.request("initialize", &json!({ "protocolVersion": asked }));
        assert_eq!(reply["result"]["protocolVersion"], given);
        assert!(reply["result"]["capabilities"]["tools"].is_object());
    }
    mcp.close();
}

#[test]
fn a_bad_message_gets_an_error_and_the_next_one_an_answer() {
    let dir = project("mcp_malformed");
    let mut mcp = Mcp::start(&dir);
    for (line, id, code) in [
        ("{ not json", json!(null), -32700),
        ("\u{fffd}", json!(null), -32700),
        ("42", json!(null), -32600),
        ("[]", json!(null), -32600),
        (r#"{"id":7,"method":"ping"}"#, json!(7), -32600),
        (
            r#"{"jsonrpc":"2.0","id":null,"method":"ping"}"#,
            json!(null),
            -32600,
        ),
        (r#"{"jsonrpc":"2.0","id":"a"}"#, json!("a"), -32600),
        (
            r#"{"jsonrpc":"2.0","id":8,"method":"tools/run"}"#,
            json!(8),
            -32601,
        ),
        (
            r#"{"jsonrpc":"2.0","id":9,"method":"tools/call"}"#,
            json!(9),
            -32602,
        ),
        (
            r#"{"jsonrpc":"2.0","id":10,"method":"tools/call","params":{"name":"flick_fix"}}"#,
            json!(10),
            -32602,
        ),
    ] {
        mcp.write(&format!("{line}\n"));
        let reply = mcp.receive();
        assert_eq!(
            (&reply["id"], &reply["error"]["code"]),
            (&id, &code.into()),
            "{line}"
        );
    }
    // nobody waits for an answer to these
    mcp.write("\n");
    mcp.send(&json!({ "jsonrpc": "2.0", "method": "notifications/unknown" }));
    mcp.send(&json!({ "jsonrpc": "2.0", "id": 11, "result": {} }));
    let batch = [1, 2].map(|id| json!({ "jsonrpc": "2.0", "id": id, "method": "ping" }));
    mcp.send(&json!(batch));
    let replies = batch.map(|m| json!({ "jsonrpc": "2.0", "id": m["id"], "result": {} }));
    assert_eq!(mcp.receive(), json!(replies));
    mcp.close();
}

#[test]
fn wrong_arguments_are_an_answer_that_says_so() {
    let dir = project("mcp_arguments");
    let mut mcp = Mcp::start(&dir);
    for (tool, arguments, message) in [
        ("flick_hover", json!({}), "a target is"),
        ("flick_hover", json!([]), "as an object"),
        (
            "flick_hover",
            json!({ "path": STORE, "line": 1 }),
            "a target is",
        ),
        (
            "flick_hover",
            json!({ "path": STORE, "line": 0, "column": 1 }),
            "count from 1",
        ),
        (
            "flick_hover",
            json!({ "path": STORE, "line": "1", "column": 1 }),
            "invalid type",
        ),
        (
            "flick_hover",
            json!({ "symbol": "User", "limit": 1 }),
            "takes no `limit`",
        ),
        ("flick_buffer", json!({ "text": "" }), "needs a `path`"),
        (
            "flick_buffer",
            json!({ "path": "src", "text": "" }),
            "is a directory",
        ),
        (
            "flick_symbols",
            json!({ "path": STORE, "query": "" }),
            "not both",
        ),
    ] {
        let answer = mcp.call(tool, &arguments);
        assert_eq!(answer["outcome"], "invalid", "{answer:#}");
        let said = answer["diagnostics"][0]["message"]
            .as_str()
            .expect("message");
        assert!(said.contains(message), "{said}");
    }
    // a place that is not there is a missing target
    for (arguments, message) in [
        (
            json!({ "path": "src/App/Gone.fl", "line": 1, "column": 1 }),
            "no file",
        ),
        (
            json!({ "path": STORE, "line": 999, "column": 1 }),
            "has no 999:1",
        ),
        (
            json!({ "path": STORE, "line": 1, "column": 999 }),
            "has no 1:999",
        ),
        (
            json!({ "path": STORE, "line": 2, "column": 1 }),
            "nothing to answer about",
        ),
    ] {
        let answer = mcp.call("flick_hover", &arguments);
        assert_eq!(answer["outcome"], "missing", "{answer:#}");
        let said = answer["diagnostics"][0]["message"]
            .as_str()
            .expect("message");
        assert!(said.contains(message), "{said}");
    }
    mcp.close();
}

#[test]
fn a_cancelled_call_gets_no_reply() {
    let dir = project("mcp_cancelled");
    let mut mcp = Mcp::start(&dir);
    let call = |id: &str| {
        json!({ "jsonrpc": "2.0", "id": id, "method": "tools/call",
            "params": { "name": "flick_hover", "arguments": { "symbol": "dispatch" } } })
    };
    let cancel = |id: &str| {
        json!({ "jsonrpc": "2.0", "method": "notifications/cancelled",
            "params": { "requestId": id, "reason": "changed my mind" } })
    };
    // the first call waits for the analysis, the second for the first
    let lines = [
        call("first"),
        call("second"),
        cancel("first"),
        cancel("second"),
    ];
    mcp.write(&lines.map(|line| format!("{line}\n")).concat());
    // of a request that was answered or never made
    mcp.send(&cancel("other"));
    assert_eq!(mcp.request("ping", &json!({}))["result"], json!({}));
    assert!(mcp.hover("dispatch").contains("dispatch"));
    mcp.close();
}

#[test]
fn the_end_of_the_input_answers_what_was_asked() {
    let dir = project("mcp_piped");
    let mut mcp = Mcp::spawn(&dir, &[]);
    let call = json!({ "jsonrpc": "2.0", "id": 1, "method": "tools/call",
        "params": { "name": "flick_symbols", "arguments": {} } });
    mcp.send(&call);
    drop(mcp.input);
    let mut out = String::new();
    mcp.output.read_to_string(&mut out).expect("read");
    let reply: Value = serde_json::from_str(&out).expect("one reply");
    assert_eq!(reply["result"]["structuredContent"]["outcome"], "success");
    assert_eq!(mcp.child.wait().expect("exit").code(), Some(0));
    let log = fs::read_to_string(log_of(&dir)).expect("log");
    assert!(log.contains("answering agents"), "{log}");
}

#[test]
fn a_project_is_the_one_asked_for_or_none() {
    let dir = project("mcp_project");
    let elsewhere = dir.with_file_name("mcp_elsewhere");
    let _ = fs::remove_dir_all(&elsewhere);
    fs::create_dir_all(&elsewhere).expect("dirs");
    let mut mcp = Mcp::spawn(&elsewhere, &["--project", "../mcp_project"]);
    let found = mcp.ask("flick_definition", &json!({ "symbol": "dispatch" }));
    // a path outside the working directory is absolute, and can be asked
    let place = found["definitions"][0]["place"].clone();
    let path = place["path"].as_str().expect("path");
    assert!(Path::new(path).is_absolute(), "{path}");
    let target = json!({ "path": path, "line": place["line"], "column": place["column"] });
    assert_eq!(mcp.ask("flick_definition", &target), found);
    mcp.close();

    // a directory of loose files is its own root
    let loose = "module Loose exposing (one)\n\none : Int\nlet one = 1\n";
    fs::write(elsewhere.join("Loose.fl"), loose).expect("source");
    let mut mcp = Mcp::spawn(&elsewhere, &[]);
    let one = mcp.ask(
        "flick_hover",
        &json!({ "path": "Loose.fl", "line": 4, "column": 5 }),
    );
    assert!(
        one["markdown"]
            .as_str()
            .is_some_and(|m| m.contains("one : Int"))
    );
    mcp.close();

    let mut mcp = Mcp::spawn(&elsewhere, &["--project", "nowhere"]);
    assert_eq!(mcp.child.wait().expect("exit").code(), Some(2));
    let log = fs::read_to_string(log_of(&elsewhere)).expect("log");
    assert!(log.contains("FLICK-P008"), "{log}");
}
