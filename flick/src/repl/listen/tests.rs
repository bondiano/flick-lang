//! Unit tests for `flick repl --listen` JSON-RPC protocol, span mapping, and multi-client hub (`#1023`).

use std::path::PathBuf;
use std::sync::mpsc;
use std::time::Duration;
use std::{env, fs, process};

use serde_json::{Value, json};

use super::connect::{ConnectCommandRoute, parse_inspect_shortcut, route_connect_line};
use super::connect_stream::{format_diagnostic_line, format_state_line};
use super::handlers_spans::{extract_eval_source, map_structured_diag, resolve_cursor_offset};
use super::hub::{SessionHub, normalize_method};
use super::phrase::{extract_top_level_phrases, phrase_at_line};
use super::transport::{constant_time_eq, generate_bearer_token, spawn_tcp_client_for_test};
use super::{ListenTarget, PROTOCOL_VERSION, parse_listen_target};
use crate::repl::engine::StructuredDiag;

#[test]
fn parse_listen_target_supports_stdio_auto_unix_and_tcp() {
    assert_eq!(parse_listen_target(""), ListenTarget::Auto);
    assert_eq!(parse_listen_target("auto"), ListenTarget::Auto);
    assert_eq!(parse_listen_target("stdio"), ListenTarget::Stdio);
    assert_eq!(
        parse_listen_target("tcp"),
        ListenTarget::Tcp("127.0.0.1:0".to_owned())
    );
    assert_eq!(
        parse_listen_target("tcp:127.0.0.1:9999"),
        ListenTarget::Tcp("127.0.0.1:9999".to_owned())
    );
    assert_eq!(
        parse_listen_target("tcp://127.0.0.1:9000"),
        ListenTarget::Tcp("127.0.0.1:9000".to_owned())
    );
    assert_eq!(
        parse_listen_target("tcp:"),
        ListenTarget::Tcp("127.0.0.1:0".to_owned())
    );
    assert_eq!(
        parse_listen_target("tcp://"),
        ListenTarget::Tcp("127.0.0.1:0".to_owned())
    );
    assert_eq!(
        parse_listen_target("/tmp/demo.sock"),
        ListenTarget::Unix(PathBuf::from("/tmp/demo.sock"))
    );
}

#[test]
fn method_normalization_accepts_both_short_and_repl_prefixed_names() {
    assert_eq!(normalize_method("eval"), "eval");
    assert_eq!(normalize_method("repl/eval"), "eval");
    assert_eq!(normalize_method("repl/interrupt"), "interrupt");
    assert_eq!(normalize_method("typeAt"), "typeAt");
    assert_eq!(normalize_method("repl/hover"), "hover");
}

#[test]
fn bearer_tokens_are_64_hex_chars_and_constant_time_compare_works() {
    let t1 = generate_bearer_token();
    let t2 = generate_bearer_token();
    assert_eq!(t1.len(), 64);
    assert_ne!(t1, t2);
    assert!(constant_time_eq(t1.as_bytes(), t1.as_bytes()));
    assert!(!constant_time_eq(t1.as_bytes(), t2.as_bytes()));
}

#[test]
fn region_eval_extracts_slice_and_maps_diagnostic_to_original_file_line() {
    let path = env::temp_dir().join(format!("flick-listen-region-{}.fl", process::id()));
    let content = "module App.Main exposing (..)\n\nlet a = 1\nlet b = 2\n1 + \"bad\"\n";
    fs::write(&path, content).expect("write temp .fl");

    let params = json!({
        "file": path.display().to_string(),
        "range": {
            "start": { "line": 4, "character": 0 },
            "end": { "line": 4, "character": 9 }
        }
    });
    let (slice, origin) = extract_eval_source(&params).expect("extract region");
    assert_eq!(slice, "1 + \"bad\"");

    let diag = StructuredDiag {
        code: "FLICK-T001".to_owned(),
        severity: "error",
        message: "expected Int, found String".to_owned(),
        start: 4,
        end: 9,
        json: None,
    };
    let mapped = map_structured_diag(&diag, &slice, origin.as_ref());
    assert_eq!(
        mapped["file"].as_str(),
        Some(path.display().to_string().as_str())
    );
    assert_eq!(mapped["line"].as_u64(), Some(5));
    assert_eq!(mapped["range"]["start"]["line"].as_u64(), Some(4));
    assert_eq!(mapped["range"]["start"]["character"].as_u64(), Some(4));
    assert_eq!(mapped["range"]["end"]["character"].as_u64(), Some(9));

    let _ = fs::remove_file(&path);
}

#[cfg(feature = "vm")]
#[test]
#[allow(clippy::too_many_lines)]
fn hub_handles_describe_eval_complete_type_at_inspect_unknown_method_and_restart() {
    use flick_core::repl::PrintOptions;

    use crate::repl::backend_switch::{SwitchingReplEngine, resolve_cli_backend};

    let engine = SwitchingReplEngine::new_vm(PrintOptions::plain(), Box::new(resolve_cli_backend));
    let hub = SessionHub::start(engine, None);
    let (tx, rx) = mpsc::channel::<Value>();
    let cid = hub.register_client(tx.clone());

    let recv_for = |id: u64| -> (Value, Vec<Value>) {
        let mut notes = Vec::new();
        loop {
            let msg = rx
                .recv_timeout(Duration::from_secs(30))
                .expect("expected RPC frame");
            if msg.get("id").and_then(Value::as_u64) == Some(id) {
                return (msg, notes);
            }
            notes.push(msg);
        }
    };

    // 1. describe
    hub.handle_message(
        None,
        &json!({"jsonrpc": "2.0", "id": 1, "method": "describe"}),
        &tx,
    );
    let (resp, _) = recv_for(1);
    assert_eq!(resp["result"]["protocol"].as_str(), Some(PROTOCOL_VERSION));
    assert_eq!(resp["result"]["backend"].as_str(), Some("vm"));

    // 2. unknown method returns JSON-RPC -32601 without crashing
    hub.handle_message(
        None,
        &json!({"jsonrpc": "2.0", "id": 2, "method": "repl/noSuchMethod"}),
        &tx,
    );
    let (resp, _) = recv_for(2);
    assert_eq!(resp["error"]["code"].as_i64(), Some(-32601));

    // 3. eval definition + non-data let! (Ref) + plain-data let!
    hub.handle_message(None,
        &json!({"jsonrpc": "2.0", "id": 3, "method": "repl/eval", "params": {"text": "import Ref\nlet shared_val = 40"}}),
        &tx,
    );
    let (resp, _) = recv_for(3);
    assert_eq!(resp["result"]["ok"].as_bool(), Some(true));

    hub.handle_message(None,
        &json!({"jsonrpc": "2.0", "id": 4, "method": "eval", "params": {"text": "let! cell = Ref.make 1"}}),
        &tx,
    );
    let (resp, _) = recv_for(4);
    assert_eq!(resp["result"]["ok"].as_bool(), Some(true));

    // 4. complete & typeAt
    hub.handle_message(None,
        &json!({"jsonrpc": "2.0", "id": 5, "method": "repl/complete", "params": {"text": "shared_", "offset": 7}}),
        &tx,
    );
    let (resp, _) = recv_for(5);
    assert!(
        resp["result"]["items"]
            .as_array()
            .expect("items")
            .iter()
            .any(|i| i["label"].as_str() == Some("shared_val")),
        "expected shared_val completion: {resp}"
    );

    hub.handle_message(None,
        &json!({"jsonrpc": "2.0", "id": 6, "method": "repl/typeAt", "params": {"text": "shared_val + 2", "offset": 3}}),
        &tx,
    );
    let (resp, _) = recv_for(6);
    assert_eq!(resp["result"]["found"].as_bool(), Some(true));
    assert!(
        resp["result"]["contents"]
            .as_str()
            .unwrap_or("")
            .contains("Int"),
        "expected Int typeAt: {resp}"
    );

    // 5. inspect (:t)
    hub.handle_message(None,
        &json!({"jsonrpc": "2.0", "id": 7, "method": "repl/inspect", "params": {"kind": "type", "target": "shared_val"}}),
        &tx,
    );
    let (resp, _) = recv_for(7);
    assert_eq!(resp["result"]["output"].as_str(), Some("Int"));

    // 6. restart restores under #1016 policy and broadcasts `state` with lostBindings=["cell"]
    hub.handle_message(
        None,
        &json!({"jsonrpc": "2.0", "id": 8, "method": "restart"}),
        &tx,
    );
    let (resp, notes) = recv_for(8);
    assert_eq!(resp["result"]["ok"].as_bool(), Some(true));
    assert_eq!(resp["result"]["lostBindings"], json!(["cell"]));
    let restarted_note = notes
        .iter()
        .find(|n| {
            n["method"].as_str() == Some("state")
                && n["params"]["status"].as_str() == Some("restarted")
        })
        .expect("expected `state` restarted notification");
    assert_eq!(restarted_note["params"]["lostBindings"], json!(["cell"]));

    // 7. history
    hub.handle_message(
        None,
        &json!({"jsonrpc": "2.0", "id": 9, "method": "history"}),
        &tx,
    );
    let (resp, _) = recv_for(9);
    assert!(
        resp["result"]["entries"]
            .as_array()
            .is_some_and(|arr| arr.len() >= 2)
    );

    // 8. phraseAt and evalBuffer with declarations + bare expressions
    let sample = "\
module App.Sample exposing (..)

/// Doubles an integer.
double : Int -> Int
let double x =
  let y = x + x
  y

double 21
";
    hub.handle_message(None,
        &json!({"jsonrpc": "2.0", "id": 10, "method": "phraseAt", "params": {"text": sample, "line": 4}}),
        &tx,
    );
    let (resp, _) = recv_for(10);
    assert_eq!(resp["result"]["found"].as_bool(), Some(true), "{resp}");
    assert!(
        resp["result"]["text"]
            .as_str()
            .unwrap_or("")
            .contains("double : Int -> Int"),
        "{resp}"
    );
    assert_eq!(resp["result"]["range"]["start"]["line"].as_u64(), Some(2));
    assert_eq!(resp["result"]["range"]["end"]["line"].as_u64(), Some(6));

    hub.handle_message(
        None,
        &json!({"jsonrpc": "2.0", "id": 11, "method": "evalBuffer", "params": {"text": sample}}),
        &tx,
    );
    let (resp, notes) = recv_for(11);
    assert_eq!(resp["result"]["ok"].as_bool(), Some(true), "{resp}");
    assert_eq!(resp["result"]["evaluated"].as_u64(), Some(2), "{resp}");
    assert!(
        notes.iter().any(|n| n["method"].as_str() == Some("result")
            && n["params"]["display"].as_str() == Some("42 : Int")),
        "expected broadcast result for bare expression in evalBuffer: {notes:?}"
    );

    hub.shutdown_sync();
    hub.unregister_client(cid);
}

#[test]
fn phrase_extractor_keeps_a_provide_list_with_its_body() {
    for comma in ["", ","] {
        let declaration =
            format!("let run () = provide\n  log,\n  S ({{ get = f }}){comma}\n{{ work () }}");
        let src = format!("{declaration}\n{{ a = 1 }}\nLayer.provide x\n{{ b = 2 }}");
        let phrases = extract_top_level_phrases(&src);
        assert_eq!(phrases[0].text, declaration);
        assert_eq!(phrases.len(), 4);
    }
}

#[test]
fn phrase_extractor_groups_docs_attrs_signatures_skips_module_and_keeps_bare_exprs() {
    let src = "\
module App.Demo exposing (
  double,
  answer
)

// standalone comment
/// Doubles x.
@inline
double : Int -> Int
let double x =
  let inner = x * 2

  inner

double 21
1 + \"bad\"

/* multi-line
/* nested comment */
let fake = 0
*/
module L = List
";
    let phrases = extract_top_level_phrases(src);
    assert_eq!(phrases.len(), 4, "phrases: {phrases:#?}");
    assert!(
        phrases[0]
            .text
            .starts_with("/// Doubles x.\n@inline\ndouble : Int -> Int")
    );
    assert!(phrases[0].text.ends_with("  inner"));
    assert_eq!(phrases[0].start_line, 6);
    assert_eq!(phrases[0].end_line, 12);

    assert_eq!(phrases[1].text, "double 21");
    assert_eq!(phrases[1].start_line, 14);
    assert_eq!(phrases[2].text, "1 + \"bad\"");
    assert_eq!(phrases[2].start_line, 15);
    assert_eq!(phrases[3].text, "module L = List");

    // Cursor inside module header returns None.
    assert!(phrase_at_line(src, 0).is_none());
    assert!(phrase_at_line(src, 2).is_none());
    // Cursor on blank line inside indented body still returns the enclosing let.
    assert_eq!(phrase_at_line(src, 11).map(|p| p.start_line), Some(6));
    // Cursor on doc comment / attribute / signature returns the whole grouped declaration.
    assert_eq!(phrase_at_line(src, 6).map(|p| p.end_line), Some(12));
    assert_eq!(phrase_at_line(src, 8).map(|p| p.end_line), Some(12));
    // Cursor on bare expression line returns that expression.
    assert_eq!(
        phrase_at_line(src, 14).map(|p| p.text),
        Some("double 21".to_owned())
    );
}

#[test]
fn connect_formatters_render_diagnostics_and_state_lines() {
    let diag = json!({
        "file": "src/App/Main.fl",
        "line": 5,
        "column": 4,
        "message": "expected Int, found String",
    });
    assert_eq!(
        format_diagnostic_line(&diag),
        "src/App/Main.fl:5:4: expected Int, found String"
    );
    assert_eq!(
        format_state_line("vm", "busy", &json!({"status": "busy"})),
        "[vm] busy"
    );
    assert_eq!(
        format_state_line(
            "vm",
            "idle",
            &json!({"status": "idle", "interrupted": true})
        ),
        "[vm] interrupted"
    );
    assert_eq!(
        format_state_line(
            "vm",
            "restarted",
            &json!({"status": "restarted", "summary": "replayed 2", "lostBindings": ["cell"]})
        ),
        "[vm] restarted: replayed 2 (lost: cell)"
    );
}

#[cfg(feature = "vm")]
#[test]
#[allow(clippy::too_many_lines)]
fn tcp_unauthenticated_client_receives_no_broadcasts_until_authenticated() {
    use std::io::{BufReader, ErrorKind, Read as _};
    use std::net::{TcpListener, TcpStream};
    use std::sync::Arc;
    use std::thread;

    use flick_core::repl::PrintOptions;

    use crate::lsp::protocol;
    use crate::repl::backend_switch::{SwitchingReplEngine, resolve_cli_backend};

    let engine = SwitchingReplEngine::new_vm(PrintOptions::plain(), Box::new(resolve_cli_backend));
    let hub = SessionHub::start(engine, None);
    let token = Arc::new(generate_bearer_token());

    let listener = TcpListener::bind("127.0.0.1:0").expect("bind loopback tcp");
    let addr = listener.local_addr().expect("local addr");

    let accept_hub = Arc::clone(&hub);
    let accept_token = Arc::clone(&token);
    let accept_thread = thread::spawn(move || {
        for _ in 0..2 {
            let (stream, _) = listener.accept().expect("accept client");
            spawn_tcp_client_for_test(&accept_hub, stream, Some(Arc::clone(&accept_token)))
                .expect("spawn tcp client");
        }
    });

    // Connect passive unauthenticated client and active authenticated client.
    let mut unauth_write = TcpStream::connect(addr).expect("connect unauth");
    let mut unauth_read_raw = unauth_write.try_clone().expect("clone unauth");
    unauth_read_raw
        .set_read_timeout(Some(Duration::from_millis(250)))
        .expect("set timeout");

    let mut auth_write = TcpStream::connect(addr).expect("connect auth");
    let mut auth_read = BufReader::new(auth_write.try_clone().expect("clone auth"));

    accept_thread.join().expect("accept thread");

    let recv_for = |r: &mut BufReader<TcpStream>, id: u64| -> (Value, Vec<Value>) {
        let mut notes = Vec::new();
        loop {
            let msg = protocol::read(r)
                .expect("read rpc")
                .expect("expected RPC frame");
            if msg.get("id").and_then(Value::as_u64) == Some(id) {
                return (msg, notes);
            }
            notes.push(msg);
        }
    };

    // Authenticate the active client.
    protocol::write(
        &mut auth_write,
        &json!({"jsonrpc": "2.0", "id": 1, "method": "auth", "params": {"token": *token}}),
    )
    .expect("send auth");
    let (auth_resp, _) = recv_for(&mut auth_read, 1);
    assert_eq!(auth_resp["result"]["authenticated"].as_bool(), Some(true));

    // Active client imports Console and runs an eval producing stdout + result + state broadcasts,
    // plus an eval producing a diagnostics broadcast.
    protocol::write(
        &mut auth_write,
        &json!({"jsonrpc": "2.0", "id": 2, "method": "eval", "params": {"text": "import Console"}}),
    )
    .expect("send import");
    let (resp, _) = recv_for(&mut auth_read, 2);
    assert_eq!(resp["result"]["ok"].as_bool(), Some(true), "{resp}");

    protocol::write(
        &mut auth_write,
        &json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "eval",
            "params": {"text": "task {\n  Console.log \"top-secret-stdout\"\n  100 + 23\n}"}
        }),
    )
    .expect("send secret eval");
    let (resp, notes) = recv_for(&mut auth_read, 3);
    assert_eq!(resp["result"]["ok"].as_bool(), Some(true), "{resp}");
    assert_eq!(resp["result"]["display"].as_str(), Some("123 : Int"));
    assert!(
        notes.iter().any(|n| n["method"].as_str() == Some("output")
            && n["params"]["text"]
                .as_str()
                .unwrap_or("")
                .contains("top-secret-stdout")),
        "expected output broadcast on authenticated client: {notes:?}"
    );

    protocol::write(
        &mut auth_write,
        &json!({"jsonrpc": "2.0", "id": 4, "method": "eval", "params": {"text": "1 + \"secret-err\""}}),
    )
    .expect("send err eval");
    let (resp, _) = recv_for(&mut auth_read, 4);
    assert_eq!(resp["result"]["ok"].as_bool(), Some(false), "{resp}");

    // Passive unauthenticated client must have received ZERO bytes.
    let mut probe = [0u8; 64];
    match unauth_read_raw.read(&mut probe) {
        Err(err) if matches!(err.kind(), ErrorKind::WouldBlock | ErrorKind::TimedOut) => {}
        other => panic!("unauthenticated passive TCP client received unexpected data: {other:?}"),
    }

    // Sending an invalid token returns ONLY -32001 and still receives ZERO subsequent broadcasts.
    let mut unauth_read = BufReader::new(unauth_read_raw);
    protocol::write(
        &mut unauth_write,
        &json!({"jsonrpc": "2.0", "id": 10, "method": "auth", "params": {"token": "wrong-token"}}),
    )
    .expect("send bad auth");
    let (bad_resp, bad_notes) = recv_for(&mut unauth_read, 10);
    assert_eq!(bad_resp["error"]["code"].as_i64(), Some(-32001));
    assert!(
        bad_notes.is_empty(),
        "unexpected notifications before auth: {bad_notes:?}"
    );

    protocol::write(
        &mut auth_write,
        &json!({"jsonrpc": "2.0", "id": 5, "method": "eval", "params": {"text": "40 + 2"}}),
    )
    .expect("send second eval");
    let (resp, _) = recv_for(&mut auth_read, 5);
    assert_eq!(resp["result"]["display"].as_str(), Some("42 : Int"));

    match unauth_read.get_mut().read(&mut probe) {
        Err(err) if matches!(err.kind(), ErrorKind::WouldBlock | ErrorKind::TimedOut) => {}
        other => {
            panic!("client after invalid token received unexpected broadcast data: {other:?}")
        }
    }

    // Now authenticate the second client; it must receive subsequent broadcasts.
    unauth_read
        .get_mut()
        .set_read_timeout(Some(Duration::from_secs(10)))
        .expect("restore timeout");
    protocol::write(
        &mut unauth_write,
        &json!({"jsonrpc": "2.0", "id": 11, "method": "auth", "params": {"token": *token}}),
    )
    .expect("send good auth");
    let (good_resp, pre_notes) = recv_for(&mut unauth_read, 11);
    assert_eq!(good_resp["result"]["authenticated"].as_bool(), Some(true));
    assert!(
        pre_notes.is_empty(),
        "unexpected leaked pre-auth notifications: {pre_notes:?}"
    );

    protocol::write(
        &mut auth_write,
        &json!({
            "jsonrpc": "2.0",
            "id": 6,
            "method": "eval",
            "params": {"text": "task {\n  Console.log \"after-auth-ok\"\n  7 * 6\n}"}
        }),
    )
    .expect("send post-auth eval");
    let (resp, _) = recv_for(&mut auth_read, 6);
    assert_eq!(resp["result"]["display"].as_str(), Some("42 : Int"));

    let mut saw_output = false;
    let mut saw_result = false;
    for _ in 0..8 {
        let Some(frame) = protocol::read(&mut unauth_read).expect("read post-auth frame") else {
            break;
        };
        if frame["method"].as_str() == Some("output")
            && frame["params"]["text"]
                .as_str()
                .unwrap_or("")
                .contains("after-auth-ok")
        {
            saw_output = true;
        }
        if frame["method"].as_str() == Some("result")
            && frame["params"]["display"].as_str() == Some("42 : Int")
        {
            saw_result = true;
        }
        if saw_output && saw_result {
            break;
        }
    }
    assert!(
        saw_output && saw_result,
        "expected authenticated client to receive output ({saw_output}) and result ({saw_result}) broadcasts"
    );

    hub.shutdown_sync();
}

#[test]
fn resolve_cursor_offset_clamps_to_utf8_char_boundary() {
    // Each Cyrillic letter in "привет" is 2 UTF-8 bytes (total 12 bytes).
    assert_eq!(resolve_cursor_offset("привет", &json!({"offset": 1})), 0);
    assert_eq!(resolve_cursor_offset("привет", &json!({"offset": 3})), 2);
    assert_eq!(resolve_cursor_offset("привет", &json!({"offset": 999})), 12);
    assert_eq!(resolve_cursor_offset("👍x", &json!({"offset": 2})), 0);
    assert_eq!(resolve_cursor_offset("👍x", &json!({"offset": 4})), 4);
}

#[cfg(feature = "vm")]
#[test]
fn rpc_complete_and_hover_with_non_char_boundary_offset_preserve_live_session() {
    use flick_core::repl::PrintOptions;

    use crate::repl::backend_switch::{SwitchingReplEngine, resolve_cli_backend};

    let engine = SwitchingReplEngine::new_vm(PrintOptions::plain(), Box::new(resolve_cli_backend));
    let hub = SessionHub::start(engine, None);
    let (tx, rx) = mpsc::channel::<Value>();
    let cid = hub.register_client(tx.clone());

    let recv_for = |id: u64| -> Value {
        loop {
            let msg = rx
                .recv_timeout(Duration::from_secs(30))
                .expect("expected RPC frame");
            if msg.get("id").and_then(Value::as_u64) == Some(id) {
                return msg;
            }
        }
    };

    // Establish live session binding.
    hub.handle_message(
        None,
        &json!({"jsonrpc": "2.0", "id": 1, "method": "eval", "params": {"text": "let x = 123"}}),
        &tx,
    );
    let resp = recv_for(1);
    assert_eq!(resp["result"]["ok"].as_bool(), Some(true), "{resp}");

    // Query complete, hover, and typeAt with mid-char byte offset 1 and out-of-bounds offset 999.
    for (id, method, offset) in [
        (2, "complete", 1),
        (3, "complete", 999),
        (4, "hover", 1),
        (5, "hover", 999),
        (6, "typeAt", 1),
        (7, "typeAt", 999),
    ] {
        hub.handle_message(
            None,
            &json!({
                "jsonrpc": "2.0",
                "id": id,
                "method": method,
                "params": {"text": "привет", "offset": offset}
            }),
            &tx,
        );
        let resp = recv_for(id);
        assert!(
            resp.get("result").is_some() && resp.get("error").is_none(),
            "expected clean JSON result for {method} offset={offset}: {resp}"
        );
    }

    // Worker must still be healthy and retain earlier live binding `x`.
    hub.handle_message(
        None,
        &json!({"jsonrpc": "2.0", "id": 8, "method": "eval", "params": {"text": "x + 1"}}),
        &tx,
    );
    let resp = recv_for(8);
    assert_eq!(resp["result"]["ok"].as_bool(), Some(true), "{resp}");
    assert_eq!(resp["result"]["display"].as_str(), Some("124 : Int"));

    hub.shutdown_sync();
    hub.unregister_client(cid);
}

#[test]
fn connect_routing_handles_inspect_and_colon_commands() {
    assert_eq!(parse_inspect_shortcut(":ls"), Some((":ls", "")));
    assert_eq!(parse_inspect_shortcut("  :ls foo  "), Some((":ls", "foo")));
    assert_eq!(parse_inspect_shortcut(":env"), Some((":ls", "")));
    assert_eq!(parse_inspect_shortcut(":env bar"), Some((":ls", "bar")));
    assert_eq!(parse_inspect_shortcut(":help"), Some((":help", "")));
    assert_eq!(parse_inspect_shortcut(":h"), Some((":help", "")));
    assert_eq!(parse_inspect_shortcut(":?"), Some((":help", "")));
    assert_eq!(parse_inspect_shortcut(":backend"), Some((":backend", "")));
    assert_eq!(parse_inspect_shortcut(":backend vm"), None);
    assert_eq!(parse_inspect_shortcut(":js 1 + 1"), Some((":js", "1 + 1")));

    assert!(matches!(
        route_connect_line(":backend", false),
        ConnectCommandRoute::Rpc {
            method: "inspect",
            ..
        }
    ));
    assert!(matches!(
        route_connect_line(":backend vm", false),
        ConnectCommandRoute::Rpc {
            method: "setBackend",
            ..
        }
    ));
    assert!(matches!(
        route_connect_line(":ls", false),
        ConnectCommandRoute::Rpc {
            method: "inspect",
            ..
        }
    ));
    assert!(matches!(
        route_connect_line(":redef let x = 2", false),
        ConnectCommandRoute::Rpc { method: "eval", .. }
    ));
    assert!(matches!(
        route_connect_line(":tui", false),
        ConnectCommandRoute::LocalError(msg) if msg.contains("local interactive terminal")
    ));
    assert!(matches!(
        route_connect_line(":paste", false),
        ConnectCommandRoute::LocalError(msg) if msg.contains("local interactive REPL")
    ));
}

#[cfg(feature = "vm")]
#[test]
#[allow(clippy::too_many_lines)]
fn rpc_inspect_ls_env_help_backends_and_colon_commands_work() {
    use flick_core::repl::PrintOptions;

    use crate::repl::backend_switch::{SwitchingReplEngine, resolve_cli_backend};

    let engine = SwitchingReplEngine::new_vm(PrintOptions::plain(), Box::new(resolve_cli_backend));
    let hub = SessionHub::start(engine, None);
    let (tx, rx) = mpsc::channel::<Value>();
    let cid = hub.register_client(tx.clone());

    let recv_for = |id: u64| -> Value {
        loop {
            let msg = rx
                .recv_timeout(Duration::from_secs(30))
                .expect("expected RPC frame");
            if msg.get("id").and_then(Value::as_u64) == Some(id) {
                return msg;
            }
        }
    };

    hub.handle_message(
        None,
        &json!({"jsonrpc": "2.0", "id": 1, "method": "eval", "params": {"text": "let alpha = 41"}}),
        &tx,
    );
    assert_eq!(recv_for(1)["result"]["ok"].as_bool(), Some(true));

    // inspect ls / :ls / env / :env
    for (id, kind) in [(2, "ls"), (3, ":ls"), (4, "env"), (5, ":env")] {
        hub.handle_message(None,
            &json!({"jsonrpc": "2.0", "id": id, "method": "inspect", "params": {"kind": kind, "target": ""}}),
            &tx,
        );
        let resp = recv_for(id);
        assert_eq!(
            resp["result"]["ok"].as_bool(),
            Some(true),
            "kind={kind}: {resp}"
        );
        assert!(
            resp["result"]["output"]
                .as_str()
                .unwrap_or("")
                .contains("alpha"),
            "expected alpha in inspect kind={kind}: {resp}"
        );
    }

    // inspect help / :help / :h / :?
    for (id, kind) in [(6, "help"), (7, ":help"), (8, ":h"), (9, ":?")] {
        hub.handle_message(
            None,
            &json!({"jsonrpc": "2.0", "id": id, "method": "inspect", "params": {"kind": kind}}),
            &tx,
        );
        let resp = recv_for(id);
        assert_eq!(
            resp["result"]["ok"].as_bool(),
            Some(true),
            "kind={kind}: {resp}"
        );
        let out = resp["result"]["output"].as_str().unwrap_or("");
        assert!(
            out.contains(":ls") && out.contains(":backend"),
            "kind={kind}: {resp}"
        );
    }

    // inspect backends / :backend
    for (id, kind) in [(10, "backends"), (11, ":backend")] {
        hub.handle_message(
            None,
            &json!({"jsonrpc": "2.0", "id": id, "method": "inspect", "params": {"kind": kind}}),
            &tx,
        );
        let resp = recv_for(id);
        assert_eq!(
            resp["result"]["ok"].as_bool(),
            Some(true),
            "kind={kind}: {resp}"
        );
        assert!(
            resp["result"]["output"]
                .as_str()
                .unwrap_or("")
                .contains("vm"),
            "kind={kind}: {resp}"
        );
    }

    // Colon commands dispatched via eval: :redef, :jobs, :module, :reload, :time
    hub.handle_message(None,
        &json!({"jsonrpc": "2.0", "id": 12, "method": "eval", "params": {"text": ":redef let alpha = 99"}}),
        &tx,
    );
    let resp = recv_for(12);
    assert_eq!(resp["result"]["ok"].as_bool(), Some(true), "{resp}");

    hub.handle_message(
        None,
        &json!({"jsonrpc": "2.0", "id": 13, "method": "eval", "params": {"text": "alpha + 1"}}),
        &tx,
    );
    let resp = recv_for(13);
    assert_eq!(
        resp["result"]["display"].as_str(),
        Some("100 : Int"),
        "{resp}"
    );

    hub.handle_message(
        None,
        &json!({"jsonrpc": "2.0", "id": 14, "method": "eval", "params": {"text": ":jobs"}}),
        &tx,
    );
    let resp = recv_for(14);
    assert_eq!(resp["result"]["ok"].as_bool(), Some(true), "{resp}");
    assert!(
        resp["result"]["display"]
            .as_str()
            .unwrap_or("")
            .contains("no background jobs"),
        "{resp}"
    );

    hub.handle_message(
        None,
        &json!({"jsonrpc": "2.0", "id": 15, "method": "eval", "params": {"text": ":module"}}),
        &tx,
    );
    let resp = recv_for(15);
    assert_eq!(resp["result"]["ok"].as_bool(), Some(true), "{resp}");

    hub.handle_message(
        None,
        &json!({"jsonrpc": "2.0", "id": 16, "method": "eval", "params": {"text": ":reload"}}),
        &tx,
    );
    let resp = recv_for(16);
    assert!(
        !resp
            .to_string()
            .contains("expected an expression, found ':'"),
        ":reload hit Flick parser: {resp}"
    );

    hub.handle_message(
        None,
        &json!({"jsonrpc": "2.0", "id": 17, "method": "eval", "params": {"text": ":time 1 + 1"}}),
        &tx,
    );
    let resp = recv_for(17);
    assert_eq!(resp["result"]["ok"].as_bool(), Some(true), "{resp}");

    // Ensure a failed colon command after a failed Flick eval does NOT leak stale diagnostics.
    hub.handle_message(
        None,
        &json!({"jsonrpc": "2.0", "id": 18, "method": "eval", "params": {"text": "1 + \"oops\""}}),
        &tx,
    );
    assert_eq!(recv_for(18)["result"]["ok"].as_bool(), Some(false));

    hub.handle_message(
        None,
        &json!({"jsonrpc": "2.0", "id": 19, "method": "eval", "params": {"text": ":tui"}}),
        &tx,
    );
    let resp = recv_for(19);
    assert_eq!(resp["result"]["ok"].as_bool(), Some(false), "{resp}");
    let tui_diag = resp["result"]["diagnostics"][0]["message"]
        .as_str()
        .unwrap_or("");
    assert!(
        tui_diag.contains("local interactive terminal"),
        "expected :tui error without stale eval diagnostic: {resp}"
    );

    hub.handle_message(
        None,
        &json!({"jsonrpc": "2.0", "id": 20, "method": "eval", "params": {"text": ":bogus"}}),
        &tx,
    );
    let resp = recv_for(20);
    assert_eq!(resp["result"]["ok"].as_bool(), Some(false), "{resp}");
    let bogus_diag = resp["result"]["diagnostics"][0]["message"]
        .as_str()
        .unwrap_or("");
    assert!(
        bogus_diag.contains("unknown command `:bogus`"),
        "expected unknown command error: {resp}"
    );

    hub.shutdown_sync();
    hub.unregister_client(cid);
}

#[cfg(feature = "vm")]
#[test]
fn rpc_live_signatures_and_dotted_completions() {
    use crate::repl::backend_switch::{SwitchingReplEngine, resolve_cli_backend};
    use flick_core::repl::PrintOptions;
    let engine = SwitchingReplEngine::new_vm(PrintOptions::plain(), Box::new(resolve_cli_backend));
    let hub = SessionHub::start(engine, None);
    let (tx, rx) = mpsc::channel::<Value>();
    let request = |method: &str, params: Value| {
        hub.handle_message(
            None,
            &json!({"jsonrpc":"2.0","id":1,"method":method,"params":params}),
            &tx,
        );
        loop {
            let msg = rx.recv_timeout(Duration::from_secs(60)).expect("RPC reply");
            if msg["id"] == 1 {
                assert!(msg.get("error").is_none(), "{msg}");
                break msg["result"].clone();
            }
        }
    };
    assert_eq!(
        request(
            "eval",
            json!({"text":"let user = { name = \"ada\"; age = 36 }"})
        )["ok"],
        true
    );
    for (text, label) in [
        ("List.", "map"),
        ("List.ma", "map"),
        ("user.", "name"),
        ("user.na", "name"),
    ] {
        let result = request("complete", json!({"text":text}));
        let items = result["items"].as_array().expect("items");
        assert!(
            items.iter().any(|i| i["label"] == label),
            "{text}: {result}"
        );
        let (_, prefix) = text.split_once('.').expect("qualified name");
        assert!(
            items
                .iter()
                .all(|i| i["label"].as_str().expect("name").starts_with(prefix))
        );
    }
    // A non-ASCII separator pasted from documentation must leave the hub
    // available for the next request.
    assert!(request("complete", json!({"text":":doc\u{2003}List"}))["items"].is_array());
    assert_eq!(
        request("describe", json!({}))["capabilities"]["signatureHelp"],
        true
    );
    assert_eq!(
        request("eval", json!({"text":"let join x n = x ++ show (n + 1)"}))["ok"],
        true
    );
    let help = request(
        "signatureHelp",
        json!({"text":"join \"🐝\" 123", "position":{"line":0,"character":10}}),
    );
    assert_eq!(help["active"], 1, "{help}");
    assert_eq!(help["label"], "join : String -> Int -> String");
    assert_eq!(help["params"][1], json!({"from":17,"to":20}));
    assert!(request("signatureHelp", json!({"text":"1"})).is_null());
    hub.shutdown_sync();
}
