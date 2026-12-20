//! CLI integration tests for `flick repl --listen` and `--connect` (`#1023`).

use std::io::{BufRead, BufReader, Write};
use std::net::TcpStream;
use std::path::{Path, PathBuf};
use std::process::{self, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;
use std::{env, fs, thread};

use serde_json::{Value, json};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

pub(super) fn unique_tmp(name: &str) -> PathBuf {
    let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    env::temp_dir().join(format!("flick-cli-listen-{}-{n}-{name}", process::id()))
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..")
}

pub(super) fn write_rpc(w: &mut impl Write, msg: &Value) {
    let body = msg.to_string();
    write!(w, "Content-Length: {}\r\n\r\n{body}", body.len()).expect("write rpc");
    w.flush().expect("flush rpc");
}

pub(super) fn read_rpc(r: &mut impl BufRead) -> Option<Value> {
    let mut len: Option<usize> = None;
    loop {
        let mut line = String::new();
        if r.read_line(&mut line).expect("read header") == 0 {
            return None;
        }
        let trimmed = line.trim_end();
        if trimmed.is_empty() {
            break;
        }
        if let Some(rest) = trimmed.strip_prefix("Content-Length:") {
            len = rest.trim().parse().ok();
        }
    }
    let length = len.expect("Content-Length header");
    let mut body = vec![0u8; length];
    r.read_exact(&mut body).expect("read body");
    Some(serde_json::from_slice(&body).expect("parse rpc json"))
}

pub(super) fn recv_response_for(r: &mut impl BufRead, id: u64) -> (Value, Vec<Value>) {
    let mut notes = Vec::new();
    loop {
        let msg = read_rpc(r).expect("unexpected EOF waiting for RPC response");
        if msg.get("id").and_then(Value::as_u64) == Some(id) {
            return (msg, notes);
        }
        notes.push(msg);
    }
}

#[test]
#[allow(clippy::too_many_lines)]
fn repl_listen_stdio_region_eval_preserves_file_span_and_error_line() {
    let tmp_dir = unique_tmp("proj");
    let src_dir = tmp_dir.join("src").join("App");
    fs::create_dir_all(&src_dir).expect("mkdir src/App");
    let main_fl = src_dir.join("Main.fl");
    let file_text = "\
module App.Main exposing (..)

let a = 20
a + 22
1 + \"oops\"
";
    fs::write(&main_fl, file_text).expect("write Main.fl");

    let mut child = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["repl", "--listen", "stdio"])
        .current_dir(repo_root())
        .env("PATH", "")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn flick repl --listen stdio");

    let mut stdin = child.stdin.take().expect("stdin");
    let mut stdout = BufReader::new(child.stdout.take().expect("stdout"));

    // 1. describe
    write_rpc(
        &mut stdin,
        &json!({"jsonrpc": "2.0", "id": 1, "method": "describe"}),
    );
    let (resp, _) = recv_response_for(&mut stdout, 1);
    assert_eq!(resp["result"]["protocol"].as_str(), Some("flick-repl/0.1"));
    assert_eq!(resp["result"]["backend"].as_str(), Some("vm"));

    // 2. eval region line 3 (0-based line 2): `let a = 20`
    write_rpc(
        &mut stdin,
        &json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "eval",
            "params": {
                "file": main_fl.display().to_string(),
                "range": {
                    "start": { "line": 2, "character": 0 },
                    "end": { "line": 2, "character": 10 }
                }
            }
        }),
    );
    let (resp, _) = recv_response_for(&mut stdout, 2);
    assert_eq!(resp["result"]["ok"].as_bool(), Some(true), "{resp}");

    // 3. eval region line 4 (0-based line 3): `a + 22` -> value with region's file span
    write_rpc(
        &mut stdin,
        &json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "eval",
            "params": {
                "file": main_fl.display().to_string(),
                "range": {
                    "start": { "line": 3, "character": 0 },
                    "end": { "line": 3, "character": 6 }
                }
            }
        }),
    );
    let (resp, _) = recv_response_for(&mut stdout, 3);
    assert_eq!(resp["result"]["ok"].as_bool(), Some(true), "{resp}");
    assert_eq!(resp["result"]["display"].as_str(), Some("42 : Int"));
    assert_eq!(
        resp["result"]["span"]["file"].as_str(),
        Some(main_fl.display().to_string().as_str())
    );
    assert_eq!(
        resp["result"]["span"]["range"]["start"]["line"].as_u64(),
        Some(3)
    );

    // 4. eval region line 5 (0-based line 4): `1 + "oops"` -> diagnostic with original file & line 5
    write_rpc(
        &mut stdin,
        &json!({
            "jsonrpc": "2.0",
            "id": 4,
            "method": "eval",
            "params": {
                "file": main_fl.display().to_string(),
                "range": {
                    "start": { "line": 4, "character": 0 },
                    "end": { "line": 4, "character": 10 }
                }
            }
        }),
    );
    let (resp, notes) = recv_response_for(&mut stdout, 4);
    assert_eq!(resp["result"]["ok"].as_bool(), Some(false), "{resp}");
    let diag = &resp["result"]["diagnostics"][0];
    assert_eq!(
        diag["file"].as_str(),
        Some(main_fl.display().to_string().as_str()),
        "{resp}"
    );
    assert_eq!(diag["line"].as_u64(), Some(5), "{resp}");
    assert_eq!(diag["range"]["start"]["line"].as_u64(), Some(4), "{resp}");
    assert!(
        notes
            .iter()
            .any(|n| n["method"].as_str() == Some("diagnostics")),
        "expected diagnostics notification: {notes:?}"
    );

    // 5. unknown method returns JSON-RPC -32601 without crashing
    write_rpc(
        &mut stdin,
        &json!({"jsonrpc": "2.0", "id": 5, "method": "doesNotExist"}),
    );
    let (resp, _) = recv_response_for(&mut stdout, 5);
    assert_eq!(resp["error"]["code"].as_i64(), Some(-32601));

    // 6. shutdown
    write_rpc(
        &mut stdin,
        &json!({"jsonrpc": "2.0", "id": 6, "method": "repl/shutdown"}),
    );
    let (resp, _) = recv_response_for(&mut stdout, 6);
    assert_eq!(resp["result"]["shutdown"].as_bool(), Some(true));

    drop(stdin);
    let status = child.wait().expect("wait child");
    assert!(status.success(), "expected clean exit 0, got {status:?}");
    let _ = fs::remove_dir_all(&tmp_dir);
}

#[cfg(unix)]
#[test]
#[allow(clippy::too_many_lines)]
fn repl_listen_unix_socket_0600_shares_session_interrupts_across_clients_and_restarts() {
    use std::os::unix::fs::PermissionsExt as _;
    use std::os::unix::net::UnixStream;

    let sock_path = unique_tmp("repl.sock");
    let _ = fs::remove_file(&sock_path);

    let mut server = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["repl", "--listen", sock_path.to_str().expect("utf8 sock")])
        .current_dir(repo_root())
        .env("PATH", "")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn flick repl --listen unix");

    let mut srv_stdout = BufReader::new(server.stdout.take().expect("server stdout"));
    let mut ready_line = String::new();
    srv_stdout
        .read_line(&mut ready_line)
        .expect("read ready line");
    let ready: Value = serde_json::from_str(ready_line.trim()).expect("parse ready json");
    assert_eq!(ready["protocol"].as_str(), Some("flick-repl/0.1"));
    assert_eq!(ready["transport"].as_str(), Some("unix"));

    // Verify Unix socket permissions are strictly 0600 (owner rw only).
    let mode = fs::metadata(&sock_path)
        .expect("socket metadata")
        .permissions()
        .mode()
        & 0o777;
    assert_eq!(mode, 0o600, "socket permissions must be 0600, got {mode:o}");

    // Connect Client A and Client B to the same socket.
    let mut a_write = UnixStream::connect(&sock_path).expect("connect client A");
    let mut a_read = BufReader::new(a_write.try_clone().expect("clone A"));
    let mut b_write = UnixStream::connect(&sock_path).expect("connect client B");
    let mut b_read = BufReader::new(b_write.try_clone().expect("clone B"));

    // Client A defines a value, a non-data `let!` Ref, and an infinite loop function.
    for (id, text) in [
        (1u64, "let shared_from_a = 40"),
        (2, "import Ref"),
        (3, "let! cell = Ref.make 1"),
        (4, "spin : Int -> Int\nlet rec spin n = spin (n + 1)"),
    ] {
        write_rpc(
            &mut a_write,
            &json!({"jsonrpc": "2.0", "id": id, "method": "eval", "params": {"text": text}}),
        );
        let (resp, _) = recv_response_for(&mut a_read, id);
        assert_eq!(resp["result"]["ok"].as_bool(), Some(true), "{resp}");
    }

    // Client B immediately sees Client A's definitions.
    write_rpc(
        &mut b_write,
        &json!({"jsonrpc": "2.0", "id": 10, "method": "eval", "params": {"text": "shared_from_a + 2"}}),
    );
    let (resp, _) = recv_response_for(&mut b_read, 10);
    assert_eq!(resp["result"]["display"].as_str(), Some("42 : Int"));

    // Client A starts an infinite loop in a background thread.
    let a_loop_handle = thread::spawn(move || {
        write_rpc(
            &mut a_write,
            &json!({"jsonrpc": "2.0", "id": 20, "method": "eval", "params": {"text": "spin 0"}}),
        );
        let (resp, _) = recv_response_for(&mut a_read, 20);
        (resp, a_write, a_read)
    });

    // Wait for `state: busy` notification on Client B, then send `interrupt` from Client B.
    loop {
        let note = read_rpc(&mut b_read).expect("read busy notification on B");
        if note["method"].as_str() == Some("state")
            && note["params"]["status"].as_str() == Some("busy")
        {
            break;
        }
    }
    thread::sleep(Duration::from_millis(25));
    write_rpc(
        &mut b_write,
        &json!({"jsonrpc": "2.0", "id": 11, "method": "interrupt"}),
    );
    let (int_resp, _) = recv_response_for(&mut b_read, 11);
    assert_eq!(int_resp["result"]["interrupted"].as_bool(), Some(true));

    let (a_loop_resp, _a_write, mut a_read) = a_loop_handle.join().expect("join A loop");
    assert_eq!(
        a_loop_resp["result"]["interrupted"].as_bool(),
        Some(true),
        "Client B interrupt must stop Client A loop: {a_loop_resp}"
    );

    // Client B sends `restart`: restores under #1016 policy and notifies with lostBindings=["cell"].
    write_rpc(
        &mut b_write,
        &json!({"jsonrpc": "2.0", "id": 12, "method": "restart"}),
    );
    let (restart_resp, b_notes) = recv_response_for(&mut b_read, 12);
    assert_eq!(restart_resp["result"]["ok"].as_bool(), Some(true));
    assert_eq!(restart_resp["result"]["lostBindings"], json!(["cell"]));
    assert!(
        b_notes.iter().any(|n| {
            n["method"].as_str() == Some("state")
                && n["params"]["status"].as_str() == Some("restarted")
                && n["params"]["lostBindings"] == json!(["cell"])
        }),
        "expected `state` restarted notification with lostBindings on B: {b_notes:?}"
    );
    // Client A also receives the broadcast `state` notification.
    let mut a_saw_restart = false;
    for _ in 0..8 {
        if let Some(n) = read_rpc(&mut a_read)
            && n["method"].as_str() == Some("state")
            && n["params"]["status"].as_str() == Some("restarted")
            && n["params"]["lostBindings"] == json!(["cell"])
        {
            a_saw_restart = true;
            break;
        }
    }
    assert!(
        a_saw_restart,
        "expected Client A to receive restart state notification"
    );

    // Verify `flick repl --connect <sock>` attaches and sees restored `shared_from_a`.
    let conn_out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args([
            "repl",
            "--connect",
            sock_path.to_str().expect("utf8 sock"),
            "--eval",
            "shared_from_a + 2",
        ])
        .current_dir(repo_root())
        .env("PATH", "")
        .output()
        .expect("run flick repl --connect");
    assert!(
        conn_out.status.success(),
        "--connect failed: {}",
        String::from_utf8_lossy(&conn_out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&conn_out.stdout).trim(), "42 : Int");

    // Shut down server cleanly.
    write_rpc(
        &mut b_write,
        &json!({"jsonrpc": "2.0", "id": 13, "method": "shutdown"}),
    );
    let (shut_resp, _) = recv_response_for(&mut b_read, 13);
    assert_eq!(shut_resp["result"]["shutdown"].as_bool(), Some(true));

    let status = server.wait().expect("wait server");
    assert!(status.success(), "server exited non-zero: {status:?}");
    assert!(
        !sock_path.exists(),
        "socket should be cleaned up on shutdown"
    );
}

#[test]
fn repl_listen_tcp_enforces_bearer_token_and_owner_only_discovery_file() {
    let cache_dir = unique_tmp("tcp-cache");
    fs::create_dir_all(&cache_dir).expect("mkdir cache");

    let mut server = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["repl", "--listen", "tcp"])
        .current_dir(repo_root())
        .env("XDG_CACHE_HOME", &cache_dir)
        .env("PATH", "")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn flick repl --listen tcp");

    let mut srv_stdout = BufReader::new(server.stdout.take().expect("server stdout"));
    let mut ready_line = String::new();
    srv_stdout.read_line(&mut ready_line).expect("read ready");
    let ready: Value = serde_json::from_str(ready_line.trim()).expect("parse ready");
    let addr = ready["addr"].as_str().expect("addr");
    let disc_path = PathBuf::from(ready["discovery"].as_str().expect("discovery"));

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        let mode = fs::metadata(&disc_path)
            .expect("disc meta")
            .permissions()
            .mode()
            & 0o777;
        assert_eq!(
            mode, 0o600,
            "discovery token file must be 0600, got {mode:o}"
        );
    }

    let disc: Value =
        serde_json::from_str(&fs::read_to_string(&disc_path).expect("read discovery"))
            .expect("parse discovery");
    let token = disc["token"].as_str().expect("token");
    assert_eq!(token.len(), 64);

    let mut write_s = TcpStream::connect(addr).expect("connect tcp");
    let mut read_s = BufReader::new(write_s.try_clone().expect("clone tcp"));

    // Request without token is rejected with -32001.
    write_rpc(
        &mut write_s,
        &json!({"jsonrpc": "2.0", "id": 1, "method": "describe"}),
    );
    let (unauth, _) = recv_response_for(&mut read_s, 1);
    assert_eq!(unauth["error"]["code"].as_i64(), Some(-32001));

    // Authenticate with token from discovery file, then eval and shutdown.
    write_rpc(
        &mut write_s,
        &json!({"jsonrpc": "2.0", "id": 2, "method": "auth", "params": {"token": token}}),
    );
    let (auth_resp, _) = recv_response_for(&mut read_s, 2);
    assert_eq!(auth_resp["result"]["authenticated"].as_bool(), Some(true));

    write_rpc(
        &mut write_s,
        &json!({"jsonrpc": "2.0", "id": 3, "method": "eval", "params": {"text": "6 * 7"}}),
    );
    let (eval_resp, _) = recv_response_for(&mut read_s, 3);
    assert_eq!(eval_resp["result"]["display"].as_str(), Some("42 : Int"));

    write_rpc(
        &mut write_s,
        &json!({"jsonrpc": "2.0", "id": 4, "method": "shutdown"}),
    );
    let _ = recv_response_for(&mut read_s, 4);

    let status = server.wait().expect("wait tcp server");
    assert!(status.success(), "tcp server exited non-zero: {status:?}");
    let _ = fs::remove_dir_all(&cache_dir);
}

#[test]
#[allow(clippy::too_many_lines)]
fn repl_listen_tcp_blocks_unauthenticated_eavesdropping_on_broadcasts() {
    use std::io::{ErrorKind, Read as _};

    let cache_dir = unique_tmp("tcp-eavesdrop-cache");
    fs::create_dir_all(&cache_dir).expect("mkdir cache");

    let mut server = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["repl", "--listen", "tcp"])
        .current_dir(repo_root())
        .env("XDG_CACHE_HOME", &cache_dir)
        .env("PATH", "")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn flick repl --listen tcp");

    let mut srv_stdout = BufReader::new(server.stdout.take().expect("server stdout"));
    let mut ready_line = String::new();
    srv_stdout.read_line(&mut ready_line).expect("read ready");
    let ready: Value = serde_json::from_str(ready_line.trim()).expect("parse ready");
    let addr = ready["addr"].as_str().expect("addr");
    let disc_path = PathBuf::from(ready["discovery"].as_str().expect("discovery"));
    let disc: Value =
        serde_json::from_str(&fs::read_to_string(&disc_path).expect("read discovery"))
            .expect("parse discovery");
    let token = disc["token"].as_str().expect("token");

    // Passive unauthenticated client connects first and sends zero bytes.
    let mut passive_write = TcpStream::connect(addr).expect("connect passive tcp");
    let mut passive_raw = passive_write.try_clone().expect("clone passive");
    passive_raw
        .set_read_timeout(Some(Duration::from_millis(250)))
        .expect("timeout passive");

    // Authenticated client connects, authenticates, and runs an eval with stdout + result.
    let mut auth_write = TcpStream::connect(addr).expect("connect auth tcp");
    let mut auth_read = BufReader::new(auth_write.try_clone().expect("clone auth"));

    write_rpc(
        &mut auth_write,
        &json!({"jsonrpc": "2.0", "id": 1, "method": "auth", "params": {"token": token}}),
    );
    let (auth_resp, _) = recv_response_for(&mut auth_read, 1);
    assert_eq!(auth_resp["result"]["authenticated"].as_bool(), Some(true));

    write_rpc(
        &mut auth_write,
        &json!({"jsonrpc": "2.0", "id": 2, "method": "eval", "params": {"text": "import Console"}}),
    );
    let (imp_resp, _) = recv_response_for(&mut auth_read, 2);
    assert_eq!(imp_resp["result"]["ok"].as_bool(), Some(true), "{imp_resp}");

    write_rpc(
        &mut auth_write,
        &json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "eval",
            "params": {"text": "task {\n  Console.log \"classified-secret\"\n  21 * 2\n}"}
        }),
    );
    let (eval_resp, _) = recv_response_for(&mut auth_read, 3);
    assert_eq!(eval_resp["result"]["display"].as_str(), Some("42 : Int"));

    // Passive unauthenticated client must receive ZERO bytes.
    let mut buf = [0u8; 64];
    match passive_raw.read(&mut buf) {
        Err(err) if matches!(err.kind(), ErrorKind::WouldBlock | ErrorKind::TimedOut) => {}
        other => panic!("unauthenticated TCP client eavesdropped bytes: {other:?}"),
    }

    // Invalid token gets -32001 and still receives zero broadcasts.
    let mut passive_read = BufReader::new(passive_raw);
    write_rpc(
        &mut passive_write,
        &json!({"jsonrpc": "2.0", "id": 10, "method": "auth", "params": {"token": "bad"}}),
    );
    let (bad_resp, notes) = recv_response_for(&mut passive_read, 10);
    assert_eq!(bad_resp["error"]["code"].as_i64(), Some(-32001));
    assert!(notes.is_empty(), "unexpected pre-auth notes: {notes:?}");

    write_rpc(
        &mut auth_write,
        &json!({"jsonrpc": "2.0", "id": 4, "method": "eval", "params": {"text": "10 + 5"}}),
    );
    let (eval2, _) = recv_response_for(&mut auth_read, 4);
    assert_eq!(eval2["result"]["display"].as_str(), Some("15 : Int"));

    match passive_read.get_mut().read(&mut buf) {
        Err(err) if matches!(err.kind(), ErrorKind::WouldBlock | ErrorKind::TimedOut) => {}
        other => panic!("invalid-token TCP client received broadcast bytes: {other:?}"),
    }

    // After authenticating, the client DOES receive subsequent broadcasts.
    passive_read
        .get_mut()
        .set_read_timeout(Some(Duration::from_secs(10)))
        .expect("restore timeout");
    write_rpc(
        &mut passive_write,
        &json!({"jsonrpc": "2.0", "id": 11, "method": "auth", "params": {"token": token}}),
    );
    let (good_resp, pre_notes) = recv_response_for(&mut passive_read, 11);
    assert_eq!(good_resp["result"]["authenticated"].as_bool(), Some(true));
    assert!(
        pre_notes.is_empty(),
        "unexpected pre-auth notes: {pre_notes:?}"
    );

    write_rpc(
        &mut auth_write,
        &json!({
            "jsonrpc": "2.0",
            "id": 5,
            "method": "eval",
            "params": {"text": "task {\n  Console.log \"now-visible\"\n  99 + 1\n}"}
        }),
    );
    let (eval3, _) = recv_response_for(&mut auth_read, 5);
    assert_eq!(eval3["result"]["display"].as_str(), Some("100 : Int"));

    let mut saw_output = false;
    let mut saw_result = false;
    for _ in 0..8 {
        let Some(frame) = read_rpc(&mut passive_read) else {
            break;
        };
        if frame["method"].as_str() == Some("output")
            && frame["params"]["text"]
                .as_str()
                .unwrap_or("")
                .contains("now-visible")
        {
            saw_output = true;
        }
        if frame["method"].as_str() == Some("result")
            && frame["params"]["display"].as_str() == Some("100 : Int")
        {
            saw_result = true;
        }
        if saw_output && saw_result {
            break;
        }
    }
    assert!(
        saw_output && saw_result,
        "expected authenticated TCP client to receive output ({saw_output}) and result ({saw_result}) broadcasts"
    );

    write_rpc(
        &mut auth_write,
        &json!({"jsonrpc": "2.0", "id": 6, "method": "shutdown"}),
    );
    let _ = recv_response_for(&mut auth_read, 6);

    let status = server.wait().expect("wait tcp server");
    assert!(status.success(), "tcp server exited non-zero: {status:?}");
    let _ = fs::remove_dir_all(&cache_dir);
}
