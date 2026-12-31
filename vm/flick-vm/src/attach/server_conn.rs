//! Accept loops, peer authentication handshakes, and frame pumping for [`super::AttachServer`].

use std::io::{self, BufReader, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::Sender;
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

#[cfg(unix)]
use std::os::unix::net::{UnixListener, UnixStream};

use flick_core::repl::framing::{read_json_frame, write_json_frame};
use serde_json::{Value, json};

use super::auth::AuthToken;
#[cfg(any(target_os = "linux", target_os = "android"))]
use super::auth::verify_unix_peer_uid;
use super::config::{AttachDiagnosticEvent, AttachDiagnosticSink};
use super::server::{CLIENT_LEFT, QueuedAttachWork, SharedFrameWriter};
use super::wire::AuthParams;

const ACCEPT_POLL_INTERVAL: Duration = Duration::from_millis(25);
const PRE_AUTH_TIMEOUT: Duration = Duration::from_secs(5);
const SESSION_POLL_TIMEOUT: Duration = Duration::from_millis(100);

struct ActiveSessionGuard(Arc<AtomicBool>);

impl Drop for ActiveSessionGuard {
    fn drop(&mut self) {
        self.0.store(false, Ordering::Release);
    }
}

#[cfg(unix)]
pub(super) fn spawn_unix_accept_loop(
    listener: UnixListener,
    #[cfg(any(target_os = "linux", target_os = "android"))] expected_uid: u32,
    work_tx: Sender<QueuedAttachWork>,
    eval_interrupt: Arc<AtomicBool>,
    shutdown: Arc<AtomicBool>,
    diagnostics: Arc<dyn AttachDiagnosticSink>,
) -> io::Result<JoinHandle<()>> {
    let session_active = Arc::new(AtomicBool::new(false));
    thread::Builder::new()
        .name("flick-attach-unix".to_owned())
        .spawn(move || {
            let mut client_handles: Vec<JoinHandle<()>> = Vec::new();
            while !shutdown.load(Ordering::Acquire) {
                client_handles.retain(|h| !h.is_finished());
                match listener.accept() {
                    Ok((stream, _)) => {
                        let _ = stream.set_nonblocking(false);
                        #[cfg(any(target_os = "linux", target_os = "android"))]
                        if let Err(reason) = verify_unix_peer_uid(&stream, expected_uid) {
                            diagnostics.on_event(&AttachDiagnosticEvent::ConnectionRefused {
                                peer: "unix".to_owned(),
                                reason: reason.clone(),
                            });
                            let mut s = stream;
                            let _ = write_refusal(&mut s, &reason);
                            continue;
                        }
                        if session_active.swap(true, Ordering::AcqRel) {
                            let reason = "attach session already active".to_owned();
                            diagnostics.on_event(&AttachDiagnosticEvent::ConnectionRefused {
                                peer: "unix".to_owned(),
                                reason: reason.clone(),
                            });
                            let mut s = stream;
                            let _ = write_refusal(&mut s, &reason);
                            continue;
                        }
                        let guard = ActiveSessionGuard(Arc::clone(&session_active));
                        let tx = work_tx.clone();
                        let intr = Arc::clone(&eval_interrupt);
                        let stop = Arc::clone(&shutdown);
                        let diag = Arc::clone(&diagnostics);
                        if let Ok(handle) = thread::Builder::new()
                            .name("flick-attach-session".to_owned())
                            .spawn(move || {
                                let _guard = guard;
                                handle_unix_client(stream, &tx, &intr, &stop, diag.as_ref());
                            })
                        {
                            client_handles.push(handle);
                        }
                    }
                    Err(err) if err.kind() == io::ErrorKind::WouldBlock => {
                        thread::sleep(ACCEPT_POLL_INTERVAL);
                    }
                    Err(_) => {
                        if shutdown.load(Ordering::Acquire) {
                            break;
                        }
                        thread::sleep(ACCEPT_POLL_INTERVAL);
                    }
                }
            }
            for h in client_handles {
                let _ = h.join();
            }
        })
}

pub(super) fn spawn_tcp_accept_loop(
    listener: TcpListener,
    token: AuthToken,
    work_tx: Sender<QueuedAttachWork>,
    eval_interrupt: Arc<AtomicBool>,
    shutdown: Arc<AtomicBool>,
    diagnostics: Arc<dyn AttachDiagnosticSink>,
) -> io::Result<JoinHandle<()>> {
    let session_active = Arc::new(AtomicBool::new(false));
    thread::Builder::new()
        .name("flick-attach-tcp".to_owned())
        .spawn(move || {
            let mut client_handles: Vec<JoinHandle<()>> = Vec::new();
            while !shutdown.load(Ordering::Acquire) {
                client_handles.retain(|h| !h.is_finished());
                match listener.accept() {
                    Ok((stream, peer_addr)) => {
                        let _ = stream.set_nonblocking(false);
                        let _ = stream.set_nodelay(true);
                        let peer = peer_addr.to_string();
                        if session_active.swap(true, Ordering::AcqRel) {
                            let reason = "attach session already active".to_owned();
                            diagnostics.on_event(&AttachDiagnosticEvent::ConnectionRefused {
                                peer,
                                reason: reason.clone(),
                            });
                            let mut s = stream;
                            let _ = write_refusal(&mut s, &reason);
                            continue;
                        }
                        let guard = ActiveSessionGuard(Arc::clone(&session_active));
                        let tok = token.clone();
                        let tx = work_tx.clone();
                        let intr = Arc::clone(&eval_interrupt);
                        let stop = Arc::clone(&shutdown);
                        let diag = Arc::clone(&diagnostics);
                        if let Ok(handle) = thread::Builder::new()
                            .name("flick-attach-session".to_owned())
                            .spawn(move || {
                                let _guard = guard;
                                handle_tcp_client(
                                    stream,
                                    &peer,
                                    &tok,
                                    &tx,
                                    &intr,
                                    &stop,
                                    diag.as_ref(),
                                );
                            })
                        {
                            client_handles.push(handle);
                        }
                    }
                    Err(err) if err.kind() == io::ErrorKind::WouldBlock => {
                        thread::sleep(ACCEPT_POLL_INTERVAL);
                    }
                    Err(_) => {
                        if shutdown.load(Ordering::Acquire) {
                            break;
                        }
                        thread::sleep(ACCEPT_POLL_INTERVAL);
                    }
                }
            }
            for h in client_handles {
                let _ = h.join();
            }
        })
}

#[cfg(unix)]
fn handle_unix_client(
    stream: UnixStream,
    work_tx: &Sender<QueuedAttachWork>,
    eval_interrupt: &Arc<AtomicBool>,
    shutdown: &Arc<AtomicBool>,
    diagnostics: &dyn AttachDiagnosticSink,
) {
    let Ok(writer_stream) = stream.try_clone() else {
        return;
    };
    let _ = stream.set_read_timeout(Some(SESSION_POLL_TIMEOUT));
    let mut reader = BufReader::new(stream);
    let writer: SharedFrameWriter = Arc::new(Mutex::new(Box::new(writer_stream)));
    diagnostics.on_event(&AttachDiagnosticEvent::ClientConnected {
        peer: "unix".to_owned(),
    });
    pump_authenticated_frames(&mut reader, &writer, work_tx, eval_interrupt, shutdown);
    diagnostics.on_event(&AttachDiagnosticEvent::ClientDisconnected {
        peer: "unix".to_owned(),
    });
}

fn handle_tcp_client(
    stream: TcpStream,
    peer: &str,
    expected_token: &AuthToken,
    work_tx: &Sender<QueuedAttachWork>,
    eval_interrupt: &Arc<AtomicBool>,
    shutdown: &Arc<AtomicBool>,
    diagnostics: &dyn AttachDiagnosticSink,
) {
    let Ok(mut writer_stream) = stream.try_clone() else {
        return;
    };
    let _ = stream.set_read_timeout(Some(PRE_AUTH_TIMEOUT));
    let mut reader = BufReader::new(stream);
    let deadline = Instant::now() + PRE_AUTH_TIMEOUT;
    let first_msg: Option<Value> = loop {
        if shutdown.load(Ordering::Acquire) || Instant::now() >= deadline {
            break None;
        }
        match read_json_frame(&mut reader) {
            Ok(msg) => break msg,
            Err(err)
                if matches!(
                    err.kind(),
                    io::ErrorKind::WouldBlock | io::ErrorKind::TimedOut
                ) => {}
            Err(_) => break None,
        }
    };
    let Some(msg) = first_msg else {
        diagnostics.on_event(&AttachDiagnosticEvent::ConnectionRefused {
            peer: peer.to_owned(),
            reason: "missing authentication handshake".to_owned(),
        });
        let _ = write_refusal(&mut writer_stream, "authentication required");
        return;
    };
    let req_id = msg.get("id").cloned().unwrap_or(Value::Null);
    let method = msg.get("method").and_then(Value::as_str).unwrap_or("");
    let auth_ok = if method == "auth" {
        msg.get("params")
            .cloned()
            .and_then(|p| serde_json::from_value::<AuthParams>(p).ok())
            .is_some_and(|params| expected_token.verify(&params.token))
    } else {
        false
    };
    if !auth_ok {
        diagnostics.on_event(&AttachDiagnosticEvent::ConnectionRefused {
            peer: peer.to_owned(),
            reason: "missing or invalid token".to_owned(),
        });
        let err_frame = json!({
            "jsonrpc": "2.0",
            "id": req_id,
            "error": {
                "code": -32001,
                "message": "authentication refused: missing or invalid attach token",
            },
        });
        let _ = write_json_frame(&mut writer_stream, &err_frame);
        return;
    }
    let ack = json!({
        "jsonrpc": "2.0",
        "id": req_id,
        "result": { "authenticated": true },
    });
    if write_json_frame(&mut writer_stream, &ack).is_err() {
        return;
    }
    let _ = reader
        .get_ref()
        .set_read_timeout(Some(SESSION_POLL_TIMEOUT));
    let writer: SharedFrameWriter = Arc::new(Mutex::new(Box::new(writer_stream)));
    diagnostics.on_event(&AttachDiagnosticEvent::ClientConnected {
        peer: peer.to_owned(),
    });
    pump_authenticated_frames(&mut reader, &writer, work_tx, eval_interrupt, shutdown);
    diagnostics.on_event(&AttachDiagnosticEvent::ClientDisconnected {
        peer: peer.to_owned(),
    });
}

fn pump_authenticated_frames(
    reader: &mut impl io::BufRead,
    writer: &SharedFrameWriter,
    work_tx: &Sender<QueuedAttachWork>,
    eval_interrupt: &Arc<AtomicBool>,
    shutdown: &Arc<AtomicBool>,
) {
    while !shutdown.load(Ordering::Acquire) {
        let frame: Value = match read_json_frame(reader) {
            Ok(Some(v)) => v,
            Err(err)
                if matches!(
                    err.kind(),
                    io::ErrorKind::WouldBlock | io::ErrorKind::TimedOut
                ) =>
            {
                continue;
            }
            Ok(None) | Err(_) => break,
        };
        let id = frame.get("id").cloned().unwrap_or(Value::Null);
        let Some(method) = frame.get("method").and_then(Value::as_str) else {
            send_direct_err(writer, &id, -32600, "missing method in request");
            continue;
        };
        let params = frame.get("params").cloned().unwrap_or_else(|| json!({}));
        match method {
            "auth" => {
                send_direct_ok(writer, &id, &json!({ "authenticated": true }));
            }
            "interrupt" => {
                eval_interrupt.store(true, Ordering::Release);
                if !id.is_null() {
                    send_direct_ok(writer, &id, &json!({ "interrupted": true }));
                }
            }
            "describe" | "listGlobals" | "showValue" | "eval" | "hotSwap" | "saveImage"
            | "debug/claim" | "debug/release" | "debug/command" | "debug/state" => {
                if matches!(method, "eval" | "showValue") {
                    eval_interrupt.store(false, Ordering::Release);
                }
                if work_tx
                    .send(QueuedAttachWork {
                        id,
                        method: method.to_owned(),
                        params,
                        writer: Arc::clone(writer),
                    })
                    .is_err()
                {
                    break;
                }
            }
            other => {
                send_direct_err(writer, &id, -32601, &format!("unknown method `{other}`"));
            }
        }
    }
    eval_interrupt.store(true, Ordering::Release);
    // Before another client is let in, so its requests come after this.
    let _ = work_tx.send(QueuedAttachWork {
        id: Value::Null,
        method: CLIENT_LEFT.to_owned(),
        params: Value::Null,
        writer: Arc::clone(writer),
    });
}

fn send_direct_ok(writer: &SharedFrameWriter, id: &Value, result: &Value) {
    let msg = json!({ "jsonrpc": "2.0", "id": id, "result": result });
    if let Ok(mut guard) = writer.lock() {
        let _ = write_json_frame(&mut *guard, &msg);
    }
}

fn send_direct_err(writer: &SharedFrameWriter, id: &Value, code: i64, message: &str) {
    let msg = json!({
        "jsonrpc": "2.0",
        "id": id,
        "error": { "code": code, "message": message },
    });
    if let Ok(mut guard) = writer.lock() {
        let _ = write_json_frame(&mut *guard, &msg);
    }
}

fn write_refusal(output: &mut impl Write, message: &str) -> io::Result<()> {
    let msg = json!({
        "jsonrpc": "2.0",
        "id": Value::Null,
        "error": { "code": -32001, "message": message },
    });
    write_json_frame(output, &msg)
}
