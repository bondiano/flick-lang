//! Accept loops, peer authentication handshakes, and frame pumping for [`super::AttachServer`].

use std::collections::VecDeque;
use std::io::{self, BufRead, BufReader, Read, Write};
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::Sender;
use std::sync::{Arc, Mutex, PoisonError, Weak};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

#[cfg(unix)]
use std::os::unix::net::{UnixListener, UnixStream};

use flick_core::repl::framing::{read_json_frame_until, write_json_frame};
use serde_json::{Value, json};

use super::auth::AuthToken;
#[cfg(any(target_os = "linux", target_os = "android"))]
use super::auth::verify_unix_peer_uid;
use super::config::{AttachDiagnosticEvent, AttachDiagnosticSink};
use super::server::{CLIENT_LEFT, QueuedAttachWork, SharedFrameWriter};
use super::wire::AuthParams;

const ACCEPT_POLL_INTERVAL: Duration = Duration::from_millis(25);
/// How long a TCP peer may take to say its token.
const PRE_AUTH_TIMEOUT: Duration = Duration::from_secs(5);
const SESSION_POLL_TIMEOUT: Duration = Duration::from_millis(100);
/// How long a client may take none of a reply. The program waits for it.
const WRITE_TIMEOUT: Duration = Duration::from_secs(2);
/// How many TCP peers are heard at a time, the client included. As many more
/// may be on their way out.
const MAX_PEERS: usize = 16;
const SESSION_ACTIVE: &str = "attach session already active";

/// The flag of the host process that was asked to end, once `main` runs.
pub(super) type ProcessInterrupt = Arc<Mutex<Option<Arc<AtomicBool>>>>;

pub(super) fn asked_to_end(process: &ProcessInterrupt) -> bool {
    (process.lock())
        .unwrap_or_else(PoisonError::into_inner)
        .as_ref()
        .is_some_and(|flag| flag.load(Ordering::Acquire))
}

/// What the connections of one server share.
#[derive(Clone)]
pub(super) struct Connections {
    pub(super) work_tx: Sender<QueuedAttachWork>,
    pub(super) eval_interrupt: Arc<AtomicBool>,
    pub(super) process_interrupt: ProcessInterrupt,
    pub(super) shutdown: Arc<AtomicBool>,
    pub(super) diagnostics: Arc<dyn AttachDiagnosticSink>,
    /// A client is attached.
    pub(super) active: Arc<AtomicBool>,
}

struct ActiveSessionGuard(Arc<AtomicBool>);

impl Drop for ActiveSessionGuard {
    fn drop(&mut self) {
        self.0.store(false, Ordering::Release);
    }
}

impl Connections {
    fn ended(&self) -> bool {
        self.shutdown.load(Ordering::Acquire)
    }

    /// The place of the one client, unless another has it.
    fn enter(&self) -> Option<ActiveSessionGuard> {
        (!self.active.swap(true, Ordering::AcqRel))
            .then(|| ActiveSessionGuard(Arc::clone(&self.active)))
    }

    fn refused(&self, peer: &str, reason: &str) {
        self.diagnostics
            .on_event(&AttachDiagnosticEvent::ConnectionRefused {
                peer: peer.to_owned(),
                reason: reason.to_owned(),
            });
    }

    /// Ends the phrase that runs when the process was asked to end.
    fn pass_process_interrupt(&self) {
        if asked_to_end(&self.process_interrupt) {
            self.eval_interrupt.store(true, Ordering::Release);
        }
    }

    /// Serves the client behind `reader` until it leaves.
    fn serve<W: Write + Send + 'static>(&self, reader: &mut impl BufRead, writer: W, peer: &str) {
        let gone = Arc::new(AtomicBool::new(false));
        let writer: SharedFrameWriter = Arc::new(Mutex::new(Box::new(Replies {
            stream: writer,
            gone: Arc::clone(&gone),
        })));
        self.diagnostics
            .on_event(&AttachDiagnosticEvent::ClientConnected {
                peer: peer.to_owned(),
            });
        self.pump_authenticated_frames(reader, &writer, &gone);
        self.diagnostics
            .on_event(&AttachDiagnosticEvent::ClientDisconnected {
                peer: peer.to_owned(),
            });
    }

    /// Accepts peers until the server ends and gives each to `serve`, which
    /// may leave a thread for it.
    fn accept<S>(
        &self,
        mut accept: impl FnMut() -> io::Result<S>,
        mut serve: impl FnMut(S, usize) -> Option<JoinHandle<()>>,
    ) {
        let mut peers: Vec<JoinHandle<()>> = Vec::new();
        while !self.ended() {
            peers.retain(|peer| !peer.is_finished());
            match accept() {
                Ok(stream) => peers.extend(serve(stream, peers.len())),
                Err(_) => thread::sleep(ACCEPT_POLL_INTERVAL),
            }
        }
        for peer in peers {
            let _ = peer.join();
        }
    }
}

/// Replies to a client. One that takes nothing of them for `WRITE_TIMEOUT` is
/// gone, so the replies after that cost the program nothing.
struct Replies<W> {
    stream: W,
    gone: Arc<AtomicBool>,
}

impl<W: Write> Write for Replies<W> {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        if self.gone.load(Ordering::Acquire) {
            return Err(io::ErrorKind::BrokenPipe.into());
        }
        let written = self.stream.write(buf);
        if matches!(&written, Err(err) if err.kind() != io::ErrorKind::Interrupted) {
            self.gone.store(true, Ordering::Release);
        }
        written
    }

    fn flush(&mut self) -> io::Result<()> {
        self.stream.flush()
    }
}

fn session_thread(run: impl FnOnce() + Send + 'static) -> Option<JoinHandle<()>> {
    let name = "flick-attach-session".to_owned();
    thread::Builder::new().name(name).spawn(run).ok()
}

#[cfg(unix)]
pub(super) fn spawn_unix_accept_loop(
    listener: UnixListener,
    #[cfg(any(target_os = "linux", target_os = "android"))] expected_uid: u32,
    connections: Connections,
) -> io::Result<JoinHandle<()>> {
    let serve = move |mut stream: UnixStream, connections: &Connections| {
        let _ = stream.set_nonblocking(false);
        let _ = stream.set_write_timeout(Some(WRITE_TIMEOUT));
        #[cfg(any(target_os = "linux", target_os = "android"))]
        if let Err(reason) = verify_unix_peer_uid(&stream, expected_uid) {
            connections.refused("unix", &reason);
            let _ = write_refusal(&mut stream, &reason);
            return None;
        }
        let Some(guard) = connections.enter() else {
            connections.refused("unix", SESSION_ACTIVE);
            let _ = write_refusal(&mut stream, SESSION_ACTIVE);
            return None;
        };
        let connections = connections.clone();
        session_thread(move || {
            let _guard = guard;
            let _ = stream.set_read_timeout(Some(SESSION_POLL_TIMEOUT));
            if let Ok(writer) = stream.try_clone() {
                connections.serve(&mut BufReader::new(stream), writer, "unix");
            }
        })
    };
    thread::Builder::new()
        .name("flick-attach-unix".to_owned())
        .spawn(move || {
            let accept = || listener.accept().map(|(stream, _)| stream);
            connections.accept(accept, |stream, _| serve(stream, &connections));
        })
}

pub(super) fn spawn_tcp_accept_loop(
    listener: TcpListener,
    token: AuthToken,
    connections: Connections,
) -> io::Result<JoinHandle<()>> {
    // The peers that have not said their token, from the oldest.
    let mut silent: VecDeque<Weak<AtomicBool>> = VecDeque::new();
    let mut serve =
        move |(mut stream, peer): (TcpStream, SocketAddr), others, all: &Connections| {
            let _ = stream.set_nonblocking(false);
            let _ = stream.set_nodelay(true);
            let _ = stream.set_write_timeout(Some(WRITE_TIMEOUT));
            let peer = peer.to_string();
            silent.retain(|peer| peer.strong_count() > 0);
            if others >= MAX_PEERS {
                // One that says nothing keeps nobody out: the oldest leaves.
                let oldest = (others < 2 * MAX_PEERS)
                    .then(|| silent.pop_front())
                    .flatten();
                let Some(leaves) = oldest.and_then(|peer| peer.upgrade()) else {
                    let reason = "too many connections";
                    all.refused(&peer, reason);
                    let _ = write_refusal(&mut stream, reason);
                    return None;
                };
                leaves.store(true, Ordering::Release);
            }
            let leaves = Arc::new(AtomicBool::new(false));
            silent.push_back(Arc::downgrade(&leaves));
            let (token, all) = (token.clone(), all.clone());
            session_thread(move || handle_tcp_client(stream, &peer, &token, leaves, &all))
        };
    thread::Builder::new()
        .name("flick-attach-tcp".to_owned())
        .spawn(move || {
            let accept = || listener.accept();
            connections.accept(accept, |stream, others| serve(stream, others, &connections));
        })
}

/// Lets a peer with the token in. One without it is no client yet: it takes
/// nobody's place and has `PRE_AUTH_TIMEOUT` in all.
fn handle_tcp_client(
    stream: TcpStream,
    peer: &str,
    expected_token: &AuthToken,
    leaves: Arc<AtomicBool>,
    connections: &Connections,
) {
    let Ok(mut writer) = stream.try_clone() else {
        return;
    };
    let _ = stream.set_read_timeout(Some(SESSION_POLL_TIMEOUT));
    let mut reader = BufReader::new(stream);
    let deadline = Instant::now() + PRE_AUTH_TIMEOUT;
    let late =
        || connections.ended() || leaves.load(Ordering::Acquire) || Instant::now() >= deadline;
    let first_msg: Option<Value> = loop {
        if late() {
            break None;
        }
        match read_json_frame_until(&mut reader, &late) {
            Ok(msg) => break msg,
            Err(err) if waits(&err) => {}
            Err(_) => break None,
        }
    };
    let Some(msg) = first_msg else {
        connections.refused(peer, "missing authentication handshake");
        let _ = write_refusal(&mut writer, "authentication required");
        return;
    };
    drop(leaves);
    let req_id = msg.get("id").cloned().unwrap_or(Value::Null);
    let auth_ok = msg.get("method").and_then(Value::as_str) == Some("auth")
        && msg
            .get("params")
            .cloned()
            .and_then(|p| serde_json::from_value::<AuthParams>(p).ok())
            .is_some_and(|params| expected_token.verify(&params.token));
    let entered = if auth_ok {
        connections.enter().ok_or((SESSION_ACTIVE, SESSION_ACTIVE))
    } else {
        Err((
            "missing or invalid token",
            "authentication refused: missing or invalid attach token",
        ))
    };
    let _guard = match entered {
        Ok(guard) => guard,
        Err((reason, message)) => {
            connections.refused(peer, reason);
            let _ = write_json_frame(&mut writer, &refusal(&req_id, message));
            return;
        }
    };
    let ack = json!({
        "jsonrpc": "2.0",
        "id": req_id,
        "result": { "authenticated": true },
    });
    if write_json_frame(&mut writer, &ack).is_ok() {
        connections.serve(&mut reader, writer, peer);
        leave(reader.get_mut());
    }
}

/// Ends the connection of a client that may still ask. One that is closed over
/// unread questions is reset, and the answers on their way are lost with it, so
/// they are read for as long as they come, and no longer than an answer waits.
fn leave(stream: &mut TcpStream) {
    let until = Instant::now() + WRITE_TIMEOUT;
    let _ = stream.shutdown(Shutdown::Write);
    let mut unread = [0; 4096];
    while Instant::now() < until && matches!(stream.read(&mut unread), Ok(1..)) {}
}

/// A read timeout between two frames.
fn waits(err: &io::Error) -> bool {
    matches!(
        err.kind(),
        io::ErrorKind::WouldBlock | io::ErrorKind::TimedOut
    )
}

impl Connections {
    fn pump_authenticated_frames(
        &self,
        reader: &mut impl BufRead,
        writer: &SharedFrameWriter,
        gone: &Arc<AtomicBool>,
    ) {
        let (work_tx, eval_interrupt) = (&self.work_tx, &self.eval_interrupt);
        let over = || {
            self.pass_process_interrupt();
            self.ended() || gone.load(Ordering::Acquire)
        };
        while !over() {
            let frame: Value = match read_json_frame_until(reader, &over) {
                Ok(Some(v)) => v,
                Err(err) if waits(&err) => continue,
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
                            gone: Arc::clone(gone),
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
        gone.store(true, Ordering::Release);
        // Before another client is let in, so its requests come after this.
        let _ = work_tx.send(QueuedAttachWork {
            id: Value::Null,
            method: CLIENT_LEFT.to_owned(),
            params: Value::Null,
            writer: Arc::clone(writer),
            gone: Arc::clone(gone),
        });
    }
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

fn refusal(id: &Value, message: &str) -> Value {
    json!({
        "jsonrpc": "2.0",
        "id": id,
        "error": { "code": -32001, "message": message },
    })
}

fn write_refusal(output: &mut impl Write, message: &str) -> io::Result<()> {
    write_json_frame(output, &refusal(&Value::Null, message))
}
