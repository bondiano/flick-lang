//! Interactive streaming session loop, broadcast notification rendering, and
//! `SIGINT` forwarding for `flick repl --connect` (`#1024`).

use std::collections::BTreeMap;
use std::io::{self, BufRead, BufReader, ErrorKind, Write};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, mpsc};
use std::{mem, thread};

use reedline::ValidationResult;
use serde_json::{Value, json};
#[cfg(unix)]
use signal_hook::consts::SIGINT;
#[cfg(unix)]
use signal_hook::iterator::{Handle as SignalHandle, Signals};

use super::connect::{ClientConn, next_request_id, parse_inspect_shortcut};
use crate::lsp::protocol;
use crate::repl::validator;

type PendingReplies = Arc<Mutex<BTreeMap<u64, mpsc::Sender<Value>>>>;

struct StreamSession {
    writer: Arc<Mutex<ClientConn>>,
    pending: PendingReplies,
    backend: Arc<Mutex<String>>,
    closed: Arc<AtomicBool>,
    output_lock: Arc<Mutex<()>>,
}

impl StreamSession {
    fn send_request(&self, method: &str, params: &Value) -> io::Result<Value> {
        if self.closed.load(Ordering::Acquire) {
            return Err(io::Error::new(
                ErrorKind::UnexpectedEof,
                "REPL server closed connection",
            ));
        }
        let id = next_request_id();
        let (tx, rx) = mpsc::channel();
        if let Ok(mut guard) = self.pending.lock() {
            guard.insert(id, tx);
        }
        let req = json!({
            "jsonrpc": "2.0",
            "id": id,
            "method": method,
            "params": params,
        });
        let write_res = self
            .writer
            .lock()
            .map_err(|_| io::Error::other("REPL writer lock poisoned"))
            .and_then(|mut guard| protocol::write(&mut *guard, &req));
        if let Err(err) = write_res {
            if let Ok(mut guard) = self.pending.lock() {
                guard.remove(&id);
            }
            return Err(err);
        }
        rx.recv()
            .map_err(|_| io::Error::new(ErrorKind::UnexpectedEof, "REPL server closed connection"))
    }

    fn shutdown(&self) {
        if let Ok(guard) = self.writer.lock() {
            guard.shutdown_both();
        }
    }
}

#[allow(clippy::too_many_lines)]
pub(super) fn run_interactive_stream(
    writer: ClientConn,
    mut reader: BufReader<ClientConn>,
    keep_going: bool,
) -> io::Result<bool> {
    let session = Arc::new(StreamSession {
        writer: Arc::new(Mutex::new(writer)),
        pending: Arc::new(Mutex::new(BTreeMap::new())),
        backend: Arc::new(Mutex::new("vm".to_owned())),
        closed: Arc::new(AtomicBool::new(false)),
        output_lock: Arc::new(Mutex::new(())),
    });

    let reader_session = Arc::clone(&session);
    let reader_handle = thread::Builder::new()
        .name("flick-repl-connect-in".to_owned())
        .spawn(move || {
            while let Ok(Some(msg)) = protocol::read(&mut reader) {
                if let Some(id) = msg.get("id").and_then(Value::as_u64) {
                    let waiter = reader_session
                        .pending
                        .lock()
                        .ok()
                        .and_then(|mut guard| guard.remove(&id));
                    if let Some(tx) = waiter {
                        let _ = tx.send(msg);
                    }
                    continue;
                }
                if let Some(method) = msg.get("method").and_then(Value::as_str) {
                    let params = msg.get("params").cloned().unwrap_or_else(|| json!({}));
                    handle_broadcast_notification(
                        method,
                        &params,
                        &reader_session.backend,
                        &reader_session.output_lock,
                    );
                }
            }
            reader_session.closed.store(true, Ordering::Release);
            if let Ok(mut guard) = reader_session.pending.lock() {
                guard.clear();
            }
        })?;

    #[cfg(unix)]
    let sig_guard = install_sigint_forwarder(Arc::clone(&session.writer))?;

    if let Ok(desc) = session.send_request("describe", &json!({}))
        && let Some(result) = desc.get("result")
    {
        let backend = result
            .get("backend")
            .and_then(Value::as_str)
            .unwrap_or("vm")
            .to_owned();
        if let Ok(mut guard) = session.backend.lock() {
            guard.clone_from(&backend);
        }
        let proto = result
            .get("protocol")
            .and_then(Value::as_str)
            .unwrap_or("flick-repl/0.1");
        if let Ok(_out_guard) = session.output_lock.lock() {
            let mut stderr = io::stderr();
            let _ = writeln!(stderr, "[{backend}] connected ({proto})");
            let _ = stderr.flush();
        }
    }

    let mut had_error = false;
    let stdin = io::stdin();
    let mut stdin_lock = stdin.lock();
    let mut pending_buf = String::new();

    loop {
        let mut raw_line = String::new();
        match stdin_lock.read_line(&mut raw_line) {
            Ok(0) => {
                if !pending_buf.trim().is_empty() {
                    let phrase = mem::take(&mut pending_buf);
                    if !submit_stream_line(&session, phrase.trim())? {
                        had_error = true;
                    }
                }
                break;
            }
            Ok(_) => {}
            Err(err) if err.kind() == ErrorKind::Interrupted => {
                pending_buf.clear();
                continue;
            }
            Err(err) => {
                session.shutdown();
                #[cfg(unix)]
                sig_guard.close();
                let _ = reader_handle.join();
                return Err(err);
            }
        }

        let trimmed = raw_line.trim();
        if pending_buf.is_empty() {
            if trimmed.is_empty() {
                continue;
            }
            if matches!(trimmed, ":quit" | ":q") {
                break;
            }
            if matches!(
                validator::validate_phrase(&raw_line),
                ValidationResult::Incomplete
            ) {
                pending_buf.push_str(&raw_line);
                continue;
            }
            if !submit_stream_line(&session, trimmed)? {
                had_error = true;
                if !keep_going && session.closed.load(Ordering::Acquire) {
                    break;
                }
            }
        } else {
            if trimmed.is_empty() {
                let phrase = mem::take(&mut pending_buf);
                if !submit_stream_line(&session, phrase.trim())? {
                    had_error = true;
                }
                continue;
            }
            pending_buf.push_str(&raw_line);
            if matches!(
                validator::validate_phrase(&pending_buf),
                ValidationResult::Complete
            ) && !raw_line.starts_with(' ')
                && !raw_line.starts_with('\t')
            {
                let phrase = mem::take(&mut pending_buf);
                if !submit_stream_line(&session, phrase.trim())? {
                    had_error = true;
                }
            }
        }
    }

    session.shutdown();
    #[cfg(unix)]
    sig_guard.close();
    let _ = reader_handle.join();
    Ok(had_error)
}

#[cfg(unix)]
struct SigintGuard {
    handle: SignalHandle,
    thread: Option<thread::JoinHandle<()>>,
}

#[cfg(unix)]
impl SigintGuard {
    fn close(mut self) {
        self.handle.close();
        if let Some(t) = self.thread.take() {
            let _ = t.join();
        }
    }
}

#[cfg(unix)]
fn install_sigint_forwarder(writer: Arc<Mutex<ClientConn>>) -> io::Result<SigintGuard> {
    let mut signals = Signals::new([SIGINT])?;
    let handle = signals.handle();
    let thread = thread::Builder::new()
        .name("flick-repl-connect-sigint".to_owned())
        .spawn(move || {
            for _ in signals.forever() {
                let id = next_request_id();
                let req = json!({
                    "jsonrpc": "2.0",
                    "id": id,
                    "method": "interrupt",
                    "params": {},
                });
                if let Ok(mut guard) = writer.lock() {
                    let _ = protocol::write(&mut *guard, &req);
                }
            }
        })?;
    Ok(SigintGuard {
        handle,
        thread: Some(thread),
    })
}

fn submit_stream_line(session: &StreamSession, line: &str) -> io::Result<bool> {
    let (method, params, broadcasts_output) = if line == ":restart" {
        ("restart", json!({}), true)
    } else if line == ":interrupt" {
        ("interrupt", json!({}), true)
    } else if line == ":status" {
        ("describe", json!({}), false)
    } else if let Some(rest) = line.strip_prefix(":backend ") {
        ("setBackend", json!({ "backend": rest.trim() }), true)
    } else if let Some((cmd, arg)) = parse_inspect_shortcut(line) {
        ("inspect", json!({ "kind": cmd, "target": arg }), false)
    } else {
        ("eval", json!({ "text": line }), true)
    };

    let resp = session.send_request(method, &params)?;
    let _out_guard = session.output_lock.lock();
    let mut stdout = io::stdout();
    let mut stderr = io::stderr();
    if let Some(err) = resp.get("error") {
        writeln!(
            stderr,
            "{}",
            err.get("message")
                .and_then(Value::as_str)
                .unwrap_or("RPC error")
        )?;
        stderr.flush()?;
        return Ok(false);
    }
    let result = resp.get("result").cloned().unwrap_or(Value::Null);
    if method == "describe" {
        let backend = result
            .get("backend")
            .and_then(Value::as_str)
            .unwrap_or("vm");
        let proto = result
            .get("protocol")
            .and_then(Value::as_str)
            .unwrap_or("flick-repl/0.1");
        writeln!(stdout, "backend: {backend} ({proto})")?;
        stdout.flush()?;
        return Ok(true);
    }
    if !broadcasts_output {
        if let Some(out) = result.get("stdout").and_then(Value::as_str)
            && !out.is_empty()
        {
            write!(stdout, "{out}")?;
        }
        if result.get("ok").and_then(Value::as_bool) == Some(false) {
            let msg = result
                .get("error")
                .and_then(Value::as_str)
                .unwrap_or("inspect failed");
            writeln!(stderr, "{msg}")?;
            stderr.flush()?;
            return Ok(false);
        }
        if let Some(out) = result.get("output").and_then(Value::as_str)
            && !out.is_empty()
        {
            writeln!(stdout, "{out}")?;
        }
        stdout.flush()?;
        return Ok(true);
    }
    let ok = result.get("ok").and_then(Value::as_bool).unwrap_or(true);
    let interrupted = result.get("interrupted").and_then(Value::as_bool) == Some(true);
    if !ok
        && !interrupted
        && result
            .get("diagnostics")
            .and_then(Value::as_array)
            .is_none_or(Vec::is_empty)
        && let Some(msg) = result.get("error").and_then(Value::as_str)
    {
        writeln!(stderr, "{msg}")?;
        stderr.flush()?;
    }
    Ok(ok || interrupted)
}

fn handle_broadcast_notification(
    method: &str,
    params: &Value,
    backend_state: &Arc<Mutex<String>>,
    output_lock: &Arc<Mutex<()>>,
) {
    let _guard = output_lock.lock();
    let mut stdout = io::stdout();
    let mut stderr = io::stderr();
    match method {
        "output" => {
            if let Some(text) = params.get("text").and_then(Value::as_str)
                && !text.is_empty()
            {
                let _ = write!(stdout, "{text}");
                if params.get("truncated").and_then(Value::as_bool) == Some(true) {
                    let _ = writeln!(stdout, "\n[output truncated]");
                }
                let _ = stdout.flush();
            }
        }
        "result" => {
            if let Some(display) = params.get("display").and_then(Value::as_str)
                && !display.is_empty()
            {
                let _ = writeln!(stdout, "=> {display}");
                let _ = stdout.flush();
            }
        }
        "diagnostics" => {
            if let Some(diags) = params.get("diagnostics").and_then(Value::as_array) {
                for diag in diags {
                    let _ = writeln!(stderr, "{}", format_diagnostic_line(diag));
                }
                let _ = stderr.flush();
            }
        }
        "state" => {
            if let Some(b) = params.get("backend").and_then(Value::as_str)
                && let Ok(mut guard) = backend_state.lock()
            {
                b.clone_into(&mut guard);
            }
            let backend = backend_state
                .lock()
                .map_or_else(|_| "vm".to_owned(), |g| g.clone());
            let status = params
                .get("status")
                .and_then(Value::as_str)
                .unwrap_or("unknown");
            let line = format_state_line(&backend, status, params);
            let _ = writeln!(stderr, "{line}");
            let _ = stderr.flush();
        }
        _ => {}
    }
}

/// Formats one JSON-RPC diagnostic object into `file:line:col: msg`.
#[must_use]
pub(crate) fn format_diagnostic_line(diag: &Value) -> String {
    let file = diag.get("file").and_then(Value::as_str);
    let line = diag.get("line").and_then(Value::as_u64).unwrap_or(1);
    let col = diag.get("column").and_then(Value::as_u64).unwrap_or(1);
    let msg = diag
        .get("message")
        .and_then(Value::as_str)
        .unwrap_or("error");
    match file {
        Some(f) if !f.is_empty() => format!("{f}:{line}:{col}: {msg}"),
        _ => format!("{line}:{col}: {msg}"),
    }
}

/// Formats one JSON-RPC `state` notification into a human status line.
#[must_use]
pub(crate) fn format_state_line(backend: &str, status: &str, params: &Value) -> String {
    match status {
        "busy" => format!("[{backend}] busy"),
        "idle" => {
            if params.get("interrupted").and_then(Value::as_bool) == Some(true) {
                format!("[{backend}] interrupted")
            } else {
                format!("[{backend}] idle")
            }
        }
        "restarted" => {
            let mut out = format!("[{backend}] restarted");
            if let Some(summary) = params.get("summary").and_then(Value::as_str)
                && !summary.is_empty()
            {
                out.push_str(": ");
                out.push_str(summary);
            }
            if let Some(lost) = params.get("lostBindings").and_then(Value::as_array)
                && !lost.is_empty()
            {
                let names: Vec<&str> = lost.iter().filter_map(Value::as_str).collect();
                out.push_str(" (lost: ");
                out.push_str(&names.join(", "));
                out.push(')');
            }
            out
        }
        other => format!("[{backend}] {other}"),
    }
}
