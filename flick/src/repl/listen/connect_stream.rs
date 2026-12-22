//! Interactive streaming session loop, broadcast notification rendering, and
//! `SIGINT` forwarding for `flick repl --connect` (`#1024`).

mod terminal;

use std::collections::BTreeMap;
use std::io::{self, BufRead, BufReader, ErrorKind, Write};
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, mpsc};
use std::{mem, thread};

use reedline::ValidationResult;
use serde_json::{Value, json};
#[cfg(unix)]
use signal_hook::consts::SIGINT;
#[cfg(unix)]
use signal_hook::iterator::{Handle as SignalHandle, Signals};

use super::connect::{ClientConn, ConnectCommandRoute, next_request_id, route_connect_line};
use crate::lsp::protocol;
use crate::repl::editor::TerminalEditor;
use crate::repl::terminal::available;
use crate::repl::{DispatchState, validator};

type PendingReplies = Arc<Mutex<BTreeMap<u64, mpsc::Sender<Value>>>>;

struct StreamSession {
    writer: Arc<Mutex<ClientConn>>,
    pending: PendingReplies,
    backend: Arc<Mutex<String>>,
    module: Arc<Mutex<Option<String>>>,
    closed: AtomicBool,
    // Reedline consumes and clears its break signal. Keep the EOF flag for
    // pending requests independent so a late signature lookup cannot hang.
    break_signal: Arc<AtomicBool>,
    output_lock: Arc<Mutex<()>>,
    epoch: Arc<AtomicU64>,
    interrupt: Arc<AtomicBool>,
}

impl StreamSession {
    fn send_request(&self, method: &str, params: &Value) -> io::Result<Value> {
        let id = next_request_id();
        let (tx, rx) = mpsc::channel();
        {
            let mut guard = self
                .pending
                .lock()
                .map_err(|_| io::Error::other("REPL pending replies lock poisoned"))?;
            if self.closed.load(Ordering::Acquire) {
                return Err(io::Error::new(
                    ErrorKind::UnexpectedEof,
                    "REPL server closed connection",
                ));
            }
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

pub(super) fn run_interactive_stream(
    writer: ClientConn,
    mut reader: BufReader<ClientConn>,
    keep_going: bool,
    project_root: &Path,
    color: bool,
) -> io::Result<bool> {
    let interactive = available();
    let (notify, messages) = mpsc::channel();
    let session = Arc::new(StreamSession {
        writer: Arc::new(Mutex::new(writer)),
        pending: Arc::new(Mutex::new(BTreeMap::new())),
        backend: Arc::new(Mutex::new("vm".to_owned())),
        module: Arc::default(),
        closed: AtomicBool::new(false),
        break_signal: Arc::default(),
        output_lock: Arc::new(Mutex::new(())),
        epoch: Arc::default(),
        interrupt: Arc::default(),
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
                    reader_session.notify(method, &params, interactive.then_some(&notify));
                }
            }
            reader_session.closed.store(true, Ordering::Release);
            reader_session.break_signal.store(true, Ordering::Release);
            if let Ok(mut guard) = reader_session.pending.lock() {
                guard.clear();
            }
        })?;

    #[cfg(unix)]
    let sig_guard =
        install_sigint_forwarder(Arc::clone(&session.writer), Arc::clone(&session.interrupt))?;

    let mut capabilities = Value::Null;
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
        capabilities = result["capabilities"].clone();
        session.update_module(result);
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

    let result = if interactive {
        terminal::run(
            &session,
            project_root,
            color,
            terminal::Notifications(messages),
            &capabilities,
        )
        .map(|()| false)
    } else {
        read_stream(&session, keep_going)
    };
    session.shutdown();
    #[cfg(unix)]
    sig_guard.close();
    let _ = reader_handle.join();
    result
}

fn read_stream(session: &StreamSession, keep_going: bool) -> io::Result<bool> {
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
                    if !submit_stream_line(session, phrase.trim(), None)? {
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
            Err(err) => return Err(err),
        }

        let trimmed = raw_line.trim();
        if pending_buf.is_empty() {
            if trimmed.is_empty() {
                continue;
            }
            if matches!(trimmed, ":quit" | ":q") {
                break;
            }
        }
        let continuing = !pending_buf.is_empty();
        if !trimmed.is_empty() {
            pending_buf.push_str(&raw_line);
            if matches!(
                validator::validate_phrase(&pending_buf),
                ValidationResult::Incomplete
            ) || (continuing && raw_line.starts_with([' ', '\t']))
            {
                continue;
            }
        }
        let phrase = mem::take(&mut pending_buf);
        if !submit_stream_line(session, phrase.trim(), None)? {
            had_error = true;
            if !keep_going {
                break;
            }
        }
    }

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
fn install_sigint_forwarder(
    writer: Arc<Mutex<ClientConn>>,
    interrupt: Arc<AtomicBool>,
) -> io::Result<SigintGuard> {
    let mut signals = Signals::new([SIGINT])?;
    let handle = signals.handle();
    let thread = thread::Builder::new()
        .name("flick-repl-connect-sigint".to_owned())
        .spawn(move || {
            for _ in signals.forever() {
                interrupt.store(true, Ordering::Release);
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

fn submit_stream_line(
    session: &StreamSession,
    line: &str,
    tty: Option<(&TerminalEditor, &DispatchState)>,
) -> io::Result<bool> {
    let (method, mut params, broadcasts_output) = match route_connect_line(line, true) {
        ConnectCommandRoute::LocalError(msg) => {
            let _out_guard = session.output_lock.lock();
            let mut stderr = io::stderr();
            writeln!(stderr, "{msg}")?;
            stderr.flush()?;
            return Ok(false);
        }
        ConnectCommandRoute::Rpc {
            method,
            params,
            broadcasts_output,
        } => (method, params, broadcasts_output),
    };

    if method == "eval"
        && let Some(timeout) = tty.and_then(|(_, state)| state.settings.timeout)
    {
        params["timeoutMs"] = json!(timeout.as_millis());
    }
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
    if let Some((editor, _)) = tty
        && !line.trim_start().starts_with(':')
        && let Some(span) = result["diagnostics"].as_array().and_then(|diags| {
            diags
                .iter()
                .find_map(|diag| terminal::error_range(line, diag))
        })
    {
        editor.note_error(line, span, &mut stderr)?;
    }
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

impl StreamSession {
    fn update_module(&self, params: &Value) {
        if let Some(module) = params.get("activeModule")
            && let Ok(mut current) = self.module.lock()
        {
            *current = module.as_str().map(str::to_owned);
        }
    }

    fn notify(&self, method: &str, params: &Value, editing: Option<&mpsc::Sender<String>>) {
        let (stderr, message) = match method {
            "output" => {
                let Some(text) = params["text"].as_str().filter(|s| !s.is_empty()) else {
                    return;
                };
                let suffix = if params["truncated"] == true {
                    "\n[output truncated]\n"
                } else {
                    ""
                };
                (false, format!("{text}{suffix}"))
            }
            "result" => {
                let Some(text) = params["display"].as_str().filter(|s| !s.is_empty()) else {
                    return;
                };
                let prefix = if editing.is_some() { "" } else { "=> " };
                (false, format!("{prefix}{text}\n"))
            }
            "diagnostics" => {
                let Some(diags) = params["diagnostics"].as_array() else {
                    return;
                };
                let mut lines = diags
                    .iter()
                    .map(format_diagnostic_line)
                    .collect::<Vec<_>>()
                    .join("\n");
                lines.push('\n');
                (true, lines)
            }
            "state" => {
                self.update_module(params);
                let Ok(mut backend) = self.backend.lock() else {
                    return;
                };
                if let Some(b) = params["backend"].as_str() {
                    b.clone_into(&mut backend);
                }
                let status = params["status"].as_str().unwrap_or("unknown");
                if status != "busy" {
                    self.epoch.fetch_add(1, Ordering::Release);
                }
                if editing.is_some()
                    && matches!(status, "busy" | "idle")
                    && params["interrupted"] != true
                {
                    return;
                }
                (
                    true,
                    format!("{}\n", format_state_line(&backend, status, params)),
                )
            }
            _ => return,
        };
        if let Some(sender) = editing {
            let _ = sender.send(message);
        } else {
            let _guard = self.output_lock.lock();
            if stderr {
                let mut out = io::stderr();
                let _ = out.write_all(message.as_bytes()).and_then(|()| out.flush());
            } else {
                let mut out = io::stdout();
                let _ = out.write_all(message.as_bytes()).and_then(|()| out.flush());
            }
        }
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
