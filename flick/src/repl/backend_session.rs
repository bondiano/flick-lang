//! Subprocess lifecycle, framed CBOR stdio transport, Ctrl-C interrupt relay
//! with grace-period termination, and wire-value conversion for backend REPL sessions.
#![cfg_attr(not(feature = "wasm-backends"), allow(dead_code))]

use std::env;
use std::fs;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{self, Child, Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, PoisonError, mpsc};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use flick_backend::Artifact;
use flick_backend::session::SessionPlan;
use flick_backend::session::protocol::{
    EvalResult, HostMessage, ProtocolError, RunnerMessage, WireValue, check_protocol_version,
    read_frame, write_frame,
};
use flick_core::repl::PrintableValue;

/// Default grace period to wait for a runner to acknowledge `interrupt` before killing it.
pub const DEFAULT_INTERRUPT_GRACE: Duration = Duration::from_millis(1500);

/// Default timeout for startup handshake (`hello` -> `ready`).
const HANDSHAKE_TIMEOUT: Duration = Duration::from_secs(30);

/// Default timeout for `load` and `ping` acknowledgements.
const CONTROL_TIMEOUT: Duration = Duration::from_secs(10);

/// Default grace period for graceful `shutdown` before terminating the child.
const SHUTDOWN_GRACE: Duration = Duration::from_millis(500);

/// Temporary working directory that owns materialized session chunks and bootstrap files.
pub struct TempSessionDir {
    path: PathBuf,
}

impl TempSessionDir {
    pub fn create(label: &str) -> Result<Self, String> {
        static NEXT_ID: AtomicU64 = AtomicU64::new(1);
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let safe_label: String = label
            .chars()
            .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
            .collect();
        let path = env::temp_dir().join(format!("flick-repl-{safe_label}-{}-{id}", process::id()));
        fs::create_dir_all(&path)
            .map_err(|e| format!("cannot create session directory `{}`: {e}", path.display()))?;
        Ok(Self { path })
    }

    pub fn path(&self) -> &Path {
        &self.path
    }

    /// Materializes `artifacts` under the session directory using relative paths.
    pub fn write_artifacts(&self, artifacts: &[Artifact]) -> Result<(), String> {
        for artifact in artifacts {
            let target = self.path.join(&artifact.path);
            if let Some(parent) = target.parent() {
                fs::create_dir_all(parent).map_err(|e| {
                    format!(
                        "cannot create directory `{}` for session artifact: {e}",
                        parent.display()
                    )
                })?;
            }
            if fs::read(&target).ok().as_deref() == Some(artifact.bytes.as_slice()) {
                continue;
            }
            fs::write(&target, &artifact.bytes).map_err(|e| {
                format!("cannot write session artifact `{}`: {e}", target.display())
            })?;
        }
        Ok(())
    }
}

impl Drop for TempSessionDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

/// Outcome of waiting on an in-flight `eval` frame with Ctrl-C relay.
#[derive(Debug)]
pub enum EvalWaitOutcome {
    Result {
        outcome: EvalResult,
        stdout: String,
        #[allow(dead_code)]
        stderr: String,
        elapsed_ms: u64,
        build_ms: Option<u64>,
        run_ms: Option<u64>,
    },
    Interrupted {
        finalized: bool,
        stdout: String,
        #[allow(dead_code)]
        stderr: String,
        killed_after_grace: bool,
    },
    ProtocolError(String),
}

/// Active connection to a session runner speaking the versioned framed CBOR stdio protocol.
pub struct SessionRunner {
    stdin: Option<Box<dyn Write + Send>>,
    rx: mpsc::Receiver<Result<RunnerMessage, ProtocolError>>,
    reader_thread: Option<JoinHandle<()>>,
    stderr_thread: Option<JoinHandle<()>>,
    stderr_tail: Arc<Mutex<String>>,
    child: Option<Child>,
    interrupt_grace: Duration,
    alive: bool,
    forced_kill: bool,
}

impl SessionRunner {
    /// Spawns the process described by `plan` in `session_dir` and completes the
    /// versioned `hello` / `ready` handshake.
    pub fn spawn(
        plan: &SessionPlan,
        mode: &str,
        session_dir: &Path,
        project_root: Option<&Path>,
        host_protocol_version: u32,
        interrupt_grace: Duration,
    ) -> Result<Self, String> {
        let mut cmd = Command::new(&plan.command);
        cmd.args(&plan.args)
            .current_dir(session_dir)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        if let Some(root) = project_root {
            cmd.env("FLICK_SESSION_PROJECT_ROOT", root);
        }
        if let Ok(cwd) = env::current_dir() {
            cmd.env("FLICK_SESSION_CWD", cwd);
        }
        if let Ok(exe) = env::current_exe()
            && let Some(parent) = exe.parent()
        {
            cmd.env("FLICK_SESSION_EXE_DIR", parent);
        }
        for var in &plan.env {
            cmd.env(&var.key, &var.value);
        }
        let mut child = cmd
            .spawn()
            .map_err(|e| format!("failed to spawn session runner `{}`: {e}", plan.command))?;
        let stdin = child
            .stdin
            .take()
            .ok_or_else(|| "session runner stdin pipe unavailable".to_owned())?;
        let stdout = child
            .stdout
            .take()
            .ok_or_else(|| "session runner stdout pipe unavailable".to_owned())?;
        let stderr = child.stderr.take();
        Self::start(
            Box::new(stdin),
            Box::new(stdout),
            stderr.map(|s| Box::new(s) as Box<dyn Read + Send>),
            Some(child),
            mode,
            host_protocol_version,
            interrupt_grace,
        )
    }

    /// Connects to an already-created framed CBOR `(writer, reader)` transport pair
    /// (used for deterministic in-process protocol/conformance tests).
    #[cfg(test)]
    pub fn from_io(
        writer: Box<dyn Write + Send>,
        reader: Box<dyn Read + Send>,
        mode: &str,
        host_protocol_version: u32,
        interrupt_grace: Duration,
    ) -> Result<Self, String> {
        Self::start(
            writer,
            reader,
            None,
            None,
            mode,
            host_protocol_version,
            interrupt_grace,
        )
    }

    fn start(
        writer: Box<dyn Write + Send>,
        mut reader: Box<dyn Read + Send>,
        stderr: Option<Box<dyn Read + Send>>,
        child: Option<Child>,
        mode: &str,
        host_protocol_version: u32,
        interrupt_grace: Duration,
    ) -> Result<Self, String> {
        let (tx, rx) = mpsc::channel();
        let reader_thread = thread::spawn(move || {
            loop {
                let frame = read_frame::<_, RunnerMessage>(&mut reader);
                let stop = matches!(frame, Err(ProtocolError::Eof | ProtocolError::Io(_)));
                if tx.send(frame).is_err() || stop {
                    break;
                }
            }
        });
        let stderr_tail = Arc::new(Mutex::new(String::new()));
        let stderr_thread = stderr.map(|mut err_reader| {
            let buf = Arc::clone(&stderr_tail);
            thread::spawn(move || {
                let mut text = String::new();
                let _ = err_reader.read_to_string(&mut text);
                if !text.is_empty() {
                    let mut guard = buf.lock().unwrap_or_else(PoisonError::into_inner);
                    guard.push_str(&text);
                }
            })
        });
        let mut runner = Self {
            stdin: Some(writer),
            rx,
            reader_thread: Some(reader_thread),
            stderr_thread,
            stderr_tail,
            child,
            interrupt_grace,
            alive: true,
            forced_kill: false,
        };
        if let Err(err) = runner.handshake(mode, host_protocol_version) {
            runner.force_kill();
            return Err(err);
        }
        Ok(runner)
    }

    fn handshake(&mut self, mode: &str, host_protocol_version: u32) -> Result<(), String> {
        self.send(&HostMessage::Hello {
            protocol_version: host_protocol_version,
            mode: mode.to_owned(),
        })?;
        match self.rx.recv_timeout(HANDSHAKE_TIMEOUT) {
            Ok(Ok(RunnerMessage::Ready { protocol_version })) => {
                check_protocol_version(host_protocol_version, protocol_version)
                    .map_err(|e| e.to_string())
            }
            Ok(Ok(RunnerMessage::Error { message })) => {
                Err(format!("session runner startup error: {message}"))
            }
            Ok(Ok(other)) => Err(format!(
                "expected `ready` during session startup handshake, got {other:?}"
            )),
            Ok(Err(err)) => Err(self.with_stderr(format!("session startup failed: {err}"))),
            Err(_) => Err(self
                .with_stderr("timed out waiting for session runner `ready` handshake".to_owned())),
        }
    }

    pub fn is_alive(&self) -> bool {
        self.alive
    }

    pub fn send(&mut self, msg: &HostMessage) -> Result<(), String> {
        let Some(stdin) = self.stdin.as_mut() else {
            self.alive = false;
            return Err("session runner is not running".to_owned());
        };
        if let Err(err) = write_frame(stdin, msg) {
            self.alive = false;
            return Err(self.with_stderr(err.to_string()));
        }
        Ok(())
    }

    pub fn load(&mut self, phrase_id: u32, module: &str, path: &str) -> Result<(), String> {
        self.send(&HostMessage::Load {
            phrase_id,
            module: module.to_owned(),
            path: path.to_owned(),
        })?;
        match self.rx.recv_timeout(CONTROL_TIMEOUT) {
            Ok(Ok(RunnerMessage::Loaded { phrase_id: got })) if got == phrase_id => Ok(()),
            Ok(Ok(RunnerMessage::Error { message })) => Err(format!(
                "session runner failed to load phrase {phrase_id}: {message}"
            )),
            Ok(Ok(other)) => Err(format!(
                "unexpected runner response to `load` phrase {phrase_id}: {other:?}"
            )),
            Ok(Err(err)) => {
                self.alive = false;
                Err(self.with_stderr(err.to_string()))
            }
            Err(_) => {
                self.alive = false;
                Err(self.with_stderr(format!(
                    "timed out waiting for `loaded` confirmation for phrase {phrase_id}"
                )))
            }
        }
    }

    #[cfg(test)]
    pub fn ping(&mut self, seq: u64) -> Result<(), String> {
        self.send(&HostMessage::Ping { seq })?;
        match self.rx.recv_timeout(CONTROL_TIMEOUT) {
            Ok(Ok(RunnerMessage::Pong { seq: got })) if got == seq => Ok(()),
            Ok(Ok(other)) => Err(format!("unexpected response to `ping`: {other:?}")),
            Ok(Err(err)) => {
                self.alive = false;
                Err(self.with_stderr(err.to_string()))
            }
            Err(_) => {
                self.alive = false;
                Err("timed out waiting for `pong` from session runner".to_owned())
            }
        }
    }

    /// Sends `eval` and waits for `result` or `interrupted`, relaying `interrupt`
    /// flags as a protocol `interrupt` frame and killing the runner if it ignores
    /// interruption beyond `self.interrupt_grace`.
    pub fn eval(
        &mut self,
        phrase_id: u32,
        msg: &HostMessage,
        interrupt: &AtomicBool,
    ) -> EvalWaitOutcome {
        if let Err(err) = self.send(msg) {
            return EvalWaitOutcome::ProtocolError(err);
        }
        let mut interrupt_sent_at: Option<Instant> = None;
        loop {
            match self.rx.recv_timeout(Duration::from_millis(15)) {
                Ok(Ok(RunnerMessage::Result {
                    outcome,
                    stdout,
                    stderr,
                    elapsed_ms,
                    build_ms,
                    run_ms,
                    ..
                })) => {
                    return EvalWaitOutcome::Result {
                        outcome,
                        stdout,
                        stderr,
                        elapsed_ms,
                        build_ms,
                        run_ms,
                    };
                }
                Ok(Ok(RunnerMessage::Interrupted {
                    finalized,
                    stdout,
                    stderr,
                    ..
                })) => {
                    return EvalWaitOutcome::Interrupted {
                        finalized,
                        stdout,
                        stderr,
                        killed_after_grace: false,
                    };
                }
                Ok(Ok(RunnerMessage::Error { message })) => {
                    return EvalWaitOutcome::ProtocolError(message);
                }
                Ok(Ok(other)) => {
                    return EvalWaitOutcome::ProtocolError(format!(
                        "unexpected runner message during eval: {other:?}"
                    ));
                }
                Ok(Err(err)) => {
                    self.alive = false;
                    return EvalWaitOutcome::ProtocolError(self.with_stderr(err.to_string()));
                }
                Err(mpsc::RecvTimeoutError::Disconnected) => {
                    self.alive = false;
                    return EvalWaitOutcome::ProtocolError(
                        self.with_stderr("session runner disconnected during eval".to_owned()),
                    );
                }
                Err(mpsc::RecvTimeoutError::Timeout) => {
                    if interrupt_sent_at.is_none() && interrupt.load(Ordering::Acquire) {
                        let _ = self.send(&HostMessage::Interrupt {
                            phrase_id: Some(phrase_id),
                        });
                        interrupt_sent_at = Some(Instant::now());
                    } else if let Some(sent_at) = interrupt_sent_at
                        && sent_at.elapsed() >= self.interrupt_grace
                    {
                        self.force_kill();
                        return EvalWaitOutcome::Interrupted {
                            finalized: false,
                            stdout: String::new(),
                            stderr: String::new(),
                            killed_after_grace: true,
                        };
                    }
                }
            }
        }
    }

    pub fn shutdown(&mut self) {
        if self.alive {
            let _ = self.send(&HostMessage::Shutdown);
        }
        self.stdin.take();
        self.alive = false;
        if let Some(mut child) = self.child.take() {
            let deadline = Instant::now() + SHUTDOWN_GRACE;
            loop {
                match child.try_wait() {
                    Ok(Some(_)) => break,
                    Ok(None) if Instant::now() < deadline => {
                        thread::sleep(Duration::from_millis(10));
                    }
                    Ok(None) | Err(_) => {
                        let _ = child.kill();
                        let _ = child.wait();
                        break;
                    }
                }
            }
        }
        if !self.forced_kill {
            if let Some(handle) = self.reader_thread.take() {
                let _ = handle.join();
            }
            if let Some(handle) = self.stderr_thread.take() {
                let _ = handle.join();
            }
        }
    }

    fn force_kill(&mut self) {
        self.stdin.take();
        self.alive = false;
        self.forced_kill = true;
        if let Some(mut child) = self.child.take() {
            let _ = child.kill();
            let _ = child.wait();
        }
    }

    fn with_stderr(&self, message: String) -> String {
        let stderr = self
            .stderr_tail
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .trim()
            .to_owned();
        if stderr.is_empty() {
            message
        } else {
            format!("{message}\nrunner stderr:\n{stderr}")
        }
    }
}

impl Drop for SessionRunner {
    fn drop(&mut self) {
        self.shutdown();
    }
}

/// Converts a protocol [`WireValue`] into `flick_core::repl::PrintableValue`
/// so all backends share identical REPL value formatting (`#1005`).
pub fn wire_value_to_printable(value: WireValue) -> PrintableValue {
    match value {
        WireValue::Unit => PrintableValue::Unit,
        WireValue::Bool { value } => PrintableValue::Bool(value),
        WireValue::Number { text } => PrintableValue::Number(text),
        WireValue::String { value } => PrintableValue::String(value),
        WireValue::List { items, truncated } => PrintableValue::List {
            items: items.into_iter().map(wire_value_to_printable).collect(),
            truncated,
        },
        WireValue::Tuple { items } => {
            PrintableValue::Tuple(items.into_iter().map(wire_value_to_printable).collect())
        }
        WireValue::Record { fields, truncated } => PrintableValue::Record {
            fields: fields
                .into_iter()
                .map(|(k, v)| (k, wire_value_to_printable(v)))
                .collect(),
            truncated,
        },
        WireValue::Constructor { name, fields } => PrintableValue::Constructor {
            name,
            fields: fields.into_iter().map(wire_value_to_printable).collect(),
        },
        WireValue::Function => PrintableValue::Function,
        WireValue::Task => PrintableValue::Task,
        WireValue::Ref { inner } => PrintableValue::Ref(Box::new(wire_value_to_printable(*inner))),
        WireValue::Opaque { type_name } => PrintableValue::Opaque(type_name),
        WireValue::Shown { text } => PrintableValue::Shown(text),
        WireValue::Cycle => PrintableValue::Cycle,
        WireValue::Ellipsis => PrintableValue::Ellipsis,
    }
}
