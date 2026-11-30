//! Subprocess lifecycle, framed CBOR stdio transport, Ctrl-C interrupt relay
//! with grace-period termination, and wire-value conversion for backend REPL sessions.
#![cfg_attr(not(feature = "wasm-backends"), allow(dead_code))]

use std::env;
use std::io::{Read, Write};
use std::path::Path;
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, PoisonError, mpsc};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use flick_backend::session::SessionPlan;
use flick_backend::session::protocol::{
    EvalResult, HostMessage, ProtocolError, RunnerMessage, check_protocol_version, read_frame,
    write_frame,
};

pub use super::backend_types::TempSessionDir;
pub use super::recovery::wire_value_to_printable;

/// Default grace period to wait for a runner to acknowledge `interrupt` before killing it.
pub const DEFAULT_INTERRUPT_GRACE: Duration = Duration::from_millis(1500);

/// Default timeout for startup handshake (`hello` -> `ready`).
const HANDSHAKE_TIMEOUT: Duration = Duration::from_secs(30);

/// Default timeout for `load` and `ping` acknowledgements.
const CONTROL_TIMEOUT: Duration = Duration::from_secs(10);

/// Heartbeat liveness probe timeout (`ping` -> `pong`).
const HEARTBEAT_TIMEOUT: Duration = Duration::from_secs(2);

/// Brief wait to reap a dying child's exit status after observing pipe EOF.
const EXIT_REAP_WAIT: Duration = Duration::from_millis(100);

/// Default grace period for graceful `shutdown` before terminating the child.
const SHUTDOWN_GRACE: Duration = Duration::from_millis(500);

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
    last_death_cause: Option<String>,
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
            last_death_cause: None,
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

    pub fn death_cause(&self) -> Option<&str> {
        self.last_death_cause.as_deref()
    }

    #[cfg(test)]
    pub fn child_pid(&self) -> Option<u32> {
        self.child.as_ref().map(Child::id)
    }

    /// Checks whether the child process has exited, its pipe has closed, or it
    /// fails to reply to a heartbeat `ping` frame.
    pub fn check_health(&mut self, ping_seq: u64) -> Result<(), String> {
        if !self.alive {
            return Err(self
                .last_death_cause
                .clone()
                .unwrap_or_else(|| "session runner process is no longer running".to_owned()));
        }
        if let Some(cause) = self.poll_child_exit() {
            return Err(cause);
        }
        match self.rx.try_recv() {
            Err(mpsc::TryRecvError::Empty) | Ok(Ok(_)) => {}
            Err(mpsc::TryRecvError::Disconnected) => {
                return Err(self.record_death("session runner pipe closed unexpectedly"));
            }
            Ok(Err(err)) => {
                return Err(self.record_death(&err.to_string()));
            }
        }
        if let Err(err) = self.send(&HostMessage::Ping { seq: ping_seq }) {
            return Err(self.record_death(&format!("heartbeat failed: {err}")));
        }
        match self.rx.recv_timeout(HEARTBEAT_TIMEOUT) {
            Ok(Ok(RunnerMessage::Pong { seq: got })) if got == ping_seq => Ok(()),
            Ok(Ok(other)) => Err(self.record_death(&format!(
                "unexpected response to heartbeat `ping`: {other:?}"
            ))),
            Ok(Err(err)) => Err(self.record_death(&err.to_string())),
            Err(mpsc::RecvTimeoutError::Disconnected) => {
                Err(self.record_death("session runner disconnected during heartbeat"))
            }
            Err(mpsc::RecvTimeoutError::Timeout) => {
                self.force_kill();
                Err(self
                    .record_death("session runner missed heartbeat (timed out waiting for pong)"))
            }
        }
    }

    pub fn send(&mut self, msg: &HostMessage) -> Result<(), String> {
        let Some(stdin) = self.stdin.as_mut() else {
            self.alive = false;
            return Err(self
                .last_death_cause
                .clone()
                .unwrap_or_else(|| "session runner is not running".to_owned()));
        };
        if let Err(err) = write_frame(stdin, msg) {
            return Err(self.record_death(&err.to_string()));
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
            Ok(Err(err)) => Err(self.record_death(&err.to_string())),
            Err(mpsc::RecvTimeoutError::Disconnected) => {
                Err(self.record_death("session runner disconnected while loading phrase"))
            }
            Err(mpsc::RecvTimeoutError::Timeout) => Err(self.record_death(&format!(
                "timed out waiting for `loaded` confirmation for phrase {phrase_id}"
            ))),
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
                    return EvalWaitOutcome::ProtocolError(self.record_death(&err.to_string()));
                }
                Err(mpsc::RecvTimeoutError::Disconnected) => {
                    return EvalWaitOutcome::ProtocolError(
                        self.record_death("session runner disconnected during eval"),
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

    fn poll_child_exit(&mut self) -> Option<String> {
        let status = self
            .child
            .as_mut()
            .and_then(|c| c.try_wait().ok().flatten())?;
        self.alive = false;
        self.stdin.take();
        self.child.take();
        let cause = self.with_stderr(format_exit_status(status));
        self.last_death_cause = Some(cause.clone());
        Some(cause)
    }

    fn record_death(&mut self, fallback: &str) -> String {
        self.alive = false;
        self.stdin.take();
        let mut status_opt = None;
        if let Some(child) = self.child.as_mut() {
            let deadline = Instant::now() + EXIT_REAP_WAIT;
            loop {
                match child.try_wait() {
                    Ok(Some(status)) => {
                        status_opt = Some(status);
                        break;
                    }
                    Ok(None) if Instant::now() < deadline => {
                        thread::sleep(Duration::from_millis(10));
                    }
                    Ok(None) | Err(_) => break,
                }
            }
            if status_opt.is_some() {
                self.child.take();
            }
        }
        let base = status_opt.map_or_else(|| fallback.to_owned(), format_exit_status);
        let cause = self.with_stderr(base);
        self.last_death_cause = Some(cause.clone());
        cause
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

fn format_exit_status(status: ExitStatus) -> String {
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt as _;
        if let Some(sig) = status.signal() {
            return format!("session runner process terminated by signal {sig}");
        }
    }
    match status.code() {
        Some(code) => format!("session runner process exited unexpectedly with status {code}"),
        None => "session runner process terminated unexpectedly".to_owned(),
    }
}

impl Drop for SessionRunner {
    fn drop(&mut self) {
        self.shutdown();
    }
}
