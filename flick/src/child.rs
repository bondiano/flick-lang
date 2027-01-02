//! Child processes: applications and host tools. Their stdout passes
//! through; their stderr passes through in human mode and becomes events of
//! one kind in JSON mode. SIGINT and SIGTERM sent to `flick` reach the
//! child, and `flick` ends only after the child has, with its exit code.

use std::io::{BufRead, BufReader, Read, Write};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock, PoisonError};
use std::time::Duration;
use std::{io, mem, thread};

use serde::{Deserialize, Serialize};
use signal_hook::consts::{SIGINT, SIGTERM};
use signal_hook::flag;

use crate::args::{DiagnosticsFormat, GlobalArguments};
use crate::{report, timings};

static LAST: OnceLock<Arc<AtomicUsize>> = OnceLock::new();
static AWAITED: AtomicBool = AtomicBool::new(false);

/// The last signal `flick` received, `0` for none. From the first call on,
/// SIGINT and SIGTERM set it, and the caller decides how `flick` ends.
pub fn signals() -> Arc<AtomicUsize> {
    AWAITED.store(true, Ordering::Relaxed);
    received()
}

/// Whether a caller of [`signals`] decides how `flick` ends.
pub fn awaited() -> bool {
    AWAITED.load(Ordering::Relaxed)
}

/// [`signals`] for a caller that itself ends `flick` on a signal unless one
/// is [`awaited`].
pub fn received() -> Arc<AtomicUsize> {
    Arc::clone(LAST.get_or_init(|| {
        let last = Arc::new(AtomicUsize::new(0));
        for signal in [SIGINT, SIGTERM] {
            // registration fails only for forbidden signals, which these are not
            let value = usize::try_from(signal).expect("signal numbers are positive");
            let _ = flag::register_usize(signal, Arc::clone(&last), value);
        }
        last
    }))
}

/// Whether `flick` received SIGINT or SIGTERM since [`signals`] made it wait.
pub fn interrupted() -> bool {
    LAST.get()
        .is_some_and(|last| last.load(Ordering::Relaxed) != 0)
}

/// Sends `signal` to the process `pid`.
pub fn send(pid: u32, signal: usize) {
    let name = if signal == SIGINT as usize {
        "INT"
    } else {
        "TERM"
    };
    let _ = Command::new("kill")
        .args(["-s", name, &pid.to_string()])
        .stderr(Stdio::null())
        .status();
}

/// Starts `command` with its stderr reported as `kind` events in JSON mode.
pub fn spawn(
    command: &mut Command,
    global: &GlobalArguments,
    kind: &'static str,
) -> io::Result<Running> {
    start(command, global, kind, false)
}

/// Starts a tool whose stdout is service output too: both its streams go
/// to stderr, as `kind` events in JSON mode.
#[cfg(feature = "wasm-backends")]
pub fn spawn_tool(
    command: &mut Command,
    global: &GlobalArguments,
    kind: &'static str,
) -> io::Result<Running> {
    start(command, global, kind, true)
}

fn start(
    command: &mut Command,
    global: &GlobalArguments,
    kind: &'static str,
    stdout_too: bool,
) -> io::Result<Running> {
    // what the process takes is its own phase, not the end of the build's
    timings::stage("Running a child process");
    let json = matches!(global.diagnostics, DiagnosticsFormat::Json);
    if json {
        command.stderr(Stdio::piped());
    }
    if stdout_too {
        command.stdout(Stdio::piped());
    }
    let mut child = command.spawn()?;
    let mut relays = Vec::new();
    if let Some(stderr) = child.stderr.take() {
        let global = global.clone();
        relays.push(thread::spawn(move || {
            relay(stderr, &global, kind, "stderr");
        }));
    }
    if let Some(stdout) = child.stdout.take() {
        let global = global.clone();
        relays.push(thread::spawn(move || {
            relay(stdout, &global, kind, "stdout");
        }));
    }
    Ok(Running { child, relays })
}

/// A piece of what a child wrote.
#[derive(Serialize, Deserialize)]
pub struct Piece {
    pub stderr: bool,
    #[serde(with = "serde_bytes")]
    pub bytes: Vec<u8>,
}

/// What a child wrote, in the order it was read.
pub type Written = Vec<Piece>;

/// Runs `command` as [`spawn`] does, and keeps what it writes.
pub fn record(
    command: &mut Command,
    global: &GlobalArguments,
    kind: &'static str,
    signals: &AtomicUsize,
) -> io::Result<(ExitStatus, Written)> {
    timings::stage("Running a child process");
    let mut child = command
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let written = Arc::new(Mutex::new(Written::new()));
    let relays = [
        child
            .stdout
            .take()
            .map(|out| tee(out, false, global, kind, &written)),
        child
            .stderr
            .take()
            .map(|err| tee(err, true, global, kind, &written)),
    ];
    let relays = relays.into_iter().flatten().collect();
    let status = Running { child, relays }.wait(signals)?;
    let mut written = written.lock().unwrap_or_else(PoisonError::into_inner);
    Ok((status, mem::take(&mut *written)))
}

/// Shows each piece of `stream` as it comes and keeps it in `written`.
fn tee(
    stream: impl Read + Send + 'static,
    stderr: bool,
    global: &GlobalArguments,
    kind: &'static str,
    written: &Arc<Mutex<Written>>,
) -> thread::JoinHandle<()> {
    let global = global.clone();
    let written = Arc::clone(written);
    // an event holds whole lines
    let lines = stderr && matches!(global.diagnostics, DiagnosticsFormat::Json);
    thread::spawn(move || {
        let mut stream = BufReader::new(stream);
        loop {
            let mut bytes = Vec::new();
            let read = if lines {
                stream.read_until(b'\n', &mut bytes).map(|_| ())
            } else {
                stream
                    .fill_buf()
                    .map(|ready| bytes.extend_from_slice(ready))
            };
            if read.is_err() || bytes.is_empty() {
                break;
            }
            if !lines {
                stream.consume(bytes.len());
            }
            let piece = Piece { stderr, bytes };
            let mut written = written.lock().unwrap_or_else(PoisonError::into_inner);
            show_piece(&piece, &global, kind);
            written.push(piece);
        }
    })
}

/// Writes what [`record`] kept, as the child's run showed it.
pub fn show(written: &Written, global: &GlobalArguments, kind: &str) {
    for piece in written {
        show_piece(piece, global, kind);
    }
}

fn show_piece(piece: &Piece, global: &GlobalArguments, kind: &str) {
    if !piece.stderr {
        let mut out = io::stdout().lock();
        let _ = out.write_all(&piece.bytes).and_then(|()| out.flush());
    } else if matches!(global.diagnostics, DiagnosticsFormat::Json) {
        let line = String::from_utf8_lossy(&piece.bytes);
        report::event(global, kind, "stderr", line.trim_end_matches(['\r', '\n']));
    } else {
        let _ = io::stderr().lock().write_all(&piece.bytes);
    }
}

pub struct Running {
    pub child: Child,
    relays: Vec<thread::JoinHandle<()>>,
}

impl Running {
    /// Waits until the relay has written all of the child's stderr.
    pub fn drain(&mut self) {
        for relay in self.relays.drain(..) {
            let _ = relay.join();
        }
    }

    /// Waits for the child, forwarding the signals `flick` receives.
    pub fn wait(mut self, last: &AtomicUsize) -> io::Result<ExitStatus> {
        let mut forwarded = 0;
        let status = loop {
            if let Some(status) = self.child.try_wait()? {
                break status;
            }
            let signal = last.load(Ordering::Relaxed);
            if signal != 0 && signal != forwarded {
                send(self.child.id(), signal);
                forwarded = signal;
            }
            thread::sleep(Duration::from_millis(20));
        };
        self.drain();
        Ok(status)
    }
}

fn relay(stream: impl Read, global: &GlobalArguments, kind: &str, channel: &str) {
    for line in BufReader::new(stream).lines() {
        let Ok(line) = line else { break };
        report::event(global, kind, channel, &line);
    }
}

/// The exit code of a child: its own, or `128 + n` when signal `n` ended it.
pub fn code(status: ExitStatus) -> u8 {
    if let Some(code) = status.code() {
        return u8::try_from(code).unwrap_or(1);
    }
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        if let Some(signal) = status.signal() {
            return u8::try_from(128 + signal).unwrap_or(1);
        }
    }
    1
}
