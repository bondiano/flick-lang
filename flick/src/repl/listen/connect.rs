//! Client transport, auto-start, and one-shot commands for `flick repl --connect [TARGET]`
//! attaching to a running `flick repl --listen` server (`#1023`, `#1024`).

mod requests;

use std::io::{self, BufRead, BufReader, ErrorKind, Read, Seek, SeekFrom, Write};
use std::net::{Shutdown, TcpStream};
#[cfg(unix)]
use std::os::unix::fs::OpenOptionsExt as _;
#[cfg(unix)]
use std::os::unix::net::UnixStream;
#[cfg(unix)]
use std::os::unix::process::CommandExt as _;
use std::path::{Path, PathBuf};
use std::process::{self, Child, Command, ExitStatus, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};
use std::{env, fs, thread};

use serde_json::{Value, json};

use super::connect_oneshot;
use super::connect_stream::run_interactive_stream;
use super::{ListenTarget, default_discovery_path, default_socket_path};
use crate::args::DiagnosticsFormat;
use crate::lsp::protocol;
use crate::repl::InterruptHandle;
use crate::repl::engine::ReplEngine;

static NEXT_REQ_ID: AtomicU64 = AtomicU64::new(1);
static AUTO_START_LOG_SEQ: AtomicU64 = AtomicU64::new(1);
const AUTO_START_TIMEOUT: Duration = Duration::from_secs(60);
const AUTO_START_EXITED_GRACE: Duration = Duration::from_secs(2);
const AUTO_START_POLL: Duration = Duration::from_millis(25);

pub(super) fn next_request_id() -> u64 {
    NEXT_REQ_ID.fetch_add(1, Ordering::Relaxed)
}

/// Operation requested on a `--connect` invocation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConnectAction {
    /// Interactive / streaming REPL terminal receiving broadcast notifications and stdin input.
    Interactive,
    /// Evaluate one or more literal phrases in sequence.
    Eval(Vec<String>),
    Inspect {
        kind: &'static str,
        target: String,
    },
    Complete(String),
    TestAffected,
    /// Extract the top-level phrase covering 1-based `line` in `file` and evaluate it with origin span.
    EvalPhraseAt {
        file: PathBuf,
        line: usize,
    },
    /// Evaluate all top-level declarations and bare expressions of `file` via `evalBuffer`.
    EvalFile(PathBuf),
    /// Send a non-blocking `interrupt` RPC.
    Interrupt,
    /// Send a `restart` RPC.
    Restart,
    /// Query server status via `describe`.
    Status,
}

/// Configuration for [`run_connect`].
#[derive(Debug, Clone)]
#[expect(clippy::struct_excessive_bools, reason = "independent CLI switches")]
pub struct ConnectOptions {
    pub action: ConnectAction,
    pub color: bool,
    pub json: bool,
    pub diagnostics: DiagnosticsFormat,
    pub timeout: Option<Duration>,
    pub auto_start: bool,
    pub keep_going: bool,
    pub target_backend: Option<String>,
    pub explicit_project: Option<PathBuf>,
}

pub(super) enum ClientConn {
    #[cfg(unix)]
    Unix(UnixStream),
    Tcp(TcpStream),
}

impl Read for ClientConn {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        match self {
            #[cfg(unix)]
            Self::Unix(s) => s.read(buf),
            Self::Tcp(s) => s.read(buf),
        }
    }
}

impl Write for ClientConn {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        match self {
            #[cfg(unix)]
            Self::Unix(s) => s.write(buf),
            Self::Tcp(s) => s.write(buf),
        }
    }
    fn flush(&mut self) -> io::Result<()> {
        match self {
            #[cfg(unix)]
            Self::Unix(s) => s.flush(),
            Self::Tcp(s) => s.flush(),
        }
    }
}

impl ClientConn {
    fn try_clone(&self) -> io::Result<Self> {
        match self {
            #[cfg(unix)]
            Self::Unix(s) => s.try_clone().map(Self::Unix),
            Self::Tcp(s) => s.try_clone().map(Self::Tcp),
        }
    }

    pub(super) fn shutdown_both(&self) {
        match self {
            #[cfg(unix)]
            Self::Unix(s) => {
                let _ = s.shutdown(Shutdown::Both);
            }
            Self::Tcp(s) => {
                let _ = s.shutdown(Shutdown::Both);
            }
        }
    }
}

/// Run a non-interactive query in the current process with the same response
/// schema and exit codes as a remote one-shot action.
pub(crate) fn run_local(
    engine: &mut impl ReplEngine,
    options: &ConnectOptions,
    interrupt: &InterruptHandle,
) -> io::Result<u8> {
    connect_oneshot::run_local(engine, options, interrupt)
}

/// Connects to an active `--listen` server (optionally starting one when `options.auto_start`
/// is set) and runs the requested [`ConnectAction`]. Returns the CLI exit code.
pub fn run_connect(
    target: &ListenTarget,
    project_root: &Path,
    options: &ConnectOptions,
) -> io::Result<u8> {
    let (mut writer, token) =
        open_or_start_connection(target, project_root, options).map_err(|e| {
            if is_retryable_connect_error(&e) {
                io::Error::new(ErrorKind::NotConnected, e)
            } else {
                e
            }
        })?;
    let mut reader = BufReader::new(writer.try_clone()?);

    if let Some(tok) = token {
        let resp = send_request_sync(&mut writer, &mut reader, "auth", &json!({ "token": tok }))?;
        if resp.get("error").is_some() {
            return Err(io::Error::new(
                ErrorKind::PermissionDenied,
                "server rejected REPL bearer token",
            ));
        }
    }

    if options.action == ConnectAction::Interactive {
        return run_interactive_stream(
            writer,
            reader,
            options.keep_going,
            project_root,
            options.color,
        )
        .map(u8::from);
    }
    requests::execute(&mut writer, &mut reader, options)
}

struct StartedServer {
    child: Child,
    stderr_reader: fs::File,
    stderr_path: PathBuf,
}

impl StartedServer {
    fn read_stderr(&mut self) -> String {
        let _ = self.stderr_reader.seek(SeekFrom::Start(0));
        let mut buf = String::new();
        let _ = self.stderr_reader.read_to_string(&mut buf);
        buf.trim().to_owned()
    }
}

impl Drop for StartedServer {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.stderr_path);
    }
}

fn create_auto_start_stderr_file() -> io::Result<(fs::File, fs::File, PathBuf)> {
    let dir = env::temp_dir();
    let pid = process::id();
    for _ in 0..64 {
        let seq = AUTO_START_LOG_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = dir.join(format!("flick-repl-autostart-{pid}-{seq}.log"));
        let mut opts = fs::OpenOptions::new();
        opts.create_new(true).read(true).write(true);
        #[cfg(unix)]
        opts.mode(0o600);
        match opts.open(&path) {
            Ok(writer) => {
                let reader = writer.try_clone()?;
                return Ok((writer, reader, path));
            }
            Err(err) if err.kind() == ErrorKind::AlreadyExists => {}
            Err(err) => return Err(err),
        }
    }
    Err(io::Error::new(
        ErrorKind::AlreadyExists,
        "failed to allocate temporary stderr log for auto-started REPL server",
    ))
}

fn format_auto_start_exit_error(status: ExitStatus, stderr: &str) -> io::Error {
    if stderr.is_empty() {
        io::Error::other(format!(
            "auto-started `flick repl --listen` exited with {status}"
        ))
    } else {
        io::Error::other(format!(
            "auto-started `flick repl --listen` exited with {status}:\n{stderr}"
        ))
    }
}

fn open_or_start_connection(
    target: &ListenTarget,
    project_root: &Path,
    options: &ConnectOptions,
) -> io::Result<(ClientConn, Option<String>)> {
    match open_connection(target, project_root) {
        Ok(conn) => Ok(conn),
        Err(err) if options.auto_start && is_retryable_connect_error(&err) => {
            let mut started = spawn_background_server(target, project_root, options)?;
            let timeout = if started.is_some() {
                AUTO_START_TIMEOUT
            } else {
                AUTO_START_EXITED_GRACE
            };
            let deadline = Instant::now() + timeout;
            loop {
                match open_connection(target, project_root) {
                    Ok(conn) => return Ok(conn),
                    Err(retry_err) => {
                        if let Some(child_proc) = started.as_mut()
                            && let Some(status) = child_proc.child.try_wait()?
                        {
                            if !status.success() {
                                let stderr = child_proc.read_stderr();
                                return Err(format_auto_start_exit_error(status, &stderr));
                            }
                            return open_connection(target, project_root);
                        }
                        if Instant::now() < deadline {
                            let _ = retry_err;
                            thread::sleep(AUTO_START_POLL);
                        } else {
                            return Err(retry_err);
                        }
                    }
                }
            }
        }
        Err(err) => Err(err),
    }
}

fn is_retryable_connect_error(err: &io::Error) -> bool {
    matches!(
        err.kind(),
        ErrorKind::NotFound | ErrorKind::ConnectionRefused | ErrorKind::ConnectionReset
    )
}

fn spawn_background_server(
    target: &ListenTarget,
    project_root: &Path,
    options: &ConnectOptions,
) -> io::Result<Option<StartedServer>> {
    let exe = env::current_exe()?;
    let mut cmd = Command::new(exe);
    cmd.current_dir(project_root);
    if let Some(proj) = options.explicit_project.as_deref() {
        cmd.arg("--project").arg(proj);
    } else if project_root.join("flick.toml").is_file() {
        cmd.arg("--project").arg(project_root);
    }
    cmd.arg("repl");
    if let Some(backend) = options.target_backend.as_deref() {
        cmd.arg("--target").arg(backend);
    }
    cmd.arg("--listen").arg(listen_target_arg(target));
    let (stderr_writer, stderr_reader, stderr_path) = create_auto_start_stderr_file()?;
    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::from(stderr_writer));
    #[cfg(unix)]
    cmd.process_group(0);

    let child = match cmd.spawn() {
        Ok(child) => child,
        Err(err) => {
            let _ = fs::remove_file(&stderr_path);
            return Err(io::Error::new(
                err.kind(),
                format!("failed to auto-start `flick repl --listen`: {err}"),
            ));
        }
    };
    let mut started = StartedServer {
        child,
        stderr_reader,
        stderr_path,
    };

    let mut ready_line = String::new();
    if let Some(stdout) = started.child.stdout.take() {
        let mut ready_reader = BufReader::new(stdout);
        let _ = ready_reader.read_line(&mut ready_line);
    }

    if ready_line.trim().is_empty() {
        let status = started.child.wait()?;
        if !status.success() {
            let stderr = started.read_stderr();
            return Err(format_auto_start_exit_error(status, &stderr));
        }
        return Ok(None);
    }

    if let Some(status) = started.child.try_wait()? {
        if !status.success() {
            let stderr = started.read_stderr();
            return Err(format_auto_start_exit_error(status, &stderr));
        }
        return Ok(None);
    }

    Ok(Some(started))
}

fn listen_target_arg(target: &ListenTarget) -> String {
    match target {
        ListenTarget::Auto => "auto".to_owned(),
        ListenTarget::Stdio => "stdio".to_owned(),
        ListenTarget::Unix(path) => path.display().to_string(),
        ListenTarget::Tcp(addr) => {
            if addr.is_empty() || addr == "127.0.0.1:0" {
                "tcp".to_owned()
            } else {
                format!("tcp:{addr}")
            }
        }
    }
}

fn open_connection(
    target: &ListenTarget,
    project_root: &Path,
) -> io::Result<(ClientConn, Option<String>)> {
    match target {
        ListenTarget::Auto => {
            #[cfg(unix)]
            {
                let sock = default_socket_path(project_root);
                UnixStream::connect(&sock)
                    .map(|s| (ClientConn::Unix(s), None))
                    .map_err(|err| {
                        io::Error::new(
                            err.kind(),
                            format!(
                                "could not connect to project REPL server at `{}`: {err}",
                                sock.display()
                            ),
                        )
                    })
            }
            #[cfg(not(unix))]
            {
                open_tcp_from_discovery(&default_discovery_path(project_root))
            }
        }
        ListenTarget::Unix(path) => {
            #[cfg(unix)]
            {
                UnixStream::connect(path)
                    .map(|s| (ClientConn::Unix(s), None))
                    .map_err(|err| {
                        io::Error::new(
                            err.kind(),
                            format!(
                                "could not connect to REPL socket `{}`: {err}",
                                path.display()
                            ),
                        )
                    })
            }
            #[cfg(not(unix))]
            {
                let _ = path;
                Err(io::Error::new(
                    ErrorKind::Unsupported,
                    "Unix domain sockets are not supported on this platform",
                ))
            }
        }
        ListenTarget::Tcp(addr) => {
            if addr == "127.0.0.1:0" || addr.is_empty() {
                open_tcp_from_discovery(&default_discovery_path(project_root))
            } else {
                let disc_tok = read_discovery_token(&default_discovery_path(project_root));
                TcpStream::connect(addr).map(|s| (ClientConn::Tcp(s), disc_tok))
            }
        }
        ListenTarget::Stdio => Err(io::Error::new(
            ErrorKind::InvalidInput,
            "`--connect stdio` is invalid; pass a socket path, `tcp`, or omit the argument",
        )),
    }
}

fn open_tcp_from_discovery(path: &Path) -> io::Result<(ClientConn, Option<String>)> {
    let raw = fs::read_to_string(path).map_err(|err| {
        io::Error::new(
            err.kind(),
            format!(
                "could not read REPL discovery file `{}`: {err}",
                path.display()
            ),
        )
    })?;
    let val: Value = serde_json::from_str(&raw).map_err(io::Error::other)?;
    let addr = val
        .get("addr")
        .and_then(Value::as_str)
        .ok_or_else(|| io::Error::new(ErrorKind::InvalidData, "discovery file missing `addr`"))?;
    let token = val
        .get("token")
        .and_then(Value::as_str)
        .map(ToOwned::to_owned);
    let stream = TcpStream::connect(addr)?;
    Ok((ClientConn::Tcp(stream), token))
}

fn read_discovery_token(path: &Path) -> Option<String> {
    let raw = fs::read_to_string(path).ok()?;
    let val: Value = serde_json::from_str(&raw).ok()?;
    val.get("token")
        .and_then(Value::as_str)
        .map(ToOwned::to_owned)
}

pub(super) enum ConnectCommandRoute {
    LocalError(String),
    Rpc {
        method: &'static str,
        params: Value,
        broadcasts_output: bool,
    },
}

pub(super) fn local_only_command_error(cmd: &str) -> Option<String> {
    match cmd {
        ":tui" | ":debug" => Some(format!("`{cmd}` requires a local interactive terminal")),
        ":paste" | ":edit" | ":stash" | ":save" | ":output" | ":set" | ":fix" | ":fix!"
        | ":image" => Some(format!(
            "`{cmd}` is only available in a local interactive REPL session"
        )),
        _ => None,
    }
}

pub(super) fn route_connect_line(line: &str, allow_stream_meta: bool) -> ConnectCommandRoute {
    let trimmed = line.trim();
    let (cmd, rest) = match trimmed.find(char::is_whitespace) {
        Some(idx) => (&trimmed[..idx], trimmed[idx..].trim()),
        None => (trimmed, ""),
    };

    if let Some(err) = local_only_command_error(cmd) {
        return ConnectCommandRoute::LocalError(err);
    }

    if cmd == ":restart" && rest.is_empty() {
        return ConnectCommandRoute::Rpc {
            method: "restart",
            params: json!({}),
            broadcasts_output: true,
        };
    }
    if allow_stream_meta && cmd == ":interrupt" && rest.is_empty() {
        return ConnectCommandRoute::Rpc {
            method: "interrupt",
            params: json!({}),
            broadcasts_output: true,
        };
    }
    if allow_stream_meta && cmd == ":status" && rest.is_empty() {
        return ConnectCommandRoute::Rpc {
            method: "describe",
            params: json!({}),
            broadcasts_output: false,
        };
    }
    if cmd == ":backend" {
        if rest.is_empty() {
            return ConnectCommandRoute::Rpc {
                method: "inspect",
                params: json!({ "kind": ":backend", "target": "" }),
                broadcasts_output: false,
            };
        }
        return ConnectCommandRoute::Rpc {
            method: "setBackend",
            params: json!({ "backend": rest }),
            broadcasts_output: true,
        };
    }
    if let Some((kind, arg)) = parse_inspect_shortcut(trimmed) {
        return ConnectCommandRoute::Rpc {
            method: "inspect",
            params: json!({ "kind": kind, "target": arg }),
            broadcasts_output: false,
        };
    }

    ConnectCommandRoute::Rpc {
        method: "eval",
        params: json!({ "text": trimmed }),
        broadcasts_output: true,
    }
}

pub(super) fn parse_inspect_shortcut(line: &str) -> Option<(&str, &str)> {
    let trimmed = line.trim();
    let (cmd, rest) = match trimmed.find(char::is_whitespace) {
        Some(idx) => (&trimmed[..idx], trimmed[idx..].trim()),
        None => (trimmed, ""),
    };
    match cmd {
        ":t" | ":type" | ":k" | ":kind" | ":i" | ":info" | ":browse" | ":b" | ":ls" | ":doc"
        | ":search" | ":deps" | ":dependents" | ":impact" | ":js" | ":go" | ":ir" | ":bc"
        | ":bytecode" => Some((cmd, rest)),
        ":env" => Some((":ls", rest)),
        ":help" | ":h" | ":?" => Some((":help", "")),
        ":backend" if rest.is_empty() => Some((":backend", "")),
        _ => None,
    }
}

pub(super) fn send_request_sync(
    writer: &mut ClientConn,
    reader: &mut BufReader<ClientConn>,
    method: &str,
    params: &Value,
) -> io::Result<Value> {
    let id = next_request_id();
    let req = json!({
        "jsonrpc": "2.0",
        "id": id,
        "method": method,
        "params": params,
    });
    protocol::write(writer, &req)?;
    loop {
        let Some(msg) = protocol::read(reader)? else {
            return Err(io::Error::new(
                ErrorKind::UnexpectedEof,
                "REPL server closed connection",
            ));
        };
        if msg.get("id").and_then(Value::as_u64) == Some(id) {
            return Ok(msg);
        }
    }
}
