//! Client transport, auto-start, and one-shot commands for `flick repl --connect [TARGET]`
//! attaching to a running `flick repl --listen` server (`#1023`, `#1024`).

use std::io::{self, BufRead, BufReader, ErrorKind, Read, Write};
use std::net::{Shutdown, TcpStream};
#[cfg(unix)]
use std::os::unix::net::UnixStream;
#[cfg(unix)]
use std::os::unix::process::CommandExt as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};
use std::{env, fs, thread};

use serde_json::{Value, json};

use super::connect_oneshot::{
    run_eval_file, run_eval_list, run_eval_phrase_at, run_interrupt, run_restart, run_status,
};
use super::connect_stream::run_interactive_stream;
use super::{ListenTarget, default_discovery_path, default_socket_path};
use crate::lsp::protocol;

static NEXT_REQ_ID: AtomicU64 = AtomicU64::new(1);
const AUTO_START_TIMEOUT: Duration = Duration::from_secs(60);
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
    /// Extract the top-level phrase covering 1-based `line` in `file` and evaluate it with origin span.
    EvalPhraseAt { file: PathBuf, line: usize },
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
pub struct ConnectOptions {
    pub action: ConnectAction,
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

/// Connects to an active `--listen` server (optionally starting one when `options.auto_start`
/// is set) and runs the requested [`ConnectAction`]. Returns `Ok(true)` when evaluation failed.
pub fn run_connect(
    target: &ListenTarget,
    project_root: &Path,
    options: &ConnectOptions,
) -> io::Result<bool> {
    let (mut writer, token) = open_or_start_connection(target, project_root, options)?;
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

    match &options.action {
        ConnectAction::Status => run_status(&mut writer, &mut reader),
        ConnectAction::Interrupt => run_interrupt(&mut writer, &mut reader),
        ConnectAction::Restart => run_restart(&mut writer, &mut reader),
        ConnectAction::EvalPhraseAt { file, line } => {
            run_eval_phrase_at(&mut writer, &mut reader, file, *line)
        }
        ConnectAction::EvalFile(file) => run_eval_file(&mut writer, &mut reader, file),
        ConnectAction::Eval(phrases) => {
            run_eval_list(&mut writer, &mut reader, phrases, options.keep_going)
        }
        ConnectAction::Interactive => run_interactive_stream(writer, reader, options.keep_going),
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
            spawn_background_server(target, project_root, options)?;
            let deadline = Instant::now() + AUTO_START_TIMEOUT;
            loop {
                match open_connection(target, project_root) {
                    Ok(conn) => return Ok(conn),
                    Err(retry_err) if Instant::now() < deadline => {
                        let _ = retry_err;
                        thread::sleep(AUTO_START_POLL);
                    }
                    Err(retry_err) => return Err(retry_err),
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
) -> io::Result<()> {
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
    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::null());
    #[cfg(unix)]
    cmd.process_group(0);

    let mut child = cmd.spawn().map_err(|err| {
        io::Error::new(
            err.kind(),
            format!("failed to auto-start `flick repl --listen`: {err}"),
        )
    })?;
    if let Some(stdout) = child.stdout.take() {
        let mut ready_reader = BufReader::new(stdout);
        let mut line = String::new();
        let _ = ready_reader.read_line(&mut line);
    }
    Ok(())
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

pub(super) fn parse_inspect_shortcut(line: &str) -> Option<(&str, &str)> {
    let (cmd, rest) = match line.find(char::is_whitespace) {
        Some(idx) => (&line[..idx], line[idx..].trim()),
        None => (line, ""),
    };
    match cmd {
        ":t" | ":type" | ":k" | ":kind" | ":i" | ":info" | ":browse" | ":b" | ":doc"
        | ":search" | ":deps" | ":dependents" | ":impact" => Some((cmd, rest)),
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
