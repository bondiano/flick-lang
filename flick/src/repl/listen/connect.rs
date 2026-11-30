//! Client loop for `flick repl --connect [TARGET]` attaching to a running
//! `flick repl --listen` server over Unix domain socket or authenticated TCP (`#1023`).

use std::io::{self, BufRead, BufReader, Read, Write};
use std::net::TcpStream;
#[cfg(unix)]
use std::os::unix::net::UnixStream;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};
use std::{fs, io::ErrorKind};

use serde_json::{Value, json};

use super::{ListenTarget, default_discovery_path, default_socket_path};
use crate::lsp::protocol;

static NEXT_REQ_ID: AtomicU64 = AtomicU64::new(1);

enum ClientConn {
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
}

/// Connects to an active `--listen` server and evaluates `eval_phrases` (or
/// reads lines from `stdin`), printing values and diagnostics cleanly.
pub fn run_connect(
    target: &ListenTarget,
    project_root: &Path,
    eval_phrases: &[String],
    keep_going: bool,
) -> io::Result<bool> {
    let (mut writer, token) = open_connection(target, project_root)?;
    let mut reader = BufReader::new(writer.try_clone()?);

    if let Some(tok) = token {
        let resp = send_request(&mut writer, &mut reader, "auth", &json!({ "token": tok }))?;
        if resp.get("error").is_some() {
            return Err(io::Error::new(
                ErrorKind::PermissionDenied,
                "server rejected REPL bearer token",
            ));
        }
    }

    let mut had_error = false;
    let mut stdout = io::stdout();
    let mut stderr = io::stderr();

    if !eval_phrases.is_empty() {
        for phrase in eval_phrases {
            if !run_one_line(phrase, &mut writer, &mut reader, &mut stdout, &mut stderr)? {
                had_error = true;
                if !keep_going {
                    break;
                }
            }
        }
        return Ok(had_error);
    }

    let stdin = io::stdin();
    for line_res in stdin.lock().lines() {
        let line = line_res?;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if matches!(trimmed, ":quit" | ":q") {
            break;
        }
        if !run_one_line(trimmed, &mut writer, &mut reader, &mut stdout, &mut stderr)? {
            had_error = true;
            if !keep_going {
                break;
            }
        }
    }
    Ok(had_error)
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

fn run_one_line(
    line: &str,
    writer: &mut ClientConn,
    reader: &mut BufReader<ClientConn>,
    stdout: &mut impl Write,
    stderr: &mut impl Write,
) -> io::Result<bool> {
    let (method, params) = if line == ":restart" {
        ("restart", json!({}))
    } else if let Some(rest) = line.strip_prefix(":backend ") {
        ("setBackend", json!({ "backend": rest.trim() }))
    } else if let Some((cmd, arg)) = parse_inspect_shortcut(line) {
        ("inspect", json!({ "kind": cmd, "target": arg }))
    } else {
        ("eval", json!({ "text": line }))
    };

    let resp = send_request(writer, reader, method, &params)?;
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
    if let Some(out) = result.get("stdout").and_then(Value::as_str)
        && !out.is_empty()
    {
        write!(stdout, "{out}")?;
    }
    if result.get("ok").and_then(Value::as_bool) == Some(false) {
        let msg = result
            .get("error")
            .and_then(Value::as_str)
            .unwrap_or("evaluation failed");
        writeln!(stderr, "{msg}")?;
        stderr.flush()?;
        return Ok(false);
    }
    if let Some(display) = result
        .get("display")
        .or_else(|| result.get("output"))
        .or_else(|| result.get("summary"))
        .and_then(Value::as_str)
        && !display.is_empty()
    {
        writeln!(stdout, "{display}")?;
    }
    stdout.flush()?;
    Ok(true)
}

fn parse_inspect_shortcut(line: &str) -> Option<(&str, &str)> {
    let (cmd, rest) = match line.find(char::is_whitespace) {
        Some(idx) => (&line[..idx], line[idx..].trim()),
        None => (line, ""),
    };
    match cmd {
        ":t" | ":type" | ":k" | ":kind" | ":i" | ":info" | ":browse" | ":b" | ":doc"
        | ":search" => Some((cmd, rest)),
        _ => None,
    }
}

fn send_request(
    writer: &mut ClientConn,
    reader: &mut BufReader<ClientConn>,
    method: &str,
    params: &Value,
) -> io::Result<Value> {
    let id = NEXT_REQ_ID.fetch_add(1, Ordering::Relaxed);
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
