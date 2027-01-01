//! Length-framed socket client for `flick-attach/0.1`.

use std::env;
use std::fs;
use std::io::{self, BufRead, BufReader, Write};
use std::net::TcpStream;
#[cfg(unix)]
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use flick_core::repl::framing::{read_json_frame, write_json_frame};
use flick_vm::attach::{
    AttachAddress, AttachClaimResult, AttachDebugReply, AttachDebugRequest, AttachDescribeResult,
    AttachEvalRequest, AttachEvalResponse, AttachHotSwapRequest, AttachHotSwapResponse,
    AttachListGlobalsParams, AttachListGlobalsResult, AttachSaveImageRequest,
    AttachSaveImageResponse, AttachShowValueRequest, AttachShowValueResponse, ERR_PROGRAM_ENDED,
    PROTOCOL_VERSION, default_attach_runtime_dir, hash_to_hex,
};
use flick_vm::image::{compiler_hash, memory_ir_hash};
use serde::Serialize;
use serde::de::DeserializeOwned;
use serde_json::{Value, json};

const CLIENT_POLL_TIMEOUT: Duration = Duration::from_millis(25);
const HANDSHAKE_TIMEOUT: Duration = Duration::from_secs(5);

/// Why a request has no result.
pub(super) enum CallError {
    /// The server is gone, or about to go.
    Closed(String),
    Refused {
        code: Option<i64>,
        message: String,
    },
    Failed(String),
}

impl CallError {
    pub(super) fn message(self) -> String {
        match self {
            Self::Closed(message) | Self::Refused { message, .. } | Self::Failed(message) => {
                message
            }
        }
    }

    fn refused(error: &Value, otherwise: &str) -> Self {
        let message = (error.get("message").and_then(Value::as_str)).unwrap_or(otherwise);
        let (code, message) = (
            error.get("code").and_then(Value::as_i64),
            message.to_owned(),
        );
        if code == Some(ERR_PROGRAM_ENDED) {
            return Self::Closed(message);
        }
        Self::Refused { code, message }
    }
}

/// Authenticated `Content-Length` framed client connected to a running VM's `AttachServer`.
pub struct AttachClient {
    endpoint_label: String,
    reader: Box<dyn BufRead + Send>,
    writer: Box<dyn Write + Send>,
    next_id: u64,
    /// How long a phrase may run before it is interrupted.
    pub(super) limit: Option<Duration>,
}

impl AttachClient {
    /// Connects and authenticates against `raw_addr` (`"auto"`, Unix socket path, or TCP `host:port`).
    pub fn connect(raw_addr: &str, token_file: Option<&Path>) -> Result<Self, String> {
        let parsed = AttachAddress::parse(raw_addr, token_file.map(Path::to_path_buf))
            .map_err(|e| e.to_string())?;
        match parsed {
            AttachAddress::UnixAuto => {
                let path = discover_single_unix_socket()?;
                Self::connect_unix(&path)
            }
            AttachAddress::UnixPath(path) => Self::connect_unix(&path),
            AttachAddress::Tcp { addr, token_file } => {
                Self::connect_tcp(&addr, token_file.as_deref())
            }
        }
    }

    /// Human-readable label of the connected endpoint.
    #[must_use]
    pub fn endpoint_label(&self) -> &str {
        &self.endpoint_label
    }

    #[cfg(unix)]
    fn connect_unix(path: &Path) -> Result<Self, String> {
        let stream = UnixStream::connect(path).map_err(|err| {
            format!(
                "cannot connect to Unix attach socket `{}`: {err}",
                path.display()
            )
        })?;
        let writer = stream
            .try_clone()
            .map_err(|err| format!("cannot clone Unix socket: {err}"))?;
        stream
            .set_read_timeout(Some(CLIENT_POLL_TIMEOUT))
            .map_err(|err| format!("cannot configure Unix socket timeout: {err}"))?;
        Ok(Self {
            endpoint_label: format!("unix://{}", path.display()),
            reader: Box::new(BufReader::new(stream)),
            writer: Box::new(writer),
            next_id: 1,
            limit: None,
        })
    }

    #[cfg(not(unix))]
    fn connect_unix(_path: &Path) -> Result<Self, String> {
        Err("Unix attach sockets are only supported on Unix platforms".to_owned())
    }

    fn connect_tcp(addr: &str, token_file: Option<&Path>) -> Result<Self, String> {
        let token = resolve_tcp_token(token_file)?;
        let mut stream = TcpStream::connect(addr)
            .map_err(|err| format!("cannot connect to TCP attach endpoint `{addr}`: {err}"))?;
        let _ = stream.set_nodelay(true);
        stream
            .set_read_timeout(Some(HANDSHAKE_TIMEOUT))
            .map_err(|err| format!("cannot configure TCP timeout: {err}"))?;

        let auth_req = json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "auth",
            "params": { "token": token },
        });
        write_json_frame(&mut stream, &auth_req)
            .map_err(|err| format!("failed to send TCP auth handshake: {err}"))?;

        let writer_stream = stream
            .try_clone()
            .map_err(|err| format!("cannot clone TCP stream: {err}"))?;
        let mut reader = BufReader::new(stream);
        let auth_reply: Value = read_json_frame(&mut reader)
            .map_err(|err| format!("failed to read TCP auth response: {err}"))?
            .ok_or_else(|| "connection closed by server during authentication".to_owned())?;
        if let Some(err_obj) = auth_reply.get("error") {
            let msg = err_obj
                .get("message")
                .and_then(Value::as_str)
                .unwrap_or("authentication refused");
            return Err(msg.to_owned());
        }
        reader
            .get_ref()
            .set_read_timeout(Some(CLIENT_POLL_TIMEOUT))
            .map_err(|err| format!("cannot configure TCP poll timeout: {err}"))?;

        Ok(Self {
            endpoint_label: format!("tcp://{addr}"),
            reader: Box::new(reader),
            writer: Box::new(writer_stream),
            next_id: 2,
            limit: None,
        })
    }

    /// Queries the server handshake and verifies protocol + compiler/IR compatibility hashes.
    pub fn describe(&mut self) -> Result<AttachDescribeResult, String> {
        let idle = AtomicBool::new(false);
        let desc: AttachDescribeResult = self.call("describe", &json!({}), &idle, false)?;
        if desc.protocol != PROTOCOL_VERSION {
            return Err(format!(
                "attach protocol mismatch: client `{PROTOCOL_VERSION}`, server `{}`",
                desc.protocol
            ));
        }
        let expected_compiler = hash_to_hex(&compiler_hash());
        if desc.compiler_hash != expected_compiler {
            return Err(format!(
                "compiler hash mismatch: client `{expected_compiler}`, server `{}`",
                desc.compiler_hash
            ));
        }
        let expected_ir = hash_to_hex(&memory_ir_hash());
        if desc.memory_ir_hash != expected_ir {
            return Err(format!(
                "memory-IR hash mismatch: client `{expected_ir}`, server `{}`",
                desc.memory_ir_hash
            ));
        }
        Ok(desc)
    }

    pub fn list_globals(
        &mut self,
        module: Option<&str>,
    ) -> Result<AttachListGlobalsResult, String> {
        let idle = AtomicBool::new(false);
        let params = AttachListGlobalsParams {
            module: module.map(str::to_owned),
        };
        self.call("listGlobals", &params, &idle, false)
    }

    pub fn show_value(
        &mut self,
        req: &AttachShowValueRequest,
        interrupt: &AtomicBool,
    ) -> Result<AttachShowValueResponse, String> {
        self.call("showValue", req, interrupt, true)
    }

    pub fn eval(
        &mut self,
        req: &AttachEvalRequest,
        interrupt: &AtomicBool,
    ) -> Result<AttachEvalResponse, String> {
        self.call("eval", req, interrupt, true)
    }

    pub fn hot_swap(
        &mut self,
        req: &AttachHotSwapRequest,
    ) -> Result<AttachHotSwapResponse, String> {
        let idle = AtomicBool::new(false);
        self.call("hotSwap", req, &idle, false)
    }

    pub fn save_image(
        &mut self,
        entry_module: Option<&str>,
    ) -> Result<AttachSaveImageResponse, String> {
        let idle = AtomicBool::new(false);
        let params = AttachSaveImageRequest {
            entry_module: entry_module.map(str::to_owned),
        };
        self.call("saveImage", &params, &idle, false)
    }

    /// Asks for control of the program, which it may refuse.
    pub(super) fn claim_control(&mut self) -> Result<AttachClaimResult, CallError> {
        self.request("debug/claim", &json!({}), &AtomicBool::new(false), false)
    }

    pub(super) fn debug_command(
        &mut self,
        request: &AttachDebugRequest,
    ) -> Result<AttachDebugReply, CallError> {
        self.request("debug/command", request, &AtomicBool::new(false), false)
    }

    pub(super) fn debug_state(&mut self) -> Result<AttachDebugReply, CallError> {
        self.request("debug/state", &json!({}), &AtomicBool::new(false), false)
    }

    fn call<P: Serialize, R: DeserializeOwned>(
        &mut self,
        method: &str,
        params: &P,
        interrupt: &AtomicBool,
        forward_interrupt: bool,
    ) -> Result<R, String> {
        self.request(method, params, interrupt, forward_interrupt)
            .map_err(CallError::message)
    }

    fn request<P: Serialize, R: DeserializeOwned>(
        &mut self,
        method: &str,
        params: &P,
        interrupt: &AtomicBool,
        forward_interrupt: bool,
    ) -> Result<R, CallError> {
        let req_id = self.next_id;
        self.next_id = self.next_id.saturating_add(1);
        let envelope = json!({
            "jsonrpc": "2.0",
            "id": req_id,
            "method": method,
            "params": params,
        });
        write_json_frame(&mut self.writer, &envelope)
            .map_err(|err| CallError::Closed(format!("attach write error ({method}): {err}")))?;

        let since = Instant::now();
        let mut interrupt_sent = false;
        loop {
            let late = self.limit.is_some_and(|limit| since.elapsed() >= limit);
            if forward_interrupt
                && !interrupt_sent
                && (interrupt.swap(false, Ordering::AcqRel) || late)
            {
                let intr = json!({
                    "jsonrpc": "2.0",
                    "method": "interrupt",
                    "params": {},
                });
                let _ = write_json_frame(&mut self.writer, &intr);
                interrupt_sent = true;
            }

            let frame: Value = match read_json_frame(&mut self.reader) {
                Ok(Some(v)) => v,
                Ok(None) => {
                    return Err(CallError::Closed(format!(
                        "attach connection closed while waiting for `{method}`"
                    )));
                }
                Err(err)
                    if matches!(
                        err.kind(),
                        io::ErrorKind::WouldBlock | io::ErrorKind::TimedOut
                    ) =>
                {
                    continue;
                }
                Err(err)
                    if matches!(
                        err.kind(),
                        io::ErrorKind::ConnectionReset | io::ErrorKind::ConnectionAborted
                    ) =>
                {
                    return Err(CallError::Closed(format!(
                        "attach read error ({method}): {err}"
                    )));
                }
                Err(err) => {
                    return Err(CallError::Failed(format!(
                        "attach read error ({method}): {err}"
                    )));
                }
            };

            if frame.get("id").and_then(Value::as_u64) != Some(req_id) {
                if frame.get("id").is_some_and(Value::is_null)
                    && let Some(err_obj) = frame.get("error")
                {
                    return Err(CallError::refused(err_obj, "connection refused"));
                }
                continue;
            }
            if let Some(err_obj) = frame.get("error") {
                return Err(CallError::refused(err_obj, "remote attach error"));
            }
            let Some(result_val) = frame.get("result") else {
                let missing = format!("missing `result` in `{method}` response");
                return Err(CallError::Failed(missing));
            };
            return serde_json::from_value(result_val.clone()).map_err(|err| {
                CallError::Failed(format!("invalid `{method}` response payload: {err}"))
            });
        }
    }
}

fn discover_single_unix_socket() -> Result<PathBuf, String> {
    let dir = default_attach_runtime_dir()
        .map_err(|err| format!("cannot inspect attach runtime directory: {err}"))?;
    let mut found = Vec::new();
    if let Ok(entries) = fs::read_dir(&dir) {
        for entry in entries.flatten() {
            let path = entry.path();
            let is_sock_name = path.file_name().and_then(|n| n.to_str()).is_some_and(|n| {
                n.starts_with("attach-")
                    && Path::new(n)
                        .extension()
                        .is_some_and(|ext| ext.eq_ignore_ascii_case("sock"))
            });
            if is_sock_name {
                found.push(path);
            }
        }
    }
    found.sort();
    match found.as_slice() {
        [only] => Ok(only.clone()),
        [] => Err(format!(
            "no running VM attach socket found in `{}`; start a VM process with `flick run --target vm --attach` or pass `--attach <ADDR>`",
            dir.display()
        )),
        many => {
            let listed: Vec<String> = many.iter().map(|p| p.display().to_string()).collect();
            Err(format!(
                "multiple running VM attach sockets found ({}); pass `--attach <PATH>` explicitly",
                listed.join(", ")
            ))
        }
    }
}

fn resolve_tcp_token(token_file: Option<&Path>) -> Result<String, String> {
    if let Some(path) = token_file {
        let raw = fs::read_to_string(path)
            .map_err(|err| format!("cannot read attach token file `{}`: {err}", path.display()))?;
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            return Err(format!("attach token file `{}` is empty", path.display()));
        }
        return Ok(trimmed.to_owned());
    }
    if let Ok(env_tok) = env::var("FLICK_ATTACH_TOKEN") {
        let trimmed = env_tok.trim();
        if !trimmed.is_empty() {
            return Ok(trimmed.to_owned());
        }
    }
    if let Ok(dir) = default_attach_runtime_dir()
        && let Ok(entries) = fs::read_dir(&dir)
    {
        let mut tokens: Vec<PathBuf> = entries
            .flatten()
            .map(|e| e.path())
            .filter(|p| {
                p.file_name().and_then(|n| n.to_str()).is_some_and(|n| {
                    n.starts_with("attach-")
                        && Path::new(n)
                            .extension()
                            .is_some_and(|ext| ext.eq_ignore_ascii_case("token"))
                })
            })
            .collect();
        tokens.sort();
        if let [only] = tokens.as_slice()
            && let Ok(raw) = fs::read_to_string(only)
        {
            let trimmed = raw.trim();
            if !trimmed.is_empty() {
                return Ok(trimmed.to_owned());
            }
        }
    }
    Err("TCP attach requires an authentication token: pass `--attach-token-file <PATH>`".to_owned())
}
