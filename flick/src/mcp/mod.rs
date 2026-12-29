//! `flick mcp --stdio`: the language server's answers for coding agents, by
//! the Model Context Protocol: one JSON-RPC message per line of stdin and of
//! stdout, where nothing else is written; logs go to stderr. Only `flick_fix`
//! changes a file, and only when `--allow-fix` lets it.

mod answer;
mod effects;
mod fix;
mod hook;
mod questions;
mod target;
mod tools;

pub(crate) use answer::{Question, Refusal};
pub(crate) use fix::{Repair, Verdict, Wanted};
pub(crate) use target::Paths;

use std::collections::HashMap;
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{self, Receiver};
use std::sync::{Arc, Mutex, PoisonError};
use std::{env, slice, thread};

use flick_core::diagnostics::Diagnostic;
use flick_core::project::{self, workspace};
use flick_core::source::SourceMap;
use serde_json::{Value, json};
use tracing::{debug, error, info};

use crate::args::{GlobalArguments, McpArguments};
use crate::lsp::{self, canonical, protocol};
use crate::report;
use crate::sources::FsHost;
use tools::Tools;

/// The protocol versions with this handshake, the newest first.
const VERSIONS: [&str; 4] = ["2025-11-25", "2025-06-18", "2025-03-26", "2024-11-05"];

const PARSE_ERROR: i64 = -32700;
const INVALID_REQUEST: i64 = -32600;
const METHOD_NOT_FOUND: i64 = -32601;
const INVALID_PARAMS: i64 = -32602;

/// The requests read and not answered yet, by id, and whether the client
/// cancelled each.
#[derive(Clone, Default)]
struct Waiting(Arc<Mutex<HashMap<String, Arc<AtomicBool>>>>);

impl Waiting {
    /// Records what `message` asks or cancels, as soon as it is read: the
    /// request it cancels may be the one being answered.
    fn note(&self, message: &Value) {
        let mut waiting = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        let batch = message.as_array().map(Vec::as_slice);
        for message in batch.unwrap_or(slice::from_ref(message)) {
            match (message["method"].as_str(), message.get("id")) {
                (Some(_), Some(id)) => {
                    waiting.entry(id.to_string()).or_default();
                }
                (Some("notifications/cancelled"), None) => {
                    let id = message["params"]["requestId"].to_string();
                    if let Some(flag) = waiting.get(&id) {
                        flag.store(true, Ordering::Relaxed);
                    }
                }
                _ => {}
            }
        }
    }

    fn flag(&self, id: &Value) -> Arc<AtomicBool> {
        let mut waiting = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        Arc::clone(waiting.entry(id.to_string()).or_default())
    }

    fn done(&self, id: &Value) {
        let mut waiting = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        waiting.remove(&id.to_string());
    }
}

pub fn serve(options: &McpArguments, global: &GlobalArguments) -> ExitCode {
    let cwd = canonical(&env::current_dir().unwrap_or_default());
    let root = match root(&cwd, global.project.as_deref()) {
        Ok(root) => root,
        Err(diagnostic) => {
            report::render(global, &SourceMap::default(), &[diagnostic]);
            return ExitCode::from(2);
        }
    };
    if !lsp::start() {
        return ExitCode::FAILURE;
    }
    info!(root = %root.display(), "answering agents");
    let mut tools = Tools::new(root, cwd, options.allow_fix);
    let waiting = Waiting::default();
    let lines = spawn_reader(waiting.clone());
    while let Ok(line) = lines.recv() {
        let reply = match line {
            Ok(message) => respond(&mut tools, &waiting, &message),
            Err(why) => Some(protocol::error(
                &Value::Null,
                PARSE_ERROR,
                &format!("not JSON: {why}"),
            )),
        };
        if let Some(reply) = reply
            && let Err(why) = writeln!(io::stdout().lock(), "{reply}")
        {
            info!(%why, "the client is gone");
            break;
        }
    }
    info!("language server stopped");
    ExitCode::SUCCESS
}

/// The directory no question leaves: the workspace or project of
/// `--project` or of the working directory, which it is without either.
/// An error when `--project` names no project.
pub(crate) fn root(cwd: &Path, project: Option<&str>) -> Result<PathBuf, Diagnostic> {
    let manifest = |dir: &Path| dir.join(project::CONFIG_FILE).is_file();
    let own = match project {
        Some(given) => {
            let path = canonical(&cwd.join(given));
            let named = path.extension().is_some_and(|e| e == "toml");
            let dir = if named { path.parent() } else { Some(&*path) };
            let Some(dir) = dir.filter(|dir| manifest(dir)) else {
                let message = format!("no `{}` at `{given}`", project::CONFIG_FILE);
                return Err(project::no_project(message));
            };
            dir.to_path_buf()
        }
        None => match cwd.ancestors().find(|dir| manifest(dir)) {
            Some(dir) => dir.to_path_buf(),
            None => return Ok(cwd.to_path_buf()),
        },
    };
    // one that does not read is reported by the answers
    let around = workspace::find(&FsHost::new(), &mut SourceMap::default(), &own);
    Ok(around.ok().flatten().map_or(own, |around| around.root))
}

/// Reads messages on a thread of their own, so that a cancellation is seen
/// while an answer is computed. The channel closes at the end of the input.
fn spawn_reader(waiting: Waiting) -> Receiver<serde_json::Result<Value>> {
    let (lines, received) = mpsc::channel();
    let read = move || {
        for line in io::stdin().lock().split(b'\n') {
            let line = match line {
                Ok(line) => line,
                Err(why) => {
                    error!(%why, "cannot read stdin");
                    return;
                }
            };
            if line.trim_ascii().is_empty() {
                continue;
            }
            let message = serde_json::from_slice(&line);
            if let Ok(message) = &message {
                waiting.note(message);
            }
            if lines.send(message).is_err() {
                return;
            }
        }
    };
    (thread::Builder::new().name("flick-mcp-input".to_owned()))
        .spawn(read)
        .expect("the protocol reader starts");
    received
}

/// The answer to `message`, or to each of a batch, when it wants one.
fn respond(tools: &mut Tools, waiting: &Waiting, message: &Value) -> Option<Value> {
    if let Some(batch) = message.as_array().filter(|batch| !batch.is_empty()) {
        let replies: Vec<Value> = (batch.iter())
            .filter_map(|message| respond_one(tools, waiting, message))
            .collect();
        return (!replies.is_empty()).then_some(Value::Array(replies));
    }
    respond_one(tools, waiting, message)
}

fn respond_one(tools: &mut Tools, waiting: &Waiting, message: &Value) -> Option<Value> {
    let id = message.get("id");
    let method = message["method"].as_str();
    // the server asks the client nothing, so no response is one it waits for
    let response = message.get("result").or(message.get("error")).is_some();
    if method.is_none() && id.is_some() && response {
        return None;
    }
    let valid = id.is_none_or(|id| id.is_string() || id.is_i64() || id.is_u64());
    let Some(method) = method.filter(|_| valid && message["jsonrpc"] == "2.0") else {
        let id = id.filter(|_| valid).unwrap_or(&Value::Null);
        waiting.done(id);
        let why = "not a JSON-RPC 2.0 request with a string or integer id";
        return Some(protocol::error(id, INVALID_REQUEST, why));
    };
    // a notification, which the reader took what it needs from
    let id = id?;
    let cancelled = waiting.flag(id);
    let reply = request(tools, method, &message["params"], &cancelled);
    waiting.done(id);
    debug!(method, %id, "request handled");
    match reply {
        Ok(result) => result.map(|result| protocol::response(id, &result)),
        Err((code, why)) => Some(protocol::error(id, code, &why)),
    }
}

/// The result of a request; `None` when it was cancelled.
fn request(
    tools: &mut Tools,
    method: &str,
    params: &Value,
    cancelled: &AtomicBool,
) -> Result<Option<Value>, (i64, String)> {
    match method {
        "initialize" => {
            let asked = params["protocolVersion"].as_str();
            let version = (VERSIONS.iter().find(|v| Some(**v) == asked)).unwrap_or(&VERSIONS[0]);
            Ok(Some(json!({
                "protocolVersion": version,
                "capabilities": { "tools": {} },
                "serverInfo": { "name": "flick", "version": env!("CARGO_PKG_VERSION") },
                "instructions": tools.instructions(),
            })))
        }
        "ping" => Ok(Some(json!({}))),
        "tools/list" => Ok(Some(json!({ "tools": tools.list() }))),
        "tools/call" => {
            let name = params["name"].as_str().unwrap_or_default();
            let tool = tools.find(name).map_err(|why| (INVALID_PARAMS, why))?;
            Ok(tools.call(tool, &params["arguments"], cancelled))
        }
        _ => Err((METHOD_NOT_FOUND, format!("no method `{method}`"))),
    }
}
