//! Asynchronous, cancellable `textDocument/hover` worker so bounded type-level
//! reductions never block the main LSP message loop and honor `$/cancelRequest`
//! as well as document-generation invalidation on `didChange`.

use std::mem;
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread::{self, JoinHandle};

use flick_core::ide::HoverCancelled;
use flick_core::source::FileId;
use flick_core::types::EvalBudget;
use serde_json::{Value, json};

use super::deferred::{INTERNAL_ERROR, REQUEST_CANCELLED};
use super::requests::{INVALID_PARAMS, REQUEST_FAILED, ide};
use super::{Server, Snapshot, protocol};
use crate::fln_files;

type HoverOutcome = Result<Option<(String, (u32, u32))>, HoverCancelled>;

#[derive(Default)]
pub(super) struct HoverQueue {
    active: Option<ActiveHover>,
    queued: Vec<HoverJob>,
}

struct HoverRequest {
    id: Value,
    path: PathBuf,
    text: String,
    generation: u64,
    version: Option<i64>,
}

struct HoverJob {
    request: HoverRequest,
    snapshot: Arc<Snapshot>,
    file: FileId,
    offset: u32,
    budget: EvalBudget,
}

struct ActiveHover {
    request: Option<HoverRequest>,
    cancelled: Arc<AtomicBool>,
    thread: JoinHandle<HoverOutcome>,
}

impl Drop for HoverQueue {
    fn drop(&mut self) {
        if let Some(active) = self.active.take() {
            active.cancelled.store(true, Ordering::Relaxed);
            let _ = active.thread.join();
        }
    }
}

pub(super) fn hover_budget(params: &Value) -> EvalBudget {
    let steps = params["maxSteps"]
        .as_u64()
        .or_else(|| params["budget"]["steps"].as_u64())
        .and_then(|v| u32::try_from(v).ok())
        .unwrap_or(EvalBudget::INTERACTIVE.steps);
    let depth = params["maxDepth"]
        .as_u64()
        .or_else(|| params["budget"]["depth"].as_u64())
        .and_then(|v| u32::try_from(v).ok())
        .unwrap_or(EvalBudget::INTERACTIVE.depth);
    let max_nodes = params["maxNodes"]
        .as_u64()
        .or_else(|| params["budget"]["maxNodes"].as_u64())
        .and_then(|v| u32::try_from(v).ok())
        .unwrap_or(EvalBudget::INTERACTIVE.max_nodes);
    let max_symbol_bytes = params["maxSymbolBytes"]
        .as_u64()
        .or_else(|| params["budget"]["maxSymbolBytes"].as_u64())
        .and_then(|v| usize::try_from(v).ok())
        .unwrap_or(EvalBudget::INTERACTIVE.max_symbol_bytes);
    let max_int_bits = params["maxIntBits"]
        .as_u64()
        .or_else(|| params["budget"]["maxIntBits"].as_u64())
        .and_then(|v| u32::try_from(v).ok())
        .unwrap_or(EvalBudget::INTERACTIVE.max_int_bits);
    EvalBudget {
        steps,
        depth,
        max_nodes,
        max_symbol_bytes,
        max_int_bits,
    }
}

impl Server {
    /// Queues an asynchronous, cancellable `textDocument/hover` job.
    pub(super) fn start_hover(&mut self, id: &Value, params: &Value) {
        let (path, text) = match self.document(params) {
            Ok(doc) => doc,
            Err((code, msg)) => return self.send(&protocol::error(id, code, &msg)),
        };
        let position = &params["position"];
        if position["line"].as_u64().is_none() || position["character"].as_u64().is_none() {
            return self.send(&protocol::error(id, INVALID_PARAMS, "expected a position"));
        }
        if fln_files::is_fln_path(&path) {
            return self.send(&protocol::response(id, &Value::Null));
        }
        let offset = protocol::offset(&text, position);
        let budget = hover_budget(params);
        let version = self.versions.get(&path).copied();
        let generation = self.generation;
        let snapshot = self.snapshot_arc_for(&path);
        let Some(file) = snapshot.file(&path) else {
            return self.send(&protocol::response(id, &Value::Null));
        };
        let request = HoverRequest {
            id: id.clone(),
            path,
            text,
            generation,
            version,
        };
        self.hover.queued.push(HoverJob {
            request,
            snapshot,
            file,
            offset,
            budget,
        });
        self.poll_hover();
    }

    /// Cancels one hover request (`Some(id)` -> `-32800`) or invalidates all
    /// stale in-flight/queued hovers after a document change (`None` -> `null`).
    pub(super) fn cancel_hover(&mut self, id: Option<&Value>) {
        if let Some(target) = id {
            if let Some(active) = &mut self.hover.active
                && let Some(req) = active.request.take_if(|r| r.id == *target)
            {
                active.cancelled.store(true, Ordering::Relaxed);
                self.send(&protocol::error(
                    &req.id,
                    REQUEST_CANCELLED,
                    "request cancelled",
                ));
            }
            if let Some(pos) = self
                .hover
                .queued
                .iter()
                .position(|j| j.request.id == *target)
            {
                let job = self.hover.queued.remove(pos);
                self.send(&protocol::error(
                    &job.request.id,
                    REQUEST_CANCELLED,
                    "request cancelled",
                ));
            }
        } else {
            if let Some(req) = self.hover.active.as_mut().and_then(|active| {
                active.cancelled.store(true, Ordering::Relaxed);
                active.request.take()
            }) {
                self.send(&protocol::response(&req.id, &Value::Null));
            }
            for job in mem::take(&mut self.hover.queued) {
                self.send(&protocol::response(&job.request.id, &Value::Null));
            }
        }
    }

    /// Harvests completed background hover jobs and launches the next queued job.
    pub(super) fn poll_hover(&mut self) {
        while let Some(active) = self
            .hover
            .active
            .take_if(|active| active.thread.is_finished())
        {
            let joined = active.thread.join();
            if let Some(request) = active.request {
                let current = self.generation == request.generation
                    && self.versions.get(&request.path).copied() == request.version
                    && self
                        .docs
                        .get(&request.path)
                        .is_none_or(|doc| doc == &request.text);
                let reply = match joined {
                    Ok(Ok(Some((markdown, (s, e))))) if current => protocol::response(
                        &request.id,
                        &json!({
                            "contents": { "kind": "markdown", "value": markdown },
                            "range": protocol::range(&request.text, s, e),
                        }),
                    ),
                    Ok(Ok(None | Some(_)) | Err(HoverCancelled)) => {
                        protocol::response(&request.id, &Value::Null)
                    }
                    Err(_) => protocol::error(&request.id, INTERNAL_ERROR, "hover failed"),
                };
                self.send(&reply);
            }
            self.spawn_next_hover();
        }
        if self.hover.active.is_none() {
            self.spawn_next_hover();
        }
    }

    #[cfg(test)]
    pub(super) fn has_active_hover(&self) -> bool {
        self.hover.active.is_some() || !self.hover.queued.is_empty()
    }

    fn spawn_next_hover(&mut self) {
        if self.hover.active.is_some() || self.hover.queued.is_empty() {
            return;
        }
        let job = self.hover.queued.remove(0);
        let cancelled = Arc::new(AtomicBool::new(false));
        let stop = Arc::clone(&cancelled);
        let snapshot = job.snapshot;
        let file = job.file;
        let offset = job.offset;
        let budget = job.budget;
        let wake = self.wake.clone();
        let thread = thread::Builder::new()
            .name("flick-lsp-hover".into())
            .spawn(move || {
                snapshot.enter();
                let res = ide(&snapshot).hover_with_options(file, offset, budget, Some(&stop));
                if let Some(wake) = wake {
                    wake();
                }
                res
            });
        match thread {
            Ok(thread) => {
                self.hover.active = Some(ActiveHover {
                    request: Some(job.request),
                    cancelled,
                    thread,
                });
            }
            Err(err) => self.send(&protocol::error(
                &job.request.id,
                REQUEST_FAILED,
                &err.to_string(),
            )),
        }
    }
}
