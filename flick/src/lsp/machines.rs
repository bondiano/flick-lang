//! The state machines of a file for the statechart view beside it. A view
//! asks again after each edit, and the analysis thread answers over the
//! modules it has checked already, so an edit costs one check of a module.

use std::collections::HashMap;
use std::mem;
use std::path::PathBuf;

use flick_core::diagnostics::Severity;
use flick_core::project::{self, ModuleCache};
use serde_json::{Value, json};

use super::deferred::{INTERNAL_ERROR, REQUEST_CANCELLED};
use super::requests::INVALID_PARAMS;
use super::snapshot::{Caches, Context, analyze};
use super::{Server, protocol};

/// A request, with the documents as they were when it came.
pub(super) struct Request {
    id: Value,
    path: PathBuf,
    version: Option<i64>,
    docs: HashMap<PathBuf, String>,
}

pub(super) struct Drawn {
    id: Value,
    result: Value,
}

/// The machines of the file of `request`: with an error in its project there
/// are none, and `errors` tells that from a file that declares none.
pub(super) fn draw(caches: &mut Caches, request: Request) -> Drawn {
    let context = Context::of(&request.docs, &request.path);
    let cache = caches.entry(context).or_default();
    if !cache.keeps_ir() {
        // what it holds was kept without the code that machines are read from
        *cache = ModuleCache::default();
        cache.keep_ir(true);
    }
    let snapshot = analyze(&request.docs, &request.path, caches);
    let viewed = (snapshot.file(&request.path)).and_then(|file| snapshot.analysis.by_file(file));
    let modules = &snapshot.analysis.compilation.modules;
    let machines = viewed.map_or_else(Vec::new, |module| {
        project::drawings(modules, &snapshot.sources, &module.name)
    });
    let mut diagnostics = snapshot.analysis.diagnostics.iter();
    let errors = diagnostics.any(|d| d.severity == Severity::Error);
    Drawn {
        id: request.id,
        result: json!({ "version": request.version, "errors": errors, "machines": machines }),
    }
}

impl Server {
    pub(super) fn start_machines(&mut self, id: &Value, params: &Value) {
        let uri = params["textDocument"]["uri"].as_str().unwrap_or("");
        let Some(path) = protocol::path_of(uri) else {
            let text = format!("not a file: `{uri}`");
            return self.send(&protocol::error(id, INVALID_PARAMS, &text));
        };
        self.machines.push(id.clone());
        self.worker.draw(Request {
            id: id.clone(),
            version: self.versions.get(&path).copied(),
            path,
            docs: self.docs.clone(),
        });
    }

    pub(super) fn poll_machines(&mut self) {
        while let Some(Drawn { id, result }) = self.worker.drawn() {
            if let Some(at) = self.machines.iter().position(|asked| *asked == id) {
                self.machines.remove(at);
                self.send(&protocol::response(&id, &result));
            }
        }
    }

    pub(super) fn cancel_machines(&mut self, id: &Value) {
        if let Some(at) = self.machines.iter().position(|asked| asked == id) {
            self.machines.remove(at);
            self.send(&protocol::error(id, REQUEST_CANCELLED, "request cancelled"));
        }
    }

    /// Answers what a thread that ended left without an answer.
    pub(super) fn fail_machines(&mut self) {
        for id in mem::take(&mut self.machines) {
            self.send(&protocol::error(&id, INTERNAL_ERROR, "the analysis failed"));
        }
    }
}
