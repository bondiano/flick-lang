//! Worker VMs of the native HTTP server. When a server starts, the owner
//! certifies its callback and snapshots it with the handler; each worker
//! thread restores that immutable snapshot, aliases intact, into a private
//! heap and runs requests there in instruction batches, so the sockets of
//! the worker keep moving while a callback runs. Globals the callback reads
//! are initialized once per worker and kept across its requests.

use std::collections::BTreeMap;
use std::sync::Arc;
use std::{fmt, mem};

use flick_core::ir::memory::{CodeId, Name};
use flick_vm_core::heap_snap::{HeapSnapper, HeapSnapshot, SnapObject, SnapValue};
use flick_vm_core::{Error, Heap, ProgramOutcome, Value, next_execution_id};
use flick_vm_engine::opcode::Prepared;
use flick_vm_engine::{HttpWorkerHook, WorkerSession};
use flick_vm_stdlib::HostServices;

use crate::host::http_parse::ParsedHttpRequest;
use crate::host::http_server::{CallbackFactory, CallbackVm, count_leaked_worker_heap};
use crate::host::http_values::{ResponseParts, request_record};
use crate::host::offer_http_callbacks;
use crate::http_certify::certify;

/// Instructions a callback runs between two looks at the other sockets.
const BATCH: usize = 8192;
/// Batches a cancelled callback may take to unwind before its frames are
/// dropped as they are.
const UNWIND_BATCHES: usize = 64;

#[derive(Debug)]
pub(crate) struct NativeHttpWorkerHook;

pub(crate) static NATIVE_HTTP_WORKER_HOOK: NativeHttpWorkerHook = NativeHttpWorkerHook;

impl HttpWorkerHook for NativeHttpWorkerHook {
    fn offer_http_callbacks(
        &self,
        heap: &Heap,
        image: &Prepared,
        handler: &Value,
        respond: &Value,
        host_services: &mut HostServices,
    ) {
        if let Some(factory) = WorkerFactory::certify(heap, image, handler, respond) {
            offer_http_callbacks(host_services, Arc::new(factory));
        }
    }
}

struct WorkerFactory {
    image: Arc<Prepared>,
    snapshot: HeapSnapshot,
    handler: SnapValue,
    respond: SnapValue,
    codes: BTreeMap<CodeId, CodeId>,
}

impl WorkerFactory {
    fn certify(heap: &Heap, image: &Prepared, handler: &Value, respond: &Value) -> Option<Self> {
        let name = Name::new("Http.Server", "serve");
        let mut snapper = HeapSnapper::new(heap);
        let handler = snapper.snapshot_root(&name, handler).ok()?;
        let respond = snapper.snapshot_root(&name, respond).ok()?;
        let codes = mem::take(&mut snapper.referenced_codes);
        let snapshot = snapper.finish();
        // A capture that holds shared mutable state keeps the callback on
        // the owner, where every request sees the same state.
        if snapshot
            .objects
            .iter()
            .any(|node| matches!(node.data, SnapObject::Cell { .. } | SnapObject::Lazy { .. }))
        {
            return None;
        }
        let roots = codes
            .iter()
            .map(|code| image.code_indices.get(code).copied())
            .collect::<Option<Vec<_>>>()?;
        certify(image, roots).ok()?;
        Some(Self {
            image: Arc::new(image.clone()),
            snapshot,
            handler,
            respond,
            codes: codes.into_iter().map(|code| (code, code)).collect(),
        })
    }
}

// Not derived: the derived form would link the formatting of every
// instruction and snapshot node into the runtime for a name.
impl fmt::Debug for WorkerFactory {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("WorkerFactory")
    }
}

impl CallbackFactory for WorkerFactory {
    fn start(&self) -> Option<Box<dyn CallbackVm>> {
        let mut heap = Heap::new();
        let execution = next_execution_id();
        let restored = self
            .snapshot
            .restore(
                &mut heap,
                execution,
                &self.codes,
                &[Some(&self.handler), Some(&self.respond)],
                None,
            )
            .ok()?;
        let mut values = restored.values.into_iter().flatten();
        let (Some(handler), Some(respond)) = (values.next(), values.next()) else {
            return None;
        };
        let session = WorkerSession::new(&self.image);
        Some(Box::new(WorkerVm {
            heap,
            image: Arc::clone(&self.image),
            session,
            handler,
            respond,
            execution,
        }))
    }
}

struct WorkerVm {
    heap: Heap,
    image: Arc<Prepared>,
    session: WorkerSession,
    handler: Value,
    respond: Value,
    execution: usize,
}

impl CallbackVm for WorkerVm {
    fn serve(
        &mut self,
        request: ParsedHttpRequest,
        remote: &str,
        between: &mut dyn FnMut() -> bool,
    ) -> Option<ResponseParts> {
        let (respond, arguments) = self.inputs(request, remote).ok()?;
        let outcome = self.session.run_callback(
            &mut self.heap,
            &self.image,
            self.execution,
            respond,
            arguments,
            BATCH,
            UNWIND_BATCHES,
            between,
        );
        let parts = match &outcome {
            ProgramOutcome::Returned(value) => ResponseParts::read(&self.heap, value).ok(),
            _ => None,
        };
        let _ = outcome.release(&mut self.heap);
        parts
    }
}

impl WorkerVm {
    /// The callback and its arguments, the handler and the request.
    fn inputs(
        &mut self,
        request: ParsedHttpRequest,
        remote: &str,
    ) -> Result<(Value, Vec<Value>), Error> {
        let req = request_record(&mut self.heap, 0, remote, request)?;
        let mut values = vec![req];
        for value in [&self.handler, &self.respond] {
            match self.heap.dup(value) {
                Ok(dup) => values.push(dup),
                Err(err) => {
                    self.heap.drop_values(values)?;
                    return Err(err);
                }
            }
        }
        let respond = values.pop().expect("the callback");
        values.reverse();
        if let Err(err) = self.heap.admit_values(&values) {
            values.push(respond);
            self.heap.drop_values(values)?;
            return Err(err);
        }
        Ok((respond, values))
    }
}

impl Drop for WorkerVm {
    fn drop(&mut self) {
        let mut roots = vec![
            mem::replace(&mut self.handler, Value::Unit),
            mem::replace(&mut self.respond, Value::Unit),
        ];
        self.session.drain_roots(&mut roots);
        if self.heap.drop_values(roots).is_err() || self.heap.finish().is_err() {
            count_leaked_worker_heap();
        }
    }
}
