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

use crate::image::heap_snap::HeapSnapper;
use crate::image::heap_types::{HeapSnapshot, SnapObject, SnapValue};
use crate::reference::program::next_execution_id;
use crate::reference::{Error, Heap, HostMode, LanguageExit, ProgramOutcome, Value};
use crate::stdlib::host::http_parse::ParsedHttpRequest;
use crate::stdlib::host::http_server::{CallbackFactory, CallbackVm, count_leaked_worker_heap};
use crate::stdlib::host::http_values::{ResponseParts, request_record};

use super::http_certify::certify;
use super::machine::{GlobalOrigin, GlobalState, Machine, RegVal};
use super::opcode::Prepared;
use super::stepper::StepLoopExit;

/// Instructions a callback runs between two looks at the other sockets.
const BATCH: usize = 8192;
/// Batches a cancelled callback may take to unwind before its frames are
/// dropped as they are.
const UNWIND_BATCHES: usize = 64;

impl Machine<'_, '_> {
    /// Before `HttpBind` starts a server with the staged options, handler
    /// and callback: certifies the callback and the handler for the
    /// workers and offers the host their snapshot.
    pub(super) fn offer_http_callbacks(&mut self) {
        // A sandboxed run keeps every request within its own limits, and a warm
        // image keeps pre-initialized/migrated globals on the owner VM.
        if self.sandbox.bounds_work() || self.global_origin == GlobalOrigin::Warm {
            return;
        }
        let (Some(handler), Some(respond)) = (self.scratch.get(1), self.scratch.get(2)) else {
            return;
        };
        if let Some(factory) = WorkerFactory::certify(self.heap, self.image, handler, respond) {
            self.host_services.offer_http_callbacks(Arc::new(factory));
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
        let globals = (0..self.image.globals.len())
            .map(|_| GlobalState::Empty)
            .collect();
        Some(Box::new(WorkerVm {
            heap,
            image: Arc::clone(&self.image),
            globals,
            handler,
            respond,
            execution,
        }))
    }
}

struct WorkerVm {
    heap: Heap,
    image: Arc<Prepared>,
    globals: Vec<GlobalState>,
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
        let mut machine = Machine::new(
            &mut self.heap,
            &self.image,
            arguments,
            u64::MAX,
            HostMode::LiveOs,
            Vec::new(),
            false,
        );
        machine.execution = self.execution;
        machine.globals = mem::take(&mut self.globals);
        machine.attn.set_top(RegVal::from_value(respond));
        let result = drive(&mut machine, between);
        self.globals = mem::take(&mut machine.globals);
        let outcome = machine.finish(result);
        // A global a cancelled callback was initializing starts over.
        for global in &mut self.globals {
            if matches!(global, GlobalState::Initializing) {
                *global = GlobalState::Empty;
            }
        }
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

/// Runs the callback in batches; when `between` cancels it, interrupts it
/// so its frames unwind and its finalizers run.
fn drive(
    machine: &mut Machine<'_, '_>,
    between: &mut dyn FnMut() -> bool,
) -> Result<LanguageExit, Error> {
    let mut unwinding = None;
    loop {
        match machine.run_steps(BATCH)? {
            StepLoopExit::Finished(exit) => return Ok(exit),
            StepLoopExit::Paused(_) | StepLoopExit::Idle => match unwinding.as_mut() {
                None if !between() => {
                    unwinding = Some(0);
                    machine.interrupt_active_fiber()?;
                }
                None => {}
                Some(batches) if *batches >= UNWIND_BATCHES => {
                    return Err(Error::UnsupportedOperation(
                        "a cancelled HTTP callback did not unwind",
                    ));
                }
                Some(batches) => {
                    *batches += 1;
                    machine.interrupt_active_fiber()?;
                }
            },
        }
    }
}

impl Drop for WorkerVm {
    fn drop(&mut self) {
        let mut roots = vec![
            mem::replace(&mut self.handler, Value::Unit),
            mem::replace(&mut self.respond, Value::Unit),
        ];
        for global in mem::take(&mut self.globals) {
            if let GlobalState::Ready(reg) = global {
                Machine::reg_into_roots(reg, &mut roots);
            }
        }
        if self.heap.drop_values(roots).is_err() || self.heap.finish().is_err() {
            count_leaked_worker_heap();
        }
    }
}
