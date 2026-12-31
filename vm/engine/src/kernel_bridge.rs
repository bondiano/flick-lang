//! Engine `Machine` adapters for `flick-vm-kernel` sandbox, debug, and plugin hooks.

#[cfg(feature = "vm-plugins")]
use std::sync::Arc;

use flick_vm_core::Error;
use flick_vm_core::debug::{DebugRun, FrameValue, Site};
use flick_vm_core::flat::{FlatCause, FlatHeap, FlatId, FlatVal};
#[cfg(feature = "vm-plugins")]
use flick_vm_core::plugins_abi::{PluginCallOutcome, PluginValue};
use flick_vm_core::sandbox::SandboxConfig;
#[cfg(feature = "wasm-region-emit")]
use flick_vm_kernel::debug::debug_blocks_native;
use flick_vm_kernel::debug::{
    DebugHost, debug_saw_failure, debug_stops_before_with, debug_stops_on_failure,
};
#[cfg(feature = "vm-plugins")]
use flick_vm_kernel::plugins::plugin_invoker;
use flick_vm_kernel::sandbox::{
    SandboxHost, begin_sandbox_unwind, check_sandbox_pre_step, check_stack_depth,
    configure_sandbox, handle_sandbox_step_result, restore_heap_limit, take_sandbox_abort,
};
use flick_vm_kernel::{NoopObserver, SandboxAbort, SandboxRuntime};
#[cfg(feature = "vm-plugins")]
use flick_vm_kernel::{PendingHostTask, PendingPluginWait};

use super::machine::Machine;
#[cfg(feature = "vm-plugins")]
use super::machine::ParkReason;
use super::opcode::Instr;
use super::stepper_debug::{reg_view, value_preview};

impl SandboxHost for Machine<'_, '_> {
    type Id = FlatId;
    type Val = FlatVal;
    type Cause = FlatCause;
    type Heap = FlatHeap;
    type Observer = NoopObserver;

    fn sandbox_ref(&self) -> &SandboxRuntime {
        &self.sandbox
    }

    fn sandbox_mut(&mut self) -> &mut SandboxRuntime {
        &mut self.sandbox
    }

    fn frame_depth(&self) -> usize {
        self.frames.len()
    }

    fn sandbox_heap(&self) -> &FlatHeap {
        self.heap
    }

    fn sandbox_heap_mut(&mut self) -> &mut FlatHeap {
        self.heap
    }

    fn sandbox_fuel_mut(&mut self) -> &mut u64 {
        &mut self.fuel
    }

    fn clear_active_fiber_parked(&mut self) {
        if let Some(rec) = self.fiber_table.get_mut(&self.active_fiber) {
            rec.parked = None;
        }
    }

    fn release_pending_on_sandbox_abort(&mut self) -> Result<(), Error> {
        self.release_operands()?;
        if let Some(pending) = self.pending.take() {
            self.drop_reg(pending)?;
        }
        if let Some(handler) = self.pending_handler.take() {
            self.drop_reg(handler)?;
        }
        Ok(())
    }

    fn replace_failure_for_sandbox_abort(&mut self, cause: FlatCause) -> Option<FlatCause> {
        self.attn.replace_failure(cause)
    }

    fn mark_failure_elected_for_abort(&mut self) {
        self.failure_elected = true;
    }

    fn sync_sandbox_attention(&mut self) {
        self.update_sandbox_attention();
    }
}

impl DebugHost for Machine<'_, '_> {
    type Id = FlatId;
    type Val = FlatVal;
    type Cause = FlatCause;
    type Heap = FlatHeap;

    fn take_debug_run(&mut self) -> Option<Box<DebugRun>> {
        self.attn.take_debug()
    }

    fn set_debug_run(&mut self, run: Option<Box<DebugRun>>) {
        self.attn.set_debug(run);
    }

    fn debug_run(&self) -> Option<&DebugRun> {
        self.attn.debug()
    }

    fn debug_run_mut(&mut self) -> Option<&mut DebugRun> {
        self.attn.debug_mut()
    }

    fn failure_cause(&self) -> Option<&FlatCause> {
        self.attn.failure()
    }

    fn debug_heap(&self) -> &FlatHeap {
        self.heap
    }

    fn debug_fiber(&self) -> usize {
        self.active_fiber
    }
}

impl Machine<'_, '_> {
    pub(super) fn configure_sandbox(&mut self, config: &SandboxConfig) {
        configure_sandbox(self, config);
    }

    pub(super) fn restore_heap_limit(&mut self) {
        restore_heap_limit(self);
    }

    pub(super) fn take_sandbox_abort(&mut self) -> Option<SandboxAbort> {
        take_sandbox_abort(self)
    }

    pub(super) fn check_stack_depth(&self, added_frames: usize) -> Result<(), Error> {
        check_stack_depth(self, added_frames)
    }

    pub(super) fn check_sandbox_pre_step(&mut self) -> Result<bool, Error> {
        check_sandbox_pre_step(self)
    }

    pub(super) fn handle_sandbox_step_result(
        &mut self,
        res: Result<(), Error>,
    ) -> Result<(), Error> {
        handle_sandbox_step_result(self, res)
    }

    pub(super) fn begin_sandbox_unwind(&mut self, abort: SandboxAbort) -> Result<(), Error> {
        begin_sandbox_unwind(self, abort)
    }

    pub(super) fn handler_abort_unwind(&mut self, id: usize) -> Result<(), Error> {
        let activation = self.activations.remove(&id).expect("aborted handler");
        self.bump_handler_epoch();
        self.current_owner = activation.owner;
        let mut roots = Vec::new();
        Self::activation_roots(activation, &mut roots);
        self.heap.drop_values(roots)
    }

    #[cfg(feature = "vm-plugins")]
    pub(super) fn exec_plugin(
        &mut self,
        dst: usize,
        plugin: &str,
        name: &str,
        intrinsic: bool,
        args: &[usize],
    ) -> Result<(), Error> {
        self.stage_slots(args)?;
        let plugins = self.plugins.as_ref().map(Arc::clone);
        let invoker = plugin_invoker(self.sandbox.capabilities, plugins.as_deref(), plugin, name)?;
        // the arguments cross as they are in the flat heap: a record as its
        // fields, `Bytes` as buffers of the plugin, lent or moved, and the
        // result's stay there
        let host = invoker.buffers(plugin, name, intrinsic)?;
        let mut values = Vec::with_capacity(self.scratch.len());
        for &arg in &self.scratch {
            if let Err(err) = self.heap.push_plugin_values(arg, &host, &mut values) {
                // buffers moved to a call that never happens end
                for value in values {
                    if let PluginValue::OwnedBytes(buffer) = value {
                        host.discard(buffer.handle);
                    }
                }
                return Err(err);
            }
        }
        // a `String` is copied out of the flat heap
        for len in values.iter().filter_map(PluginValue::payload_len) {
            invoker.copied(len);
        }
        let now_ns = self.sync_live_clock();
        self.host_services.sync_plugin_clock(self.host_mode, now_ns);
        let outcome = invoker.invoke_async(plugin, name, intrinsic, &values)?;
        match outcome {
            PluginCallOutcome::Ready(result) => {
                let value = self.heap.from_plugin_value(result, &host)?;
                self.finish_primitive(dst, value)
            }
            PluginCallOutcome::Suspend(task_id) => {
                self.release_operands()?;
                self.pending_host_tasks.insert(
                    task_id,
                    PendingHostTask {
                        fiber: self.active_fiber,
                        binding: dst,
                        catch_fn: None,
                        plugin_wait: Some(PendingPluginWait {
                            plugin: plugin.to_owned(),
                            name: name.to_owned(),
                        }),
                    },
                );
                self.park_current(ParkReason::HostTask { id: task_id })
            }
        }
    }

    /// Whether the attached debugger stops before the top frame's next
    /// instruction, which has not run then.
    #[inline(never)]
    pub(super) fn debug_stops_before(&mut self) -> bool {
        debug_stops_before_with(self, |run, this| {
            let frame = this.frames.last().expect("running frame");
            let (code, pc) = (frame.code, frame.pc);
            let function = &this.image.functions[code];
            let operation = match function.instructions.get(pc) {
                Some(
                    Instr::Perform { op_id, .. }
                    | Instr::PerformScalar { op_id, .. }
                    | Instr::PerformUnitMemo { op_id, .. },
                ) => this
                    .image
                    .operations
                    .get(*op_id)
                    .map(|op| (op.effect.as_str(), op.op.as_str())),
                _ => None,
            };
            // `Some(None)` returns the unit value.
            let returned = match function.instructions.get(pc) {
                Some(Instr::Return { value }) => Some(Some(*value)),
                Some(Instr::ReturnUnit) => Some(None),
                _ => None,
            };
            let site = Site {
                code: this.image.ir_codes[code],
                helper: function.debug.helper,
                entry: pc == 0,
                returning: returned.is_some(),
                span: function.spans.get(pc).copied().flatten(),
                prologue: function.debug.prologue,
                fiber: this.active_fiber,
                depth: this.frames.len(),
                operation,
            };
            let register = |slot: usize| {
                let reg = this.registers.get(frame.base + slot);
                reg.filter(|reg| reg.is_occupied()).copied()
            };
            let read = |value| {
                let reg = match value {
                    FrameValue::Capture(index) => {
                        let closure = register(*function.params.first()?)?;
                        this.heap.closure_captures(closure)?.get(index).copied()?
                    }
                    FrameValue::Argument => register(*function.params.get(1)?)?,
                    FrameValue::Returned => register(returned??)?,
                };
                reg_view(this.heap, reg)
            };
            let image = this.image;
            let frames = &this.frames;
            let stops = run.before(
                &site,
                |depth| image.functions[frames[depth].code].debug.helper,
                read,
            );
            if run.wants_return() {
                match returned {
                    Some(Some(slot)) => {
                        run.set_returned(register(slot).map(|reg| value_preview(this.heap, reg)));
                    }
                    Some(None) => run.set_returned(Some("()".to_owned())),
                    None => {}
                }
            }
            stops
        })
    }

    /// Tells the attached debugger the cause a failure was elected to.
    pub(super) fn debug_saw_failure(&mut self) {
        debug_saw_failure(self);
    }

    /// Whether the attached debugger stops on the failure raised since the
    /// last step, before it is elected and frames unwind for it.
    #[inline(never)]
    pub(super) fn debug_stops_on_failure(&mut self) -> Result<bool, Error> {
        debug_stops_on_failure(self)
    }

    /// Whether a native region must run as bytecode for the debugger.
    #[cfg(feature = "wasm-region-emit")]
    pub(super) fn debug_blocks_native(&self) -> bool {
        debug_blocks_native(self)
    }
}
