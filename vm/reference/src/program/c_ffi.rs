// Native C FFI call dispatch and synchronous `FuncRef` callback execution on Reference.

#[cfg(not(target_arch = "wasm32"))]
use std::sync::atomic::AtomicU64;

#[cfg(not(target_arch = "wasm32"))]
use flick_vm_kernel::c_ffi::{FfiHost, exec_ffi_call_staged, invoke_callback_shared};

#[cfg(not(target_arch = "wasm32"))]
static NEXT_NATIVE_CB_ID: AtomicU64 = AtomicU64::new(1 << 62);

#[cfg(target_arch = "wasm32")]
impl Machine<'_, '_> {
    #[expect(
        clippy::unnecessary_wraps,
        reason = "matches fallible load-time C FFI link hook on native targets"
    )]
    pub(super) fn link_native_ffi(&mut self) -> Result<(), Error> {
        let _ = &self.native_ffi;
        Ok(())
    }
}

#[cfg(not(target_arch = "wasm32"))]
struct RefFfiHost<'m, 'h, 'p> {
    machine: &'m mut Machine<'h, 'p>,
    binding: Option<Local>,
}

#[cfg(not(target_arch = "wasm32"))]
struct RefSavedCbState {
    scratch: Vec<Value>,
    pending: Option<Value>,
    sync_cb_result: Option<(u64, Result<Value, CauseToken>)>,
}

#[cfg(not(target_arch = "wasm32"))]
impl CallbackInvoker for RefFfiHost<'_, '_, '_> {
    fn heap_mut(&mut self) -> &mut Heap {
        self.machine.heap
    }

    fn invoke_callback(&mut self, closure: &Value, args: Vec<Value>) -> CallbackOutcome {
        self.machine.invoke_callback(closure, args)
    }
}

#[cfg(not(target_arch = "wasm32"))]
impl FfiHost for RefFfiHost<'_, '_, '_> {
    type SavedState = RefSavedCbState;

    fn capabilities(&self) -> CapabilitySet {
        self.machine.sandbox.capabilities
    }

    fn cloned_native_ffi(&self) -> LinkedFfi {
        self.machine.native_ffi.clone()
    }

    fn finish_ffi_outcome(&mut self, outcome: FfiCallOutcome) -> Result<(), Error> {
        match outcome {
            FfiCallOutcome::Value(val) => {
                let binding = self.binding.expect("c ffi call binding");
                self.machine.store(binding, val)
            }
            FfiCallOutcome::Defect(spec) => self.machine.raise_defect(spec),
            FfiCallOutcome::Raised(val) => {
                self.machine.scratch.push(val);
                self.machine.raise_ordinary()
            }
            FfiCallOutcome::Failed(cause) => {
                self.machine.failure = Some(cause);
                self.machine.failure_elected = self.machine.sandbox.abort.is_some();
                Ok(())
            }
        }
    }

    fn check_callback_stack(&self) -> Result<(), Error> {
        self.machine.check_stack_depth(1)
    }

    fn save_callback_state(&mut self) -> Self::SavedState {
        RefSavedCbState {
            scratch: mem::take(&mut self.machine.scratch),
            pending: self.machine.pending.take(),
            sync_cb_result: self.machine.foreign.sync_cb_result.take(),
        }
    }

    fn restore_callback_state(&mut self, saved: Self::SavedState) {
        self.machine.scratch = saved.scratch;
        self.machine.pending = saved.pending;
        self.machine.foreign.sync_cb_result = saved.sync_cb_result;
    }

    fn push_callback_frame(
        &mut self,
        callee: Value,
        first_arg: Value,
        remaining_args: VecDeque<Value>,
        req_id: u64,
    ) -> Result<(), Error> {
        self.machine.scratch.extend([callee, first_arg]);
        self.machine.apply_fresh(Destination::HostSyncCallback {
            req_id,
            remaining_args,
        })
    }

    fn run_callback_loop(
        &mut self,
        req_id: u64,
        min_frames: usize,
    ) -> Result<Result<Value, CauseToken>, Error> {
        self.machine.run_native_callback(req_id, min_frames)
    }

    fn frame_depth_for_cb(&self) -> usize {
        self.machine.frames.len()
    }

    fn release_operands_after_cb(&mut self) -> Result<(), Error> {
        self.machine.release_operands()
    }
}

#[cfg(not(target_arch = "wasm32"))]
impl Machine<'_, '_> {
    pub(super) fn link_native_ffi(&mut self) -> Result<(), Error> {
        let linked = link_program_with(
            self.program,
            self.sandbox.capabilities,
            default_host_runtime().ffi_linker,
        )
        .map_err(FfiLinkError::into_vm_error)?;
        self.native_ffi.extend(&linked);
        Ok(())
    }

    pub(super) fn native_c_call(
        &mut self,
        binding: Local,
        spec: &ForeignCallSpec,
        args: &[Local],
    ) -> Result<(), Error> {
        self.stage(args.iter().copied())?;
        let staged_args = mem::take(&mut self.scratch);
        exec_ffi_call_staged(
            &mut RefFfiHost {
                machine: self,
                binding: Some(binding),
            },
            spec,
            staged_args,
        )
    }

    fn run_native_callback(
        &mut self,
        req_id: u64,
        min_frames: usize,
    ) -> Result<Result<Value, CauseToken>, Error> {
        loop {
            if let Some((done_id, _)) = self.foreign.sync_cb_result.as_ref()
                && *done_id == req_id
            {
                let (_, res) = self.foreign.sync_cb_result.take().expect("native cb result");
                return Ok(res);
            }
            if self.drain_pending_transitions()? {
                continue;
            }
            self.poll_external_interrupt()?;
            if self.failure.is_some() && !self.failure_elected {
                self.prepare_failure()?;
            }
            self.drain_dropped_continuations();
            if self.check_sandbox_pre_step()? {
                continue;
            }
            if self.fuel == 0 {
                if let Some(abort) = self.sandbox.abort.take() {
                    return Err(abort.into_error());
                }
                if self.sandbox.fuel_limited {
                    self.begin_sandbox_unwind(SandboxAbort::Limit(LimitKind::Fuel))?;
                    continue;
                }
                return Err(Error::OutOfFuel);
            }
            self.fuel -= 1;
            if self.discard.is_some() {
                let res = self.discard_step();
                self.handle_sandbox_step_result(res)?;
            } else if let Some(id) = self.ready.take() {
                let res = self.invoke_step(id);
                self.handle_sandbox_step_result(res)?;
            } else if self.failure.is_some() && self.frames.len() > min_frames {
                self.unwind()?;
            } else if self.frames.len() > min_frames {
                let res = self.step();
                self.handle_sandbox_step_result(res)?;
            } else if let Some(abort) = self.sandbox.abort.take() {
                return Err(abort.into_error());
            } else if let Some(cause) = self.failure.take() {
                self.failure_elected = false;
                return Ok(Err(cause));
            } else {
                return Err(Error::NativeFfi(
                    "native C callback returned without reaching callback boundary".into(),
                ));
            }
        }
    }
}

#[cfg(not(target_arch = "wasm32"))]
impl CallbackInvoker for Machine<'_, '_> {
    fn heap_mut(&mut self) -> &mut Heap {
        self.heap
    }

    fn invoke_callback(&mut self, closure: &Value, args: Vec<Value>) -> CallbackOutcome {
        let req_id = NEXT_NATIVE_CB_ID.fetch_add(1, Ordering::Relaxed);
        let mut host = RefFfiHost {
            machine: self,
            binding: None,
        };
        invoke_callback_shared(&mut host, closure, args, req_id)
    }
}
