// Native C FFI call dispatch and synchronous `FuncRef` callback execution on Reference.

#[cfg(not(target_arch = "wasm32"))]
use std::sync::atomic::AtomicU64;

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
        self.check_foreign_call_capability(spec)?;
        self.stage(args.iter().copied())?;
        let staged_args = mem::take(&mut self.scratch);
        let linked = self.native_ffi.clone();
        let call_res = linked.call(spec, &staged_args, self);
        let drop_res = self.heap.drop_values(staged_args);
        let outcome = call_res?;
        drop_res?;
        match outcome {
            FfiCallOutcome::Value(val) => self.store(binding, val),
            FfiCallOutcome::Defect(spec) => self.raise_defect(spec),
            FfiCallOutcome::Raised(val) => {
                self.scratch.push(val);
                self.raise_ordinary()
            }
            FfiCallOutcome::Failed(cause) => {
                self.failure = Some(cause);
                self.failure_elected = self.sandbox.abort.is_some();
                Ok(())
            }
        }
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

    fn invoke_callback(
        &mut self,
        closure: &Value,
        args: Vec<Value>,
    ) -> CallbackOutcome {
        let callee = match self.heap.dup(closure) {
            Ok(c) => c,
            Err(err) => {
                let _ = self.heap.drop_values(args);
                return CallbackOutcome::Fault(err);
            }
        };
        if let Err(err) = self.check_stack_depth(1) {
            let _ = self.heap.drop_value(callee);
            let _ = self.heap.drop_values(args);
            return CallbackOutcome::Fault(err);
        }
        let mut arg_queue: VecDeque<Value> = args.into();
        let first_arg = arg_queue.pop_front().unwrap_or(Value::Unit);
        let saved_scratch = mem::take(&mut self.scratch);
        let saved_pending = self.pending.take();
        let saved_sync_cb = self.foreign.sync_cb_result.take();
        let min_frames = self.frames.len();
        let req_id = NEXT_NATIVE_CB_ID.fetch_add(1, Ordering::Relaxed);

        self.scratch.extend([callee, first_arg]);
        if let Err(err) = self.apply_fresh(Destination::HostSyncCallback {
            req_id,
            remaining_args: arg_queue,
        }) {
            let _ = self.release_operands();
            self.scratch = saved_scratch;
            self.pending = saved_pending;
            self.foreign.sync_cb_result = saved_sync_cb;
            return match StepFailure::classify(err) {
                StepFailure::Language(spec) => CallbackOutcome::Defect(spec),
                StepFailure::Evaluator(err) => CallbackOutcome::Fault(err),
            };
        }

        let run_res = self.run_native_callback(req_id, min_frames);
        let _ = self.release_operands();
        self.scratch = saved_scratch;
        self.pending = saved_pending;
        self.foreign.sync_cb_result = saved_sync_cb;

        match run_res {
            Ok(Ok(val)) => CallbackOutcome::Value(val),
            Ok(Err(cause)) => CallbackOutcome::Failed(cause),
            Err(err) => match StepFailure::classify(err) {
                StepFailure::Language(spec) => CallbackOutcome::Defect(spec),
                StepFailure::Evaluator(err) => CallbackOutcome::Fault(err),
            },
        }
    }
}
