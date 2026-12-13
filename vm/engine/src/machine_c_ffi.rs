//! Native C FFI execution and synchronous `FuncRef` callback invocation on the Engine.

#[cfg(target_arch = "wasm32")]
use super::machine::Machine;
#[cfg(target_arch = "wasm32")]
use flick_vm_core::Error;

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
mod native {
    use std::collections::VecDeque;
    use std::mem;
    use std::sync::atomic::{AtomicU64, Ordering};

    use flick_vm_core::causes::StepFailure;
    use flick_vm_core::sandbox::{Capability, LimitKind, required_capability_for_foreign_call};
    use flick_vm_core::{CauseToken, Error, Heap, Value};
    use flick_vm_stdlib::ffi_abi::{
        CallbackInvoker, CallbackOutcome, FfiCallOutcome, FfiLinkError, link_specs_with,
    };
    use flick_vm_stdlib::foreign_bridge::default_host_runtime;

    use super::super::machine::{ColdEnd, End, Machine, RegVal};
    use super::super::machine_layers::{LayerBuildTarget, PendingProvideResult};
    use super::super::machine_sandbox::SandboxAbort;

    static NEXT_ENGINE_CB_ID: AtomicU64 = AtomicU64::new(1 << 61);

    impl Machine<'_, '_> {
        pub(crate) fn link_native_ffi(&mut self) -> Result<(), Error> {
            if self.image.native_calls.is_empty() {
                return Ok(());
            }
            if !self.sandbox.capabilities.contains(Capability::Ffi) {
                let spec = &self.image.native_calls[0];
                let binding = required_capability_for_foreign_call(spec)
                    .map_or_else(|| spec.name.clone(), |(_, binding)| binding);
                return Err(Error::CapabilityDenied {
                    capability: Capability::Ffi,
                    binding,
                });
            }
            if self.native_ffi.len() >= self.image.native_calls.len() {
                return Ok(());
            }
            let linked = link_specs_with(
                &self.image.native_calls,
                self.sandbox.capabilities,
                default_host_runtime().ffi_linker,
            )
            .map_err(FfiLinkError::into_vm_error)?;
            self.native_ffi.extend(&linked);
            Ok(())
        }

        pub(crate) fn exec_native_ffi(
            &mut self,
            dst: usize,
            call: usize,
            args: &[usize],
        ) -> Result<(), Error> {
            let spec = &self.image.native_calls[call];
            if let Some((capability, binding)) = required_capability_for_foreign_call(spec)
                && !self.sandbox.capabilities.contains(capability)
            {
                return Err(Error::CapabilityDenied {
                    capability,
                    binding,
                });
            }
            self.stage_slots(args)?;
            let staged_args = mem::take(&mut self.scratch);
            let linked = self.native_ffi.clone();
            let call_res = linked.call(spec, &staged_args, self);
            let drop_res = self.heap.drop_values(staged_args);
            let outcome = call_res?;
            drop_res?;
            match outcome {
                FfiCallOutcome::Value(val) => self.store_value(dst, val),
                FfiCallOutcome::Defect(spec) => self.raise_defect(spec),
                FfiCallOutcome::Raised(val) => {
                    self.scratch.push(val);
                    self.raise_ordinary()
                }
                FfiCallOutcome::Failed(cause) => {
                    self.attn.set_failure(cause);
                    self.failure_elected = self.sandbox.abort.is_some();
                    Ok(())
                }
            }
        }

        #[allow(clippy::too_many_lines)]
        fn run_native_callback(
            &mut self,
            req_id: u64,
            min_frames: usize,
        ) -> Result<Result<Value, CauseToken>, Error> {
            let image = self.image;
            loop {
                if let Some((done_id, _)) = self.native_cb_result.as_ref()
                    && *done_id == req_id
                {
                    let (_, res) = self.native_cb_result.take().expect("native cb result");
                    return Ok(res);
                }
                if let Some(owner) = self.attn.take_pending_resume_close() {
                    self.resume_owner_close(owner)?;
                    continue;
                }
                if let Some(res) = self.attn.take_pending_provide_result() {
                    match res {
                        PendingProvideResult::Ready(pid, ctx) => {
                            self.complete_dynamic_provide_ok(pid, ctx)?;
                        }
                        PendingProvideResult::Failed(pid, cause) => {
                            self.complete_dynamic_provide_err(pid, cause)?;
                        }
                    }
                    continue;
                }
                if let Some((layer, memo_id, sub_owner)) = self.attn.take_pending_layer_build() {
                    self.begin_build_layer(
                        layer,
                        memo_id,
                        sub_owner,
                        false,
                        LayerBuildTarget::Top,
                    )?;
                    continue;
                }
                if self.attn.has_failure() && !self.failure_elected {
                    self.prepare_failure()?;
                }
                self.drain_dropped_continuations();
                if self.check_sandbox_pre_step()? {
                    continue;
                }
                if self.fuel == 0 {
                    if let Some(abort) = self.take_sandbox_abort() {
                        return Err(abort.into_error());
                    }
                    if self.sandbox.fuel_limited {
                        self.begin_sandbox_unwind(SandboxAbort::Limit(LimitKind::Fuel))?;
                        continue;
                    }
                    return Err(Error::OutOfFuel);
                }
                self.fuel -= 1;
                if self.attn.has_discard() {
                    let res = self.discard_step();
                    self.handle_sandbox_step_result(res)?;
                } else if let Some(id) = self.attn.take_ready() {
                    let res = self.invoke_step(id);
                    self.handle_sandbox_step_result(res)?;
                } else if self.attn.has_failure() && self.frames.len() > min_frames {
                    let res = self.unwind_frame();
                    self.handle_sandbox_step_result(res)?;
                } else if self.frames.len() > min_frames {
                    let (code, pc) = {
                        let frame = self.frames.last_mut().expect("running callback frame");
                        let at = frame.pc;
                        frame.pc += 1;
                        (frame.code, at)
                    };
                    let instr = &image.functions[code].instructions[pc];
                    if let Some(t2) = self.native.as_mut() {
                        t2.counters.instructions_dispatched += 1;
                    }
                    let step_res = match self.step_at(code, pc, instr) {
                        Ok(()) => Ok(()),
                        Err(error) => match StepFailure::classify(error) {
                            StepFailure::Language(spec) => {
                                let span = image
                                    .span(code, pc)
                                    .or_else(|| self.last_defect_span.take());
                                self.last_defect_span = None;
                                self.raise_defect(spec.with_span(span))
                            }
                            StepFailure::Evaluator(err) => Err(err),
                        },
                    };
                    self.handle_sandbox_step_result(step_res)?;
                } else if let Some(abort) = self.take_sandbox_abort() {
                    return Err(abort.into_error());
                } else if let Some(cause) = self.attn.take_failure() {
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

    impl CallbackInvoker for Machine<'_, '_> {
        fn heap_mut(&mut self) -> &mut Heap {
            self.heap
        }

        fn invoke_callback(&mut self, closure: &Value, args: Vec<Value>) -> CallbackOutcome {
            let callee_val = match self.heap.dup(closure) {
                Ok(c) => c,
                Err(err) => {
                    let _ = self.heap.drop_values(args);
                    return CallbackOutcome::Fault(err);
                }
            };
            let mut arg_queue: VecDeque<Value> = args.into();
            let first_arg = arg_queue.pop_front().unwrap_or(Value::Unit);
            let saved_scratch = mem::take(&mut self.scratch);
            let saved_pending = self.pending.take();
            let saved_cb = self.native_cb_result.take();
            let min_frames = self.frames.len();
            let req_id = NEXT_ENGINE_CB_ID.fetch_add(1, Ordering::Relaxed);

            if let Err(err) = self.apply_reg(
                RegVal::from_value(callee_val),
                RegVal::from_value(first_arg),
                End::cold(ColdEnd::NativeCallback {
                    req_id,
                    remaining_args: arg_queue,
                }),
                false,
            ) {
                let _ = self.release_operands();
                self.scratch = saved_scratch;
                self.pending = saved_pending;
                self.native_cb_result = saved_cb;
                return match StepFailure::classify(err) {
                    StepFailure::Language(spec) => CallbackOutcome::Defect(spec),
                    StepFailure::Evaluator(err) => CallbackOutcome::Fault(err),
                };
            }

            let run_res = self.run_native_callback(req_id, min_frames);
            let _ = self.release_operands();
            self.scratch = saved_scratch;
            self.pending = saved_pending;
            self.native_cb_result = saved_cb;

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
}
