//! Cold host/control helpers and `Task`/`MaskedTask`/`CachedTask`/`ExitTask`
//! awaiting for the Engine.

use std::mem;

use flick_core::ir::memory::{self, HostServiceIntrinsic, Intrinsic};

use flick_vm_core::flat::cold::{ColdObject, FlatExitData};
use flick_vm_core::flat::{
    FlatReason, FlatVal, MarshalInState, MarshalOutState, OBJ_COLD, export_value, import_value,
    word0_kind, word1_aux_id,
};
use flick_vm_core::{Data, Error, Heap, Value};
use flick_vm_kernel::value::KernelValue;
use flick_vm_stdlib::{self as stdlib, HostContext, HostMode, VmHooks};

use super::flat_persist_sync::remember_host_roots;
use super::machine::{CachedEntry, ColdEnd, End, GlobalOrigin, Machine};

enum AwaitTaskKind {
    Code(memory::CodeId),
    Masked {
        target_mask: usize,
        task_rep: FlatVal,
    },
    CachedRun(usize),
    CachedInvalidate(usize),
    ExitOk(FlatVal),
    ExitErr(FlatVal),
}

impl Machine<'_, '_> {
    #[expect(
        clippy::fn_params_excessive_bools,
        reason = "cold boundary flags mirror host-service options"
    )]
    pub(super) fn eval_cold_args_to_val(
        &mut self,
        f: impl FnOnce(&mut Heap, &[Value], &mut dyn VmHooks) -> Result<Value, Error>,
        offer_http: bool,
        with_deadline: bool,
        with_rng: bool,
        full_env: bool,
    ) -> Result<FlatVal, Error> {
        self.heap.set_execution(self.execution);
        let mut tmp_heap = if full_env { None } else { Some(Heap::new()) };
        let cold: &mut Heap = if full_env {
            self.host_cold_heap.get_or_insert_default()
        } else {
            tmp_heap.as_mut().expect("tmp cold heap")
        };
        let mut out_st = MarshalOutState::default();
        let mut cold_args = Vec::with_capacity(self.scratch.len());
        for &a in &self.scratch {
            cold_args.push(export_value(self.heap, cold, a, &mut out_st)?);
        }
        if full_env {
            remember_host_roots(
                self.heap,
                &mut out_st,
                &mut self.host_cold_owned,
                &mut self.host_cold_reverse,
            );
        }
        if offer_http
            && !self.sandbox.bounds_work()
            && self.global_origin != GlobalOrigin::Warm
            && let (Some(handler), Some(respond), Some(hook)) = (
                cold_args.get(1),
                cold_args.get(2),
                crate::default_http_worker_hook(),
            )
        {
            hook.offer_http_callbacks(cold, self.image, handler, respond, &mut self.host_services);
        }
        let res = {
            let mut hooks = HostContext::new(&mut self.fuel, self.host_mode, &mut self.stdout)
                .with_stderr(&mut self.stderr);
            if full_env {
                hooks = hooks
                    .with_program_args(&self.program_args)
                    .with_host_services(&mut self.host_services)
                    .with_capabilities(self.sandbox.capabilities);
            }
            if with_deadline {
                hooks = hooks.with_wall_deadline(self.sandbox.wall_deadline.as_ref());
            }
            if let Some(sink) = self.console_sink.as_deref_mut() {
                hooks = hooks.with_console_sink(sink);
            }
            if let Some(cb) = self.host_callbacks.as_deref_mut() {
                hooks = hooks.with_host_callbacks(cb);
            }
            if (with_deadline || with_rng)
                && (self.host_mode == HostMode::Deterministic || self.test_clock_mode)
            {
                hooks = hooks.with_virtual_now_ns(self.virtual_now_ns);
            }
            if with_rng
                && let Some(rng_id) = self.seeded_random
                && let Some(rng) = self.isaac_rngs.get_mut(&rng_id)
            {
                hooks = hooks.with_seeded_rng(rng);
            }
            f(cold, &cold_args, &mut hooks)
        };
        let _ = cold.drop_values(cold_args);
        if full_env {
            // The export memo holds borrowed handles until the call returns.
            // Keep only mirrors still reachable by a registered host callback.
            drop(out_st);
            let before = self.host_cold_owned.len();
            cold.collect_refs(&mut self.host_cold_owned)?;
            if self.host_cold_owned.len() != before {
                self.host_cold_reverse
                    .retain(|id, _| cold.object(*id).is_ok());
            }
        } else {
            let _ = out_st.drain_owned(cold);
        }
        let cold_out = match res {
            Ok(v) => v,
            Err(err) => {
                if let Some(tmp) = tmp_heap {
                    let _ = tmp.finish();
                }
                return Err(err);
            }
        };
        let mut in_st = MarshalInState::default();
        if full_env {
            for (&oid, &(kind, fv)) in &self.host_cold_reverse {
                if let Ok(ptr) = self.heap.check_ptr(fv)
                    && word0_kind(self.heap.word0(ptr)) == kind
                {
                    in_st.seen.insert(oid, fv);
                }
            }
        }
        let flat_res = import_value(cold, self.heap, &cold_out, &mut in_st);
        let _ = cold.drop_value(cold_out);
        if let Some(tmp) = tmp_heap {
            tmp.finish()?;
        }
        flat_res
    }

    #[cold]
    #[inline(never)]
    pub(super) fn exec_echo(&mut self, dst: usize, args: &[usize]) -> Result<(), Error> {
        self.stage_slots(args)?;
        let res = self.eval_cold_args_to_val(stdlib::eval_echo, false, false, false, false)?;
        self.finish_primitive(dst, res)
    }

    #[cold]
    #[inline(never)]
    pub(super) fn exec_host_intrinsic(
        &mut self,
        dst: usize,
        kind: Intrinsic,
        src: usize,
    ) -> Result<(), Error> {
        self.stage_slots(&[src])?;
        let res = self.eval_cold_args_to_val(
            |cold, cold_args, hooks| stdlib::eval_intrinsic(cold, kind, &cold_args[0], hooks),
            false,
            false,
            true,
            true,
        )?;
        self.finish_primitive(dst, res)
    }

    #[cold]
    #[inline(never)]
    pub(super) fn exec_host_service(
        &mut self,
        dst: usize,
        op: HostServiceIntrinsic,
        args: &[usize],
    ) -> Result<(), Error> {
        if matches!(
            op,
            HostServiceIntrinsic::HostWait | HostServiceIntrinsic::HostWaitReady
        ) {
            return self.exec_host_wait(dst, op, args);
        }
        self.stage_slots(args)?;
        let res = self.eval_cold_args_to_val(
            |cold, cold_args, hooks| stdlib::eval_host_service(cold, op, cold_args, hooks),
            op == HostServiceIntrinsic::HttpBind,
            true,
            true,
            true,
        )?;
        self.finish_primitive(dst, res)?;
        self.deliver_host_interrupt_after_host_call()
    }

    #[cold]
    #[inline(never)]
    pub(super) fn exec_function_boundary(
        &mut self,
        dst: usize,
        code: usize,
        args: &[usize],
    ) -> Result<(), Error> {
        let mut vals = Vec::with_capacity(args.len());
        for &slot in args {
            vals.push(self.take_reg(slot)?);
        }
        self.push_call(code, vals, End::FunctionBoundary { dst })
    }

    #[cold]
    #[inline(never)]
    pub(super) fn exec_try(
        &mut self,
        dst: usize,
        body: usize,
        selector: usize,
    ) -> Result<(), Error> {
        let body_reg = self.take_reg(body)?;
        let sel_reg = self.take_reg(selector)?;
        self.pending_handler = Some(sel_reg);
        self.apply_reg(body_reg, FlatVal::UNIT, End::Store(dst), false)?;
        let sel = self.pending_handler.take().expect("staged selector");
        self.frame_mut().end = End::cold(ColdEnd::Try { selector: sel, dst });
        Ok(())
    }

    #[cold]
    #[inline(never)]
    pub(super) fn exec_die(&mut self, src: usize) -> Result<(), Error> {
        self.stage_slots(&[src])?;
        let msg = self.scratch.pop().expect("die message");
        let cause = self.heap.cause(&[FlatReason::Die(msg)], &mut self.fuel);
        self.heap.drop_val(msg)?;
        self.attn.set_failure(cause?);
        self.failure_elected = false;
        Ok(())
    }

    #[cold]
    #[inline(never)]
    pub(super) fn exec_failure_rethrow(&mut self, src: usize) -> Result<(), Error> {
        self.stage_slots(&[src])?;
        let val = self.scratch.pop().expect("rethrow cause");
        let cause = match self.heap.cause_from_val(val) {
            Ok(c) => c,
            Err(err) => {
                self.heap.drop_val(val)?;
                return Err(err);
            }
        };
        self.attn.set_failure(cause);
        self.failure_elected = true;
        Ok(())
    }

    fn classify_task(&self, ptr: u32) -> Result<AwaitTaskKind, Error> {
        let w0 = self.heap.word0(ptr);
        let k = word0_kind(w0);
        let aux = word1_aux_id(self.heap.word1(ptr));
        if k != OBJ_COLD {
            return Err(Error::ExpectedTask);
        }
        match self.heap.cold_get(aux) {
            Some(ColdObject::Task {
                execution, code, ..
            }) => {
                if *execution != self.execution {
                    return Err(Error::ForeignTask);
                }
                Ok(AwaitTaskKind::Code(*code))
            }
            Some(ColdObject::MaskedTask { target_mask, task }) => Ok(AwaitTaskKind::Masked {
                target_mask: *target_mask,
                task_rep: *task,
            }),
            Some(ColdObject::ExitTask(FlatExitData::Success(v))) => Ok(AwaitTaskKind::ExitOk(*v)),
            Some(ColdObject::ExitTask(FlatExitData::Failure(c))) => Ok(AwaitTaskKind::ExitErr(*c)),
            Some(ColdObject::Leaf(leaf)) => match &**leaf {
                Data::CachedRunTask { execution, id } => {
                    if *execution != self.execution {
                        return Err(Error::ForeignTask);
                    }
                    Ok(AwaitTaskKind::CachedRun(*id))
                }
                Data::CachedInvalidateTask { execution, id } => {
                    if *execution != self.execution {
                        return Err(Error::ForeignTask);
                    }
                    Ok(AwaitTaskKind::CachedInvalidate(*id))
                }
                _ => Err(Error::ExpectedTask),
            },
            _ => Err(Error::ExpectedTask),
        }
    }

    fn await_cached_run(&mut self, cell_id: usize, end: End) -> Result<(), Error> {
        let cached_rep = self.cached_cells.get(&cell_id).and_then(|cell| {
            if let CachedEntry::Ready { value, expires_ns } = &cell.entry
                && expires_ns.is_none_or(|exp| self.virtual_now_ns < exp)
            {
                Some(*value)
            } else {
                None
            }
        });
        if let Some(rep) = cached_rep {
            let val = self.heap.dup(rep)?;
            self.pending = Some(val);
            return self.deliver_end(end);
        }
        let task_rep = self.cached_cells[&cell_id].task;
        let task = self.heap.dup(task_rep)?;
        self.await_task_reg(
            task,
            End::CachedComplete {
                cell_id,
                next: Box::new(end),
            },
        )
    }

    pub(super) fn await_task_reg(&mut self, task: FlatVal, end: End) -> Result<(), Error> {
        if self.check_active_interrupt()? {
            self.drop_reg(task)?;
            return self.fail_end(end);
        }
        let kind = if task.is_ptr() {
            self.heap
                .check_ptr(task)
                .map_err(|_| Error::ExpectedTask)
                .and_then(|ptr| self.classify_task(ptr))
        } else {
            Err(Error::ExpectedTask)
        };
        let kind = match kind {
            Ok(k) => k,
            Err(err) => {
                let mut roots = Vec::new();
                KernelValue::push_roots(task, &mut roots);
                self.drain_end_roots(end, &mut roots);
                self.heap.drop_values(roots)?;
                return Err(err);
            }
        };
        match kind {
            AwaitTaskKind::Code(ir_code) => {
                let code = *self
                    .image
                    .code_indices
                    .get(&ir_code)
                    .ok_or(Error::InvalidProgram(memory::Error::UnknownCode(ir_code)))?;
                self.push_call(code, [task, FlatVal::UNIT], end)
            }
            AwaitTaskKind::Masked {
                target_mask,
                task_rep,
            } => {
                let inner_task = self.heap.dup(task_rep)?;
                self.drop_reg(task)?;
                let saved_mask = self.mask_depth;
                self.mask_depth = target_mask;
                self.await_task_reg(
                    inner_task,
                    End::cold(ColdEnd::RestoreMask {
                        saved_mask,
                        check_on_exit: true,
                        next: Box::new(end),
                    }),
                )
            }
            AwaitTaskKind::CachedRun(cell_id) => {
                self.drop_reg(task)?;
                self.await_cached_run(cell_id, end)
            }
            AwaitTaskKind::CachedInvalidate(cell_id) => {
                self.drop_reg(task)?;
                if let Some(cell) = self.cached_cells.get_mut(&cell_id) {
                    let old = mem::replace(&mut cell.entry, CachedEntry::Empty);
                    if let CachedEntry::Ready { value, .. } = old {
                        self.heap.drop_val(value)?;
                    }
                }
                self.pending = Some(FlatVal::UNIT);
                self.deliver_end(end)
            }
            AwaitTaskKind::ExitOk(rep) => {
                let val = self.heap.dup(rep)?;
                self.drop_reg(task)?;
                self.pending = Some(val);
                self.deliver_end(end)
            }
            AwaitTaskKind::ExitErr(rep) => {
                let cval = self.heap.dup(rep)?;
                self.drop_reg(task)?;
                let cause = match self.heap.cause_from_val(cval) {
                    Ok(c) => c,
                    Err(err) => {
                        self.heap.drop_val(cval)?;
                        return Err(err);
                    }
                };
                self.attn.set_failure(cause);
                self.failure_elected = true;
                self.fail_end(end)
            }
        }
    }
}
