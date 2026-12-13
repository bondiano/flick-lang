//! Cold host/control helpers and `Task`/`MaskedTask`/`CachedTask`/`ExitTask`
//! awaiting for the Engine.

use std::mem;

use flick_core::ir::memory::{self, HostServiceIntrinsic, Intrinsic};

use flick_vm_core::{CauseToken, Data, Error, ExitData, ObjectId, Reason, Value};
use flick_vm_stdlib::HostMode;
use flick_vm_stdlib::{self as stdlib, HostContext};

use super::machine::{ColdEnd, End, GlobalOrigin, Machine, RegVal};
use super::machine_coords::CachedEntry;

enum AwaitTaskKind {
    Code(memory::CodeId),
    Masked { target_mask: usize, task_rep: Value },
    CachedRun(usize),
    CachedInvalidate(usize),
    ExitOk(Value),
    ExitErr(Value),
}

impl Machine<'_, '_> {
    #[cold]
    #[inline(never)]
    pub(super) fn exec_echo(&mut self, dst: usize, args: &[usize]) -> Result<(), Error> {
        // `echo` writes to the program's stderr, so it gets the console
        // hooks a metered primitive does not.
        self.stage_slots(args)?;
        let mut hooks = HostContext::new(&mut self.fuel, self.host_mode, &mut self.stdout)
            .with_stderr(&mut self.stderr);
        if let Some(sink) = self.console_sink.as_deref_mut() {
            hooks = hooks.with_console_sink(sink);
        }
        if let Some(cb) = self.host_callbacks.as_deref_mut() {
            hooks = hooks.with_host_callbacks(cb);
        }
        let res = stdlib::eval_echo(self.heap, &self.scratch, &mut hooks)?;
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
        let mut hooks = HostContext::new(&mut self.fuel, self.host_mode, &mut self.stdout)
            .with_stderr(&mut self.stderr)
            .with_program_args(&self.program_args)
            .with_host_services(&mut self.host_services)
            .with_capabilities(self.sandbox.capabilities);
        if let Some(sink) = self.console_sink.as_deref_mut() {
            hooks = hooks.with_console_sink(sink);
        }
        if let Some(cb) = self.host_callbacks.as_deref_mut() {
            hooks = hooks.with_host_callbacks(cb);
        }
        if self.host_mode == HostMode::Deterministic || self.test_clock_mode {
            hooks = hooks.with_virtual_now_ns(self.virtual_now_ns);
        }
        if let Some(rng_id) = self.seeded_random
            && let Some(rng) = self.isaac_rngs.get_mut(&rng_id)
        {
            hooks = hooks.with_seeded_rng(rng);
        }
        let res = stdlib::eval_intrinsic(self.heap, kind, &self.scratch[0], &mut hooks)?;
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
        self.stage_slots(args)?;
        if op == HostServiceIntrinsic::HttpBind
            && !self.sandbox.bounds_work()
            && self.global_origin != GlobalOrigin::Warm
            && let (Some(handler), Some(respond), Some(hook)) = (
                self.scratch.get(1),
                self.scratch.get(2),
                crate::default_http_worker_hook(),
            )
        {
            hook.offer_http_callbacks(
                self.heap,
                self.image,
                handler,
                respond,
                &mut self.host_services,
            );
        }
        let mut hooks = HostContext::new(&mut self.fuel, self.host_mode, &mut self.stdout)
            .with_stderr(&mut self.stderr)
            .with_program_args(&self.program_args)
            .with_host_services(&mut self.host_services)
            .with_capabilities(self.sandbox.capabilities);
        hooks = hooks.with_wall_deadline(self.sandbox.wall_deadline.as_ref());
        if let Some(sink) = self.console_sink.as_deref_mut() {
            hooks = hooks.with_console_sink(sink);
        }
        if let Some(cb) = self.host_callbacks.as_deref_mut() {
            hooks = hooks.with_host_callbacks(cb);
        }
        if self.host_mode == HostMode::Deterministic || self.test_clock_mode {
            hooks = hooks.with_virtual_now_ns(self.virtual_now_ns);
        }
        if let Some(rng_id) = self.seeded_random
            && let Some(rng) = self.isaac_rngs.get_mut(&rng_id)
        {
            hooks = hooks.with_seeded_rng(rng);
        }
        let res = stdlib::eval_host_service(self.heap, op, &self.scratch, &mut hooks)?;
        self.finish_primitive(dst, res)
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
        self.apply_reg(body_reg, RegVal::Unit, End::Store(dst), false)?;
        let sel = self.pending_handler.take().expect("staged selector");
        self.frame_mut().end = End::cold(ColdEnd::Try { selector: sel, dst });
        Ok(())
    }

    #[cold]
    #[inline(never)]
    pub(super) fn exec_die(&mut self, src: usize) -> Result<(), Error> {
        self.stage_slots(&[src])?;
        let msg = self.scratch.pop().expect("die message");
        let cause = self.heap.cause(&[Reason::Die(&msg)], &mut self.fuel);
        self.heap.drop_value(msg)?;
        self.attn.set_failure(cause?);
        self.failure_elected = false;
        Ok(())
    }

    #[cold]
    #[inline(never)]
    pub(super) fn exec_failure_rethrow(&mut self, src: usize) -> Result<(), Error> {
        self.stage_slots(&[src])?;
        let val = self.scratch.pop().expect("rethrow cause");
        let token = CauseToken::from_cause_value(self.heap, val)?;
        self.attn.set_failure(token);
        self.failure_elected = true;
        Ok(())
    }

    fn classify_task(&self, obj_id: ObjectId) -> Result<AwaitTaskKind, Error> {
        match &self.heap.object(obj_id)?.data {
            Data::Task {
                execution, code, ..
            } => {
                if *execution != self.execution {
                    return Err(Error::ForeignTask);
                }
                Ok(AwaitTaskKind::Code(*code))
            }
            Data::MaskedTask { target_mask, task } => Ok(AwaitTaskKind::Masked {
                target_mask: *target_mask,
                task_rep: task.representation(),
            }),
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
            Data::ExitTask(ExitData::Success(v)) => Ok(AwaitTaskKind::ExitOk(v.representation())),
            Data::ExitTask(ExitData::Failure(c)) => Ok(AwaitTaskKind::ExitErr(c.representation())),
            _ => Err(Error::ExpectedTask),
        }
    }

    fn await_cached_run(&mut self, cell_id: usize, end: End) -> Result<(), Error> {
        let cached_rep = self.cached_cells.get(&cell_id).and_then(|cell| {
            if let CachedEntry::Ready { value, expires_ns } = &cell.entry
                && expires_ns.is_none_or(|exp| self.virtual_now_ns < exp)
            {
                Some(value.representation())
            } else {
                None
            }
        });
        if let Some(rep) = cached_rep {
            let val = self.heap.dup(&rep)?;
            self.pending = Some(RegVal::from_value(val));
            return self.deliver_end(end);
        }
        let task_rep = self.cached_cells[&cell_id].task.representation();
        let task = self.heap.dup(&task_rep)?;
        self.await_task_reg(
            RegVal::from_value(task),
            End::CachedComplete {
                cell_id,
                next: Box::new(end),
            },
        )
    }

    pub(super) fn await_task_reg(&mut self, task: RegVal, end: End) -> Result<(), Error> {
        if self.check_active_interrupt()? {
            self.drop_reg(task)?;
            return self.fail_end(end);
        }
        let kind = match &task {
            RegVal::Object(tok) => self.classify_task(tok.id()),
            _ => Err(Error::ExpectedTask),
        };
        let kind = match kind {
            Ok(k) => k,
            Err(err) => {
                let mut roots = Vec::new();
                Self::reg_into_roots(task, &mut roots);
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
                self.push_call(code, [task, RegVal::Unit], end)
            }
            AwaitTaskKind::Masked {
                target_mask,
                task_rep,
            } => {
                let inner_task = self.heap.dup(&task_rep)?;
                self.drop_reg(task)?;
                let saved_mask = self.mask_depth;
                self.mask_depth = target_mask;
                self.await_task_reg(
                    RegVal::from_value(inner_task),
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
                        self.heap.drop_value(value)?;
                    }
                }
                self.pending = Some(RegVal::Unit);
                self.deliver_end(end)
            }
            AwaitTaskKind::ExitOk(rep) => {
                let val = self.heap.dup(&rep)?;
                self.drop_reg(task)?;
                self.pending = Some(RegVal::from_value(val));
                self.deliver_end(end)
            }
            AwaitTaskKind::ExitErr(rep) => {
                let cval = self.heap.dup(&rep)?;
                self.drop_reg(task)?;
                let cause = CauseToken::from_cause_value(self.heap, cval)?;
                self.attn.set_failure(cause);
                self.failure_elected = true;
                self.fail_end(end)
            }
        }
    }
}
