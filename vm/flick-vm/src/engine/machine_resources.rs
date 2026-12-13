//! `AcquireRelease`, `Bracket`, `Uninterruptible`, `EffectExit`, `EffectCatchDefect`,
//! and scope/resource end delivery for the Engine.

use flick_core::ir::Lit;

use crate::reference::{Data, DefectSpec, Error, ExitData};
use crate::stdlib::{FuelCounter, primitives};

use super::machine::{ColdEnd, End, Machine, RegVal};
use super::machine_scopes::{BracketOutcome, Finalizer, ScopeOutcome};

impl Machine<'_, '_> {
    pub(super) fn exec_acquire_release(
        &mut self,
        dst: usize,
        acquire_slot: usize,
        release_slot: usize,
    ) -> Result<(), Error> {
        let acquire = self.take_reg(acquire_slot)?;
        let release = self.take_reg(release_slot)?;
        let owner = self.current_owner;
        if self.owners[owner].is_finalizing_or_closed() {
            let mut roots = Vec::new();
            Self::reg_into_roots(acquire, &mut roots);
            Self::reg_into_roots(release, &mut roots);
            self.heap.drop_values(roots)?;
            return self.raise_defect(DefectSpec::arena_owner_closed());
        }
        let saved_mask = self.mask_depth;
        self.mask_depth += 1;
        self.await_task_reg(
            acquire,
            End::cold(ColdEnd::RestoreMask {
                saved_mask,
                check_on_exit: true,
                next: Box::new(End::cold(ColdEnd::AcquireRegister {
                    owner,
                    release,
                    dst,
                })),
            }),
        )
    }

    pub(super) fn exec_bracket(
        &mut self,
        dst: usize,
        acquire_slot: usize,
        use_slot: usize,
        release_slot: usize,
    ) -> Result<(), Error> {
        let acquire = self.take_reg(acquire_slot)?;
        let use_fn = self.take_reg(use_slot)?;
        let release_fn = self.take_reg(release_slot)?;
        let saved_mask = self.mask_depth;
        self.mask_depth += 1;
        self.await_task_reg(
            acquire,
            End::cold(ColdEnd::RestoreMask {
                saved_mask,
                check_on_exit: true,
                next: Box::new(End::cold(ColdEnd::BracketUse {
                    use_fn,
                    release_fn,
                    dst,
                })),
            }),
        )
    }

    pub(super) fn exec_uninterruptible(
        &mut self,
        dst: usize,
        task_slot: usize,
    ) -> Result<(), Error> {
        let task = self.take_reg(task_slot)?;
        let saved_mask = self.mask_depth;
        self.mask_depth += 1;
        self.await_task_reg(
            task,
            End::cold(ColdEnd::RestoreMask {
                saved_mask,
                check_on_exit: true,
                next: Box::new(End::Store(dst)),
            }),
        )
    }

    pub(super) fn exec_effect_exit(&mut self, dst: usize, task_slot: usize) -> Result<(), Error> {
        let task = self.take_reg(task_slot)?;
        self.await_task_reg(task, End::CaptureExit { dst })
    }

    pub(super) fn exec_effect_catch_defect(
        &mut self,
        dst: usize,
        handler_slot: usize,
        task_slot: usize,
    ) -> Result<(), Error> {
        let handler = self.take_reg(handler_slot)?;
        let task = self.take_reg(task_slot)?;
        self.pending_handler = Some(handler);
        self.await_task_reg(task, End::Store(dst))?;
        if let Some(h) = self.pending_handler.take() {
            if let Some(frame) = self.frames.last_mut()
                && matches!(frame.end, End::Store(d) if d == dst)
            {
                frame.end = End::cold(ColdEnd::CatchDefect { handler: h, dst });
            } else {
                self.drop_reg(h)?;
            }
        }
        Ok(())
    }

    pub(super) fn skip_interrupted_handler(&mut self) -> Result<bool, Error> {
        if self.sandbox.abort.is_some() {
            return Ok(true);
        }
        let Some(by) = self.attn.interrupt_requested() else {
            return Ok(false);
        };
        if self.mask_depth > 0 {
            return Ok(false);
        }
        let prev = self.attn.take_failure();
        let fid = usize::try_from(by).ok();
        let res = primitives::strip_fail_and_add_interrupt(
            self.heap,
            prev.as_ref(),
            fid,
            &mut FuelCounter(&mut self.fuel),
        );
        if let Some(p) = prev {
            self.heap.drop_cause(p)?;
        }
        self.attn.set_failure(res?);
        self.failure_elected = true;
        Ok(true)
    }

    pub(super) fn finish_masked_cleanup_ok(
        &mut self,
        outcome: BracketOutcome,
        saved_mask: usize,
        dst: usize,
    ) -> Result<(), Error> {
        self.mask_depth = saved_mask;
        match outcome {
            BracketOutcome::Success(val) => match self.check_active_interrupt() {
                Ok(true) => self.drop_reg(val),
                Ok(false) => self.store_reg(dst, val),
                Err(err) => {
                    self.drop_reg(val)?;
                    Err(err)
                }
            },
            BracketOutcome::Failure(cause) => {
                self.attn.set_failure(cause);
                self.failure_elected = true;
                Ok(())
            }
        }
    }

    pub(super) fn finish_masked_cleanup_err(
        &mut self,
        outcome: BracketOutcome,
        saved_mask: usize,
    ) -> Result<(), Error> {
        self.mask_depth = saved_mask;
        match outcome {
            BracketOutcome::Success(val) => {
                self.drop_reg(val)?;
                self.failure_elected = false;
                Ok(())
            }
            BracketOutcome::Failure(orig) => {
                let joined = if let Some(secondary) = self.attn.take_failure() {
                    let res = primitives::join_causes(
                        self.heap,
                        &orig,
                        &secondary,
                        &mut FuelCounter(&mut self.fuel),
                    );
                    self.heap.drop_cause(orig)?;
                    self.heap.drop_cause(secondary)?;
                    res?
                } else {
                    orig
                };
                self.attn.set_failure(joined);
                self.failure_elected = false;
                Ok(())
            }
        }
    }

    #[allow(clippy::too_many_lines)]
    pub(super) fn deliver_scope_end(&mut self, end: End) -> Result<(), Error> {
        match end {
            End::ClosingScope { state } => {
                let unit = self.pending.take().expect("finalizer return");
                self.drop_reg(unit)?;
                self.step_close_scope(state)
            }
            End::RestoreOwner { previous, dst } => {
                self.current_owner = previous;
                let value = self.pending.take().expect("selected-owner result");
                self.store_reg(dst, value)
            }
            End::GeneratorStep { gen_id, dst } => {
                let ignored = self.pending.take().expect("lazy generator return");
                self.drop_reg(ignored)?;
                if let Some(slot) = self.generators.get_mut(&gen_id) {
                    slot.run = super::machine_generators::GeneratorRun::Done;
                }
                let none = self.heap.construct("Prelude.Option.None", vec![])?;
                self.store_value(dst, none)
            }
            End::CaptureExit { dst } => {
                let reg = self.pending.take().expect("exit result");
                let value = self.materialize_reg(reg);
                let exit = self.heap.allocate(Data::Exit(ExitData::Success(value)));
                self.store_value(dst, exit)
            }
            End::LayerRun { provider, dst } => {
                let value = self.pending.take().expect("layer result");
                self.leave_provider_outcome(
                    provider,
                    ScopeOutcome::Normal {
                        dst: Some(dst),
                        value,
                    },
                )
            }
            End::DiscardFinalizer => {
                let ignored = self.pending.take().expect("discarded result");
                self.drop_reg(ignored)
            }
            End::Cold(cold) => self.deliver_scope_cold(*cold),
            other => self.deliver_async_end(other),
        }
    }

    #[allow(clippy::too_many_lines)]
    fn deliver_scope_cold(&mut self, cold: ColdEnd) -> Result<(), Error> {
        match cold {
            ColdEnd::CloseScope {
                owner,
                previous,
                dst,
            } => {
                let value = self.pending.take().expect("scope result");
                self.begin_close_scope(owner, previous, ScopeOutcome::Normal { dst, value }, None)
            }
            ColdEnd::Modify { cell, dst } => self.complete_modify(&cell, dst),
            ColdEnd::GenerateStrict { items, dst, .. } => {
                let ignored = self.pending.take().expect("strict generator return");
                self.drop_reg(ignored)?;
                let list = self.heap.construct("$list", items)?;
                self.store_value(dst, list)
            }
            ColdEnd::LazyComplete { lazy, dst } => self.complete_lazy_ok(&lazy, dst),
            ColdEnd::CatchDefect { handler, dst } => {
                self.pending_handler = Some(handler);
                let h = self.pending_handler.take().expect("unused defect handler");
                self.drop_reg(h)?;
                let val = self.pending.take().expect("catch_defect ok");
                self.store_reg(dst, val)
            }
            ColdEnd::AcquireRegister {
                owner,
                release,
                dst,
            } => {
                let reg = self.pending.take().expect("acquired resource");
                let value = self.materialize_reg(reg);
                let dup = match self.heap.dup(&value) {
                    Ok(dup) => dup,
                    Err(err) => {
                        let mut roots = vec![value];
                        Self::reg_into_roots(release, &mut roots);
                        self.heap.drop_values(roots)?;
                        return Err(err);
                    }
                };
                let services = self.snapshot_active_services()?;
                self.owners[owner].finalizers.push(Finalizer::Release {
                    value: dup,
                    release_fn: release,
                    services,
                });
                self.store_value(dst, value)
            }
            ColdEnd::BracketUse {
                use_fn,
                release_fn,
                dst,
            } => {
                let reg = self.pending.take().expect("bracket acquired resource");
                let resource = self.materialize_reg(reg);
                let saved = match self.heap.dup(&resource) {
                    Ok(dup) => dup,
                    Err(err) => {
                        let mut roots = vec![resource];
                        Self::reg_into_roots(use_fn, &mut roots);
                        Self::reg_into_roots(release_fn, &mut roots);
                        self.heap.drop_values(roots)?;
                        return Err(err);
                    }
                };
                self.apply_reg(
                    use_fn,
                    RegVal::from_value(resource),
                    End::cold(ColdEnd::BracketRelease {
                        resource: saved,
                        release_fn,
                        dst,
                    }),
                    false,
                )
            }
            ColdEnd::BracketRelease {
                resource,
                release_fn,
                dst,
            } => {
                let value = self.pending.take().expect("bracket use result");
                let saved_mask = self.mask_depth;
                self.mask_depth += 1;
                self.apply_reg(
                    release_fn,
                    RegVal::from_value(resource),
                    End::cold(ColdEnd::BracketFinish {
                        outcome: BracketOutcome::Success(value),
                        saved_mask,
                        dst,
                    }),
                    false,
                )
            }
            ColdEnd::BracketFinish {
                outcome,
                saved_mask,
                dst,
            } => {
                let ignored = self.pending.take().expect("bracket release result");
                self.drop_reg(ignored)?;
                self.finish_masked_cleanup_ok(outcome, saved_mask, dst)
            }
            other => self.deliver_async_end(End::cold(other)),
        }
    }

    pub(super) fn unwind_scope_end(&mut self, end: End) -> Result<(), Error> {
        match end {
            End::ClosingScope { state } => self.finalizer_failed(state),
            End::RestoreOwner { previous, .. } => {
                self.current_owner = previous;
                Ok(())
            }
            End::GeneratorStep { gen_id, .. } => {
                if let Some(slot) = self.generators.get_mut(&gen_id) {
                    slot.run = super::machine_generators::GeneratorRun::Done;
                }
                Ok(())
            }
            End::CaptureExit { dst } => {
                if self.skip_interrupted_handler()? {
                    return Ok(());
                }
                let cause = self.attn.take_failure().expect("captured exit failure");
                self.failure_elected = false;
                let exit = self
                    .heap
                    .allocate(Data::Exit(ExitData::Failure(cause.into_value())));
                self.store_value(dst, exit)
            }
            End::LayerRun { provider, .. } => {
                let cause = self.attn.take_failure().expect("provider failure cause");
                self.leave_provider_outcome(provider, ScopeOutcome::Failure(cause))
            }
            End::Cold(cold) => self.unwind_scope_cold(*cold),
            other => self.unwind_async_end(other),
        }
    }

    fn unwind_scope_cold(&mut self, cold: ColdEnd) -> Result<(), Error> {
        match cold {
            ColdEnd::CloseScope {
                owner, previous, ..
            } => {
                let cause = self.attn.take_failure().expect("scope failure cause");
                self.begin_close_scope(owner, previous, ScopeOutcome::Failure(cause), None)
            }
            ColdEnd::Modify { .. } => Ok(()),
            ColdEnd::GenerateStrict { items, .. } => self.heap.drop_values(items),
            ColdEnd::LazyComplete { lazy, .. } => self.unwind_lazy(&lazy),
            ColdEnd::CatchDefect { handler, dst } => {
                if self.skip_interrupted_handler()? {
                    return self.drop_reg(handler);
                }
                self.pending_handler = Some(handler);
                let defect_msg = self
                    .attn
                    .failure()
                    .map(|c| primitives::first_defect_message(self.heap, c.object_id()))
                    .transpose()?
                    .flatten();
                let handler = self.pending_handler.take().expect("defect handler");
                if let Some(msg) = defect_msg {
                    if let Some(cause) = self.attn.take_failure() {
                        self.heap.drop_cause(cause)?;
                    }
                    self.failure_elected = false;
                    let msg_val = self.heap.literal(&Lit::String(msg))?;
                    self.apply_reg(handler, RegVal::from_value(msg_val), End::Store(dst), false)
                } else {
                    self.drop_reg(handler)
                }
            }
            ColdEnd::AcquireRegister { release, .. } => self.drop_reg(release),
            ColdEnd::BracketUse {
                use_fn, release_fn, ..
            } => {
                let mut roots = Vec::new();
                Self::reg_into_roots(use_fn, &mut roots);
                Self::reg_into_roots(release_fn, &mut roots);
                self.heap.drop_values(roots)
            }
            ColdEnd::BracketRelease {
                resource,
                release_fn,
                dst,
            } => {
                let cause = self.attn.take_failure().expect("bracket body failure");
                let saved_mask = self.mask_depth;
                self.mask_depth += 1;
                self.apply_reg(
                    release_fn,
                    RegVal::from_value(resource),
                    End::cold(ColdEnd::BracketFinish {
                        outcome: BracketOutcome::Failure(cause),
                        saved_mask,
                        dst,
                    }),
                    false,
                )
            }
            ColdEnd::BracketFinish {
                outcome,
                saved_mask,
                ..
            } => self.finish_masked_cleanup_err(outcome, saved_mask),
            other => self.unwind_async_end(End::cold(other)),
        }
    }
}
