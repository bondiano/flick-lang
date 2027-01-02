//! Engine adapters for `flick-vm-kernel` manual scope ownership, arenas, and refs.

use std::mem;

use flick_core::ir::memory::{ArenaIntrinsic, LayerIntrinsic};
use flick_vm_core::Error;
use flick_vm_core::flat::{FlatId, FlatVal, OBJ_CELL};
use flick_vm_kernel::arena_blocks::arena_op;
use flick_vm_kernel::arenas::{
    apply_modify_pair, arena_alloc, arena_get, arena_make, ref_get, ref_make, ref_same, ref_set,
};
use flick_vm_kernel::kernel_heap::KernelHeap;
use flick_vm_kernel::kernel_heap_rt::KernelRuntimeHeap;
use flick_vm_kernel::manual_scope::unpack_captured_env;
use flick_vm_kernel::value::KernelValue;

use super::machine::{ColdEnd, End, Machine, OwnerEvidence, OwnerState, ScopeOutcome};

impl Machine<'_, '_> {
    #[expect(
        clippy::cast_possible_truncation,
        reason = "FlatHeap identities fit target pointer width"
    )]
    pub(super) fn manual_scope_intrinsic(
        &mut self,
        op: LayerIntrinsic,
        dst: usize,
    ) -> Result<(), Error> {
        match op {
            LayerIntrinsic::OwnerNew => {
                self.release_operands()?;
                let id = self.owners.len();
                self.owners.push(OwnerState::default());
                let handle = self.heap.pack_owner(self.execution, id);
                self.store_value(dst, handle)
            }
            LayerIntrinsic::OwnerRun => {
                let task = self.scratch.pop().expect("owner_run task");
                let owner_val = self.scratch.pop().expect("owner_run owner");
                let owner = match self.owner_index(&owner_val) {
                    Ok(o) => o,
                    Err(err) => {
                        self.heap.drop_values(vec![owner_val, task])?;
                        return Err(err);
                    }
                };
                self.heap.drop_val(owner_val)?;
                let previous = self.current_owner;
                let evidence = self.current_evidence;
                self.current_owner = owner;
                self.current_evidence = Some(OwnerEvidence {
                    heap: self.heap.identity() as usize,
                    execution: self.execution,
                    index: owner,
                });
                self.await_task_reg(
                    task,
                    End::cold(ColdEnd::RestoreOwnerEvidence {
                        previous,
                        evidence,
                        dst,
                    }),
                )
            }
            LayerIntrinsic::OwnerClose => self.exec_owner_close(dst),
            LayerIntrinsic::EnvCapture => {
                self.release_operands()?;
                let services = self.snapshot_active_services()?;
                let refs = match self.snapshot_fiber_refs() {
                    Ok(r) => r,
                    Err(err) => {
                        self.heap.drop_values(services)?;
                        return Err(err);
                    }
                };
                let env_val = self.heap.k_alloc_captured_env(services, refs);
                self.store_value(dst, env_val)
            }
            LayerIntrinsic::EnvRun => self.exec_env_run(dst),
            _ => unreachable!("non-manual-scope intrinsic"),
        }
    }

    fn exec_owner_close(&mut self, dst: usize) -> Result<(), Error> {
        let opt_cause = self.scratch.pop().expect("owner_close opt cause");
        let owner_val = self.scratch.pop().expect("owner_close owner");
        let owner = match self.owner_index(&owner_val) {
            Ok(o) => o,
            Err(err) => {
                self.heap.drop_values(vec![owner_val, opt_cause])?;
                return Err(err);
            }
        };
        self.heap.drop_val(owner_val)?;
        let exit_override = match self.heap.k_extract_opt(opt_cause)? {
            Some(cval) => match self.heap.k_val_to_cause(cval) {
                Ok(c) => Some(c),
                Err(err) => {
                    self.heap.drop_val(cval)?;
                    return Err(err);
                }
            },
            None => None,
        };
        if self.owners[owner].is_closing_or_closed() {
            if let Some(c) = exit_override {
                self.heap.drop_cause(c)?;
            }
            return self.store_reg(dst, FlatVal::UNIT);
        }
        let previous = self.current_owner;
        self.begin_close_scope_with_override(
            owner,
            previous,
            ScopeOutcome::Normal {
                binding: Some(dst),
                value: FlatVal::UNIT,
            },
            exit_override,
            false,
        )
    }

    fn exec_env_run(&mut self, dst: usize) -> Result<(), Error> {
        let task = self.scratch.pop().expect("env_run task");
        let env_val = self.scratch.pop().expect("env_run env");
        let env = unpack_captured_env(self.heap, env_val, task)?;
        let services = env.services;
        let task = env.task;
        let previous = mem::replace(&mut self.fiber_refs, env.refs);
        let inner = End::cold(ColdEnd::RestoreEnvRefs { previous, dst });
        let end = if services.is_empty() {
            inner
        } else {
            self.bump_handler_epoch();
            End::cold(ColdEnd::WithServices {
                services,
                next: Box::new(inner),
            })
        };
        self.await_task_reg(task, end)
    }

    pub(super) fn exec_task(
        &mut self,
        dst: usize,
        code: usize,
        captures: &[usize],
    ) -> Result<(), Error> {
        self.stage_slots(captures)?;
        self.heap.admit_ordinary_slice(&self.scratch)?;
        let captures_owned = mem::take(&mut self.scratch);
        let val = self
            .heap
            .alloc_task(self.execution, self.image.ir_codes[code], captures_owned);
        self.store_raw(dst, val);
        Ok(())
    }

    pub(super) fn exec_within(
        &mut self,
        dst: usize,
        owner_slot: usize,
        code: usize,
        args: &[usize],
    ) -> Result<(), Error> {
        let owner_val = self.take_value(owner_slot)?;
        self.scratch.push(owner_val);
        let selected = self.owner_index(&self.scratch[0])?;
        self.scratch.pop();
        let mut vals = Vec::with_capacity(args.len());
        for &slot in args {
            vals.push(self.take_reg(slot)?);
        }
        let previous = self.current_owner;
        self.current_owner = selected;
        self.push_call(code, vals, End::RestoreOwner { previous, dst })
    }

    #[expect(
        clippy::cast_possible_truncation,
        reason = "FlatHeap identities fit target pointer width"
    )]
    pub(super) fn exec_with_owner_evidence(
        &mut self,
        dst: usize,
        owner_slot: usize,
        code: usize,
        args: &[usize],
    ) -> Result<(), Error> {
        let owner_val = self.take_value(owner_slot)?;
        self.scratch.push(owner_val);
        let candidate = if owner_val.is_unit() {
            None
        } else {
            let (execution, index) = self.heap.verify_owner(owner_val)?;
            Some(OwnerEvidence {
                heap: self.heap.identity() as usize,
                execution,
                index,
            })
        };
        self.scratch.pop();
        let mut vals = Vec::with_capacity(args.len());
        for &slot in args {
            vals.push(self.take_reg(slot)?);
        }
        self.current_evidence = candidate;
        self.push_call(code, vals, End::Store(dst))
    }

    pub(super) fn host_ref_pins(&self) -> Vec<FlatVal> {
        self.host_cold_reverse
            .values()
            .filter_map(|&(kind, v)| (kind == OBJ_CELL).then_some(v))
            .collect()
    }

    /// Frees the cells only cycles keep, if enough were made since the last time.
    pub(super) fn collect_refs(&mut self) -> Result<(), Error> {
        let count = self.cells.len() - self.shared_cells;
        let limit = self.heap.byte_limit();
        if self
            .heap
            .ref_schedule
            .due(count, self.heap.live_bytes(), limit)
        {
            let pins = self.host_ref_pins();
            let dead = self
                .heap
                .unreachable_refs(&self.cells[self.shared_cells..], &pins);
            self.heap.release_refs(&mut self.cells, &dead)?;
            self.heap.ref_schedule.scanned(
                self.cells.len() - self.shared_cells,
                self.heap.live_bytes(),
                limit,
            );
        }
        Ok(())
    }

    pub(super) fn exec_ref_make(&mut self, dst: usize, src: usize) -> Result<(), Error> {
        self.collect_refs()?;
        self.stage_slots(&[src])?;
        let contents = self.scratch.pop().expect("cell initial contents");
        let handle = ref_make(self.heap, self.execution, &mut self.cells, contents);
        self.store_value(dst, handle)
    }

    pub(super) fn exec_ref_get(&mut self, dst: usize, cell: usize) -> Result<(), Error> {
        self.stage_slots(&[cell])?;
        let val = ref_get(self.heap, self.execution, &self.scratch[0])?;
        self.finish_primitive(dst, val)
    }

    pub(super) fn exec_ref_set(
        &mut self,
        dst: usize,
        cell: usize,
        value: usize,
    ) -> Result<(), Error> {
        self.stage_slots(&[cell, value])?;
        let replacement = self.scratch.pop().expect("replacement contents");
        let old = ref_set(self.heap, self.execution, &self.scratch[0], replacement)?;
        self.scratch.push(old);
        self.finish_primitive(dst, FlatVal::UNIT)
    }

    pub(super) fn exec_ref_same(
        &mut self,
        dst: usize,
        left: usize,
        right: usize,
    ) -> Result<(), Error> {
        self.stage_slots(&[left, right])?;
        let same = ref_same(
            self.heap,
            self.execution,
            &self.scratch[0],
            &self.scratch[1],
        )?;
        self.finish_primitive(dst, FlatVal::from_bool(same))
    }

    pub(super) fn exec_ref_modify(
        &mut self,
        dst: usize,
        cell_slot: usize,
        func_slot: usize,
    ) -> Result<(), Error> {
        let cell_val = self.take_value(cell_slot)?;
        let func = self.take_reg(func_slot)?;
        let Some(cell_id) = FlatId::from_ptr_val(cell_val) else {
            let mut roots = vec![cell_val];
            KernelValue::push_roots(func, &mut roots);
            self.heap.drop_values(roots)?;
            return Err(Error::ExpectedCell);
        };
        let old = match self.heap.k_cell_read(self.execution, &cell_val) {
            Ok(v) => v,
            Err(err) => {
                self.heap.drop_val(cell_val)?;
                self.drop_reg(func)?;
                return Err(err);
            }
        };
        if let Err(err) = self.apply_reg(
            func,
            old,
            End::cold(ColdEnd::Modify {
                cell_id,
                cell_val,
                dst,
            }),
            false,
        ) {
            let _ = self.heap.drop_val(cell_val);
            return Err(err);
        }
        Ok(())
    }

    pub(super) fn complete_modify(
        &mut self,
        cell_id: FlatId,
        cell_val: FlatVal,
        dst: usize,
    ) -> Result<(), Error> {
        let returned = self.pending.take().expect("callback outcome");
        let result = match apply_modify_pair(self.heap, self.execution, cell_id, returned) {
            Ok(res) => {
                self.heap.drop_val(cell_val)?;
                res
            }
            Err(err) => {
                let _ = self.heap.drop_val(cell_val);
                return Err(err);
            }
        };
        self.pending = Some(result);
        self.release_operands()?;
        let result = self.pending.take().expect("modify result");
        self.store_reg(dst, result)
    }

    pub(super) fn exec_arena_make(&mut self, dst: usize, unit: usize) -> Result<(), Error> {
        self.stage_slots(&[unit])?;
        let handle = match arena_make(
            self.heap,
            self.execution,
            &mut self.owners,
            self.current_owner,
        ) {
            Ok(v) => v,
            Err(defect) => return self.raise_defect(defect),
        };
        self.finish_primitive(dst, handle)
    }

    pub(super) fn exec_arena_block(
        &mut self,
        dst: usize,
        op: ArenaIntrinsic,
        args: &[usize],
    ) -> Result<(), Error> {
        self.stage_slots(args)?;
        let value = match arena_op(
            self.heap,
            self.execution,
            &mut self.owners,
            self.current_owner,
            &mut self.cells,
            op,
            &mut self.scratch,
        ) {
            Ok(v) => v,
            Err(Ok(defect)) => return self.raise_defect(defect),
            Err(Err(err)) => return Err(err),
        };
        self.finish_primitive(dst, value)
    }

    pub(super) fn exec_arena_alloc(
        &mut self,
        dst: usize,
        arena: usize,
        contents: usize,
    ) -> Result<(), Error> {
        self.stage_slots(&[arena, contents])?;
        let contents_val = self.scratch.pop().expect("arena cell contents");
        let view = match arena_alloc(self.heap, self.execution, &self.scratch[0], contents_val) {
            Ok(v) => v,
            Err(Ok(defect)) => return self.raise_defect(defect),
            Err(Err(err)) => return Err(err),
        };
        self.finish_primitive(dst, view)
    }

    pub(super) fn exec_arena_get(&mut self, dst: usize, view_slot: usize) -> Result<(), Error> {
        self.stage_slots(&[view_slot])?;
        let val = match arena_get(self.heap, self.execution, &self.scratch[0]) {
            Ok(v) => v,
            Err(Ok(defect)) => return self.raise_defect(defect),
            Err(Err(err)) => return Err(err),
        };
        self.finish_primitive(dst, val)
    }
}
