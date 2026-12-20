//! Engine dispatch adapter for `Intrinsic::ListSortBy`, driving
//! [`flick_vm_stdlib::FlatListSortState`] on the Engine frame stack.

use std::cmp::Ordering;

use flick_vm_core::Error;
use flick_vm_core::flat::{FlatVal, TAG_ORDERING_EQ, TAG_ORDERING_GT, TAG_ORDERING_LT, TagId};
use flick_vm_kernel::value::KernelValue;
use flick_vm_stdlib::{
    self as stdlib, FlatDirectSortStep, FlatListSortState, FlatListSortStep, FuelCounter,
};

use super::machine::{End, Machine, RegVal};
use super::machine_fast_loop::{BudgetSync, FastExit};
use super::opcode::MAX_TAIL_ARGS;

impl Machine<'_, '_> {
    pub(super) fn exec_list_sort_by(
        &mut self,
        dst: usize,
        cmp: usize,
        list: usize,
    ) -> Result<(), Error> {
        let cmp = self.take_value(cmp)?;
        let list = match self.take_value(list) {
            Ok(val) => val,
            Err(err) => {
                let _ = self.heap.drop_val(cmp);
                return Err(err);
            }
        };
        let step =
            stdlib::start_sort_by_on(self.heap, cmp, list, &mut FuelCounter(&mut self.fuel))?;
        self.drive_list_sort_step(step, dst)
    }

    pub(super) fn complete_list_sort_step(
        &mut self,
        mut state: Box<FlatListSortState>,
        dst: usize,
    ) -> Result<(), Error> {
        let returned = self.pending.take().expect("list sort callback return");
        if let Some((direct_code, has_captures)) = state.binary_direct() {
            match state.resume_direct_in_place(
                self.heap,
                returned,
                &mut FuelCounter(&mut self.fuel),
            )? {
                FlatDirectSortStep::Return(value) => self.store_value(dst, value),
                FlatDirectSortStep::Compare { lhs, rhs } => {
                    self.push_binary_sort_call(direct_code, has_captures, lhs, rhs, state, dst)
                }
            }
        } else {
            let step = stdlib::resume_sort_by_on(
                *state,
                self.heap,
                returned,
                &mut FuelCounter(&mut self.fuel),
            )?;
            self.drive_list_sort_step(step, dst)
        }
    }

    /// Completes an `End::ListSort` return directly inside `run_fast_batch`, reusing
    /// the frame and `Box<FlatListSortState>` in place for captureless binary comparators.
    pub(super) fn finish_fast_list_sort_return(
        &mut self,
        reg: RegVal,
        code: usize,
        pc: usize,
        base: usize,
        sync: &mut BudgetSync,
        attn_mask: u32,
    ) -> Option<FastExit> {
        if let Err(error) = self.admit_fast_return(reg) {
            self.pending = Some(reg);
            self.flush_budget(sync);
            self.frames.last_mut().expect("running frame").pc = pc + 1;
            return Some(FastExit::StepError { code, pc, error });
        }
        let has_leftover = self.registers[base..].iter().any(FlatVal::needs_heap_drop);
        let reg = if has_leftover {
            self.pending = Some(reg);
            let mut leftover = Vec::new();
            for r in self.registers.drain(base..) {
                KernelValue::push_roots(r, &mut leftover);
            }
            if let Err(error) = self.heap.drop_values(leftover) {
                self.flush_budget(sync);
                self.frames.last_mut().expect("running frame").pc = pc + 1;
                return Some(FastExit::StepError { code, pc, error });
            }
            self.pending.take().expect("staged list sort return")
        } else {
            self.registers[base..].fill_with(|| FlatVal::UNINIT);
            reg
        };

        let is_captureless_binary = matches!(
            &self.frames.last().expect("list sort frame").end,
            End::ListSort { state, .. } if matches!(state.binary_direct(), Some((_, false)))
        );
        if is_captureless_binary {
            return self.finish_fast_captureless_sort_return(reg, code, pc, base, sync, attn_mask);
        }

        if !has_leftover {
            self.registers.truncate(base);
        }
        let popped = self.frames.pop().expect("list sort frame");
        let End::ListSort { state, dst } = popped.end else {
            unreachable!("verified End::ListSort");
        };
        let caller = self.frames.last().expect("caller frame");
        self.current_evidence = caller.evidence;
        self.pending = Some(reg);
        self.flush_budget(sync);
        if let Err(error) = self.complete_list_sort_step(state, dst) {
            return Some(FastExit::StepError { code, pc, error });
        }
        if (self.attn.mask() & attn_mask) != 0 {
            return Some(FastExit::Continue);
        }
        let next_budget = self.fast_batch_budget(sync.remaining_max);
        sync.reset(next_budget);
        if next_budget == 0 {
            return Some(FastExit::Continue);
        }
        None
    }

    #[inline]
    fn fast_scalar_compare(&self, left: FlatVal, right: FlatVal) -> Option<Ordering> {
        if let (Some(a), Some(b)) = (left.as_int(), right.as_int()) {
            Some(a.cmp(&b))
        } else if let (Some(a), Some(b)) = (left.as_unboxed_float(), right.as_unboxed_float()) {
            if a.is_nan() || b.is_nan() {
                Some(a.is_nan().cmp(&b.is_nan()))
            } else {
                a.partial_cmp(&b)
            }
        } else if let (Ok(a), Ok(b)) = (self.heap.as_int64(left), self.heap.as_int64(right)) {
            Some(a.cmp(&b))
        } else {
            None
        }
    }

    #[inline]
    pub(super) fn try_fast_compare_ord_branch(
        &mut self,
        base: usize,
        left_slot: usize,
        right_slot: usize,
        targets: [usize; 3],
        sync: &mut BudgetSync,
    ) -> Option<Result<usize, Error>> {
        if left_slot == right_slot {
            return None;
        }
        let left = self.registers[base + left_slot];
        let right = self.registers[base + right_slot];
        let ord = self.fast_scalar_compare(left, right)?;
        if !self.consume_fast_fuel(sync, 1) {
            return Some(Err(Error::OutOfFuel));
        }
        self.registers[base + left_slot] = FlatVal::UNINIT;
        self.registers[base + right_slot] = FlatVal::UNINIT;
        if left.is_ptr()
            && let Err(err) = self.heap.drop_val(left)
        {
            let _ = self.heap.drop_val(right);
            return Some(Err(err));
        }
        if right.is_ptr()
            && let Err(err) = self.heap.drop_val(right)
        {
            return Some(Err(err));
        }
        Some(Ok(match ord {
            Ordering::Less => targets[0],
            Ordering::Equal => targets[1],
            Ordering::Greater => targets[2],
        }))
    }

    pub(super) fn try_fast_primitive_compare(
        &mut self,
        base: usize,
        dst: usize,
        args: &[usize],
        sync: &mut BudgetSync,
    ) -> Option<Result<(), Error>> {
        if args.len() != 2 || args[0] == args[1] {
            return None;
        }
        let left = self.registers[base + args[0]];
        let right = self.registers[base + args[1]];
        let ord = self.fast_scalar_compare(left, right)?;
        if !self.consume_fast_fuel(sync, 1) {
            return Some(Err(Error::OutOfFuel));
        }
        self.registers[base + args[0]] = FlatVal::UNINIT;
        self.registers[base + args[1]] = FlatVal::UNINIT;
        if left.is_ptr()
            && let Err(err) = self.heap.drop_val(left)
        {
            let _ = self.heap.drop_val(right);
            return Some(Err(err));
        }
        if right.is_ptr()
            && let Err(err) = self.heap.drop_val(right)
        {
            return Some(Err(err));
        }
        let val = self.heap.construct_tagged(ordering_tag(ord), 0, &[]);
        if let Err(err) = self.heap.check_byte_limit() {
            let _ = self.heap.drop_val(val);
            return Some(Err(err));
        }
        Some(self.store_reg_at(base, dst, val))
    }

    fn finish_fast_captureless_sort_return(
        &mut self,
        returned: RegVal,
        code: usize,
        pc: usize,
        base: usize,
        sync: &mut BudgetSync,
        attn_mask: u32,
    ) -> Option<FastExit> {
        let mut cur_fuel = self.rem_fuel_in_batch(sync);
        let fuel_before = cur_fuel;
        let End::ListSort { state, dst } =
            &mut self.frames.last_mut().expect("list sort frame").end
        else {
            unreachable!("verified End::ListSort");
        };
        let direct_code = state.binary_direct().expect("verified direct").0;
        let dst = *dst;
        let step_res =
            state.resume_direct_in_place(self.heap, returned, &mut FuelCounter(&mut cur_fuel));
        let fuel_used = fuel_before - cur_fuel;
        if fuel_used > 0 {
            let ok = self.consume_fast_fuel(sync, fuel_used);
            debug_assert!(ok);
        }
        match step_res {
            Ok(FlatDirectSortStep::Compare { lhs, rhs }) => {
                let func = &self.image.functions[direct_code];
                let target_len = base + func.slots;
                if self.registers.len() != target_len {
                    self.registers.resize_with(target_len, || FlatVal::UNINIT);
                }
                self.registers[base + func.params[0]] = lhs;
                self.registers[base + func.params[1]] = rhs;
                let top = self.frames.last_mut().expect("list sort frame");
                top.code = direct_code;
                top.pc = 0;
                if sync.budget == 0 || (self.attn.mask() & attn_mask) != 0 {
                    self.flush_budget(sync);
                    return Some(FastExit::Continue);
                }
                None
            }
            Ok(FlatDirectSortStep::Return(value)) => {
                self.frames.pop();
                self.registers.truncate(base);
                let caller = self.frames.last().expect("caller frame");
                self.current_evidence = caller.evidence;
                if let Err(error) = self.store_value(dst, value) {
                    self.flush_budget(sync);
                    return Some(FastExit::StepError { code, pc, error });
                }
                if sync.budget == 0 || (self.attn.mask() & attn_mask) != 0 {
                    self.flush_budget(sync);
                    return Some(FastExit::Continue);
                }
                None
            }
            Err(error) => {
                self.flush_budget(sync);
                Some(FastExit::StepError { code, pc, error })
            }
        }
    }

    pub(super) fn match_binary_closure(&self, callee: FlatVal) -> Option<(usize, bool)> {
        if self.image.binary_closures.is_empty() {
            return None;
        }
        if let Some((code_idx, _)) = callee.as_static_closure() {
            let entry_code = code_idx as usize;
            let &direct_code = self.image.binary_closures.get(&(entry_code, 0))?;
            return Some((direct_code, false));
        }
        let (execution, code, cap_len) = self.heap.closure_info(callee)?;
        if execution != self.execution || cap_len + 2 > MAX_TAIL_ARGS {
            return None;
        }
        let &entry_code = self.image.code_indices.get(&code)?;
        let &direct_code = self.image.binary_closures.get(&(entry_code, cap_len))?;
        Some((direct_code, cap_len > 0))
    }

    fn push_binary_sort_call(
        &mut self,
        direct_code: usize,
        has_captures: bool,
        lhs: FlatVal,
        rhs: FlatVal,
        state: Box<FlatListSortState>,
        dst: usize,
    ) -> Result<(), Error> {
        if !has_captures {
            return self.push_call(direct_code, [lhs, rhs], End::ListSort { state, dst });
        }
        let Some(cap_reps) = self.extract_binary_captures(*state.cmp_value()) else {
            let mut roots = vec![lhs, rhs];
            state.drain_roots(&mut roots);
            let _ = self.heap.drop_values(roots);
            return Err(Error::UnsupportedPrimitive(
                "cached binary sort comparator lost closure layout".into(),
            ));
        };
        let mut owned_caps = Vec::with_capacity(cap_reps.len() + 2);
        for rep in cap_reps {
            match self.heap.dup(rep) {
                Ok(val) => owned_caps.push(val),
                Err(err) => {
                    owned_caps.push(lhs);
                    owned_caps.push(rhs);
                    state.drain_roots(&mut owned_caps);
                    let _ = self.heap.drop_values(owned_caps);
                    return Err(err);
                }
            }
        }
        owned_caps.push(lhs);
        owned_caps.push(rhs);
        self.push_call(direct_code, owned_caps, End::ListSort { state, dst })
    }

    pub(super) fn extract_binary_captures(&self, cmp: FlatVal) -> Option<Vec<FlatVal>> {
        self.heap.closure_captures(cmp)
    }

    fn drive_list_sort_step(&mut self, step: FlatListSortStep, dst: usize) -> Result<(), Error> {
        match step {
            FlatListSortStep::Return(value) => self.store_value(dst, value),
            FlatListSortStep::Call {
                callee,
                arg,
                mut state,
            } => {
                if state.is_first_stage()
                    && let Some((direct_code, has_captures)) = self.match_binary_closure(callee)
                {
                    state.set_binary_direct(direct_code, has_captures);
                    let second_arg = match state.advance_to_second_arg(self.heap) {
                        Ok(val) => val,
                        Err(err) => {
                            let mut roots = vec![callee, arg];
                            state.drain_roots(&mut roots);
                            let _ = self.heap.drop_values(roots);
                            return Err(err);
                        }
                    };
                    if let Err(err) = self.heap.drop_val(callee) {
                        let mut roots = vec![arg, second_arg];
                        state.drain_roots(&mut roots);
                        let _ = self.heap.drop_values(roots);
                        return Err(err);
                    }
                    return self.push_binary_sort_call(
                        direct_code,
                        has_captures,
                        arg,
                        second_arg,
                        state,
                        dst,
                    );
                }
                self.apply_reg(callee, arg, End::ListSort { state, dst }, false)
            }
        }
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline)]
    #[cfg_attr(target_arch = "wasm32", inline(never))]
    #[expect(
        clippy::too_many_arguments,
        reason = "flat register branch execution for HamtGetBranch"
    )]
    pub(super) fn exec_hamt_get_branch(
        &mut self,
        base: usize,
        dst: Option<usize>,
        key: usize,
        map: usize,
        some_pc: usize,
        none_pc: usize,
        fallback_pc: usize,
        sync: Option<&mut BudgetSync>,
    ) -> Result<usize, Error> {
        if self.guard_mode != super::machine::GuardMode::Normal {
            self.record_guard_fallback();
            return Ok(fallback_pc);
        }
        if key == map {
            return Ok(fallback_pc);
        }
        let map_peek = self.peek_reg_at(base, map)?;
        if !super::flat_hamt::is_prim_map(self.heap, map_peek) {
            return Ok(fallback_pc);
        }
        let key_val = self.take_reg_at(base, key)?;
        let map_val = match self.take_reg_at(base, map) {
            Ok(val) => val,
            Err(err) => {
                self.scratch.push(key_val);
                return Err(err);
            }
        };
        let found_res = if let Some(sync) = sync {
            let rem = self.fuel - (sync.synced - sync.budget);
            let mut fuel_left = rem;
            let res = super::flat_hamt::prim_get_branch(
                self.heap,
                map_val,
                key_val,
                dst.is_some(),
                &mut fuel_left,
            );
            let spent = rem - fuel_left;
            if spent > 0 {
                let consumed = self.consume_fast_fuel(sync, spent);
                debug_assert!(consumed);
            }
            res
        } else {
            let fuel = &mut self.fuel;
            super::flat_hamt::prim_get_branch(self.heap, map_val, key_val, dst.is_some(), fuel)
        };
        let found = match found_res {
            Ok(found) => found,
            Err(err) => {
                self.scratch.push(key_val);
                self.scratch.push(map_val);
                return Err(err);
            }
        };
        if let Err(err) = self.heap.drop_val(key_val) {
            self.scratch.push(map_val);
            if let Some(val) = found
                && dst.is_some()
            {
                self.scratch.push(val);
            }
            return Err(err);
        }
        if let Err(err) = self.heap.drop_val(map_val) {
            if let Some(val) = found
                && dst.is_some()
            {
                self.scratch.push(val);
            }
            return Err(err);
        }
        match (found, dst) {
            (Some(val), Some(d)) => {
                self.store_reg_at(base, d, val)?;
                Ok(some_pc)
            }
            (Some(_), None) => Ok(some_pc),
            (None, _) => Ok(none_pc),
        }
    }
}

const fn ordering_tag(ord: Ordering) -> TagId {
    match ord {
        Ordering::Less => TAG_ORDERING_LT,
        Ordering::Equal => TAG_ORDERING_EQ,
        Ordering::Greater => TAG_ORDERING_GT,
    }
}
