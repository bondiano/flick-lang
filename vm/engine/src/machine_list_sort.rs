//! Engine dispatch adapter for `Intrinsic::ListSortBy`, driving
//! [`flick_vm_stdlib::ListSortState`] on the Engine frame stack.

use std::cmp::Ordering;

use flick_vm_core::{Data, Error, Value};
use flick_vm_stdlib::{self as stdlib, DirectSortStep, FuelCounter, ListSortState, ListSortStep};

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
                let _ = self.heap.drop_value(cmp);
                return Err(err);
            }
        };
        let step = stdlib::start_sort_by(self.heap, cmp, list, &mut FuelCounter(&mut self.fuel))?;
        self.drive_list_sort_step(step, dst)
    }

    pub(super) fn complete_list_sort_step(
        &mut self,
        mut state: Box<ListSortState>,
        dst: usize,
    ) -> Result<(), Error> {
        let reg = self.pending.take().expect("list sort callback return");
        let returned = self.materialize_reg(reg);
        if let Some((direct_code, has_captures)) = state.binary_direct() {
            match state.resume_direct_in_place(
                self.heap,
                returned,
                &mut FuelCounter(&mut self.fuel),
            )? {
                DirectSortStep::Return(value) => self.store_value(dst, value),
                DirectSortStep::Compare { lhs, rhs } => {
                    self.push_binary_sort_call(direct_code, has_captures, lhs, rhs, state, dst)
                }
            }
        } else {
            let step = stdlib::resume_sort_by(
                *state,
                self.heap,
                returned,
                &mut FuelCounter(&mut self.fuel),
            )?;
            self.drive_list_sort_step(step, dst)
        }
    }

    /// Completes an `End::ListSort` return directly inside `run_fast_batch`, reusing
    /// the frame and `Box<ListSortState>` in place for captureless binary comparators.
    pub(super) fn finish_fast_list_sort_return(
        &mut self,
        reg: RegVal,
        code: usize,
        pc: usize,
        base: usize,
        sync: &mut BudgetSync,
        attn_mask: u32,
    ) -> Option<FastExit> {
        if let Err(error) = self.admit_fast_return(&reg) {
            self.pending = Some(reg);
            self.flush_budget(sync);
            self.frames.last_mut().expect("running frame").pc = pc + 1;
            return Some(FastExit::StepError { code, pc, error });
        }
        let has_leftover = self.registers[base..].iter().any(RegVal::needs_heap_drop);
        let reg = if has_leftover {
            self.pending = Some(reg);
            let mut leftover = Vec::new();
            for r in self.registers.drain(base..) {
                Self::reg_into_roots(r, &mut leftover);
            }
            if let Err(error) = self.heap.drop_values(leftover) {
                self.flush_budget(sync);
                self.frames.last_mut().expect("running frame").pc = pc + 1;
                return Some(FastExit::StepError { code, pc, error });
            }
            self.pending.take().expect("staged list sort return")
        } else {
            self.registers[base..].fill_with(|| RegVal::Empty);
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
        let ord = match (
            &self.registers[base + args[0]],
            &self.registers[base + args[1]],
        ) {
            (RegVal::Int(a), RegVal::Int(b)) => a.cmp(b),
            (RegVal::Int64(a), RegVal::Int64(b)) => a.cmp(b),
            (RegVal::Float(a), RegVal::Float(b)) => {
                if a.is_nan() || b.is_nan() {
                    a.is_nan().cmp(&b.is_nan())
                } else {
                    a.partial_cmp(b).expect("non-NaN floating comparison")
                }
            }
            _ => return None,
        };
        if !self.consume_fast_fuel(sync, 1) {
            return Some(Err(Error::OutOfFuel));
        }
        self.registers[base + args[0]] = RegVal::Empty;
        self.registers[base + args[1]] = RegVal::Empty;
        match self.heap.construct(ordering_tag(ord), Vec::new()) {
            Ok(val) => Some(self.store_reg_at(base, dst, RegVal::from_value(val))),
            Err(err) => Some(Err(err)),
        }
    }

    fn finish_fast_captureless_sort_return(
        &mut self,
        reg: RegVal,
        code: usize,
        pc: usize,
        base: usize,
        sync: &mut BudgetSync,
        attn_mask: u32,
    ) -> Option<FastExit> {
        let returned = self.materialize_reg(reg);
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
            Ok(DirectSortStep::Compare { lhs, rhs }) => {
                let func = &self.image.functions[direct_code];
                let target_len = base + func.slots;
                if self.registers.len() != target_len {
                    self.registers.resize_with(target_len, || RegVal::Empty);
                }
                self.registers[base + func.params[0]] = RegVal::from_value(lhs);
                self.registers[base + func.params[1]] = RegVal::from_value(rhs);
                let top = self.frames.last_mut().expect("list sort frame");
                top.code = direct_code;
                top.pc = 0;
                if sync.budget == 0 || (self.attn.mask() & attn_mask) != 0 {
                    self.flush_budget(sync);
                    return Some(FastExit::Continue);
                }
                None
            }
            Ok(DirectSortStep::Return(value)) => {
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

    pub(super) fn match_binary_closure(&self, callee: &Value) -> Option<(usize, bool)> {
        if self.image.binary_closures.is_empty() {
            return None;
        }
        let Value::Object(tok) = callee else {
            return None;
        };
        let Data::Closure {
            execution,
            code,
            captures,
        } = &self.heap.object(tok.id()).ok()?.data
        else {
            return None;
        };
        if *execution != self.execution || captures.len() + 2 > MAX_TAIL_ARGS {
            return None;
        }
        let &entry_code = self.image.code_indices.get(code)?;
        let &direct_code = self
            .image
            .binary_closures
            .get(&(entry_code, captures.len()))?;
        Some((direct_code, !captures.is_empty()))
    }

    fn push_binary_sort_call(
        &mut self,
        direct_code: usize,
        has_captures: bool,
        lhs: Value,
        rhs: Value,
        state: Box<ListSortState>,
        dst: usize,
    ) -> Result<(), Error> {
        if !has_captures {
            return self.push_call(
                direct_code,
                [RegVal::from_value(lhs), RegVal::from_value(rhs)],
                End::ListSort { state, dst },
            );
        }
        let Some(cap_reps) = self.extract_binary_captures(state.cmp_value()) else {
            let mut roots = vec![lhs, rhs];
            state.drain_roots(&mut roots);
            let _ = self.heap.drop_values(roots);
            return Err(Error::UnsupportedPrimitive(
                "cached binary sort comparator lost closure layout".into(),
            ));
        };
        let mut owned_caps = Vec::with_capacity(cap_reps.len() + 2);
        for rep in &cap_reps {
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
        let call_args: Vec<RegVal> = owned_caps
            .into_iter()
            .chain([lhs, rhs])
            .map(RegVal::from_value)
            .collect();
        self.push_call(direct_code, call_args, End::ListSort { state, dst })
    }

    pub(super) fn extract_binary_captures(&self, cmp: &Value) -> Option<Vec<Value>> {
        let Value::Object(tok) = cmp else {
            return None;
        };
        let Data::Closure { captures, .. } = &self.heap.object(tok.id()).ok()?.data else {
            return None;
        };
        Some(captures.iter().map(Value::representation).collect())
    }

    fn drive_list_sort_step(&mut self, step: ListSortStep, dst: usize) -> Result<(), Error> {
        match step {
            ListSortStep::Return(value) => self.store_value(dst, value),
            ListSortStep::Call {
                callee,
                arg,
                mut state,
            } => {
                if state.is_first_stage()
                    && let Some((direct_code, has_captures)) = self.match_binary_closure(&callee)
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
                    if let Err(err) = self.heap.drop_value(callee) {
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
                self.apply_reg(
                    RegVal::from_value(callee),
                    RegVal::from_value(arg),
                    End::ListSort { state, dst },
                    false,
                )
            }
        }
    }
}

const fn ordering_tag(ord: Ordering) -> &'static str {
    match ord {
        Ordering::Less => "Prelude.Ordering.LT",
        Ordering::Equal => "Prelude.Ordering.EQ",
        Ordering::Greater => "Prelude.Ordering.GT",
    }
}
