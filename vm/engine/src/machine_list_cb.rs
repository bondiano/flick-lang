//! Engine dispatch adapter for `Intrinsic::ListCallback`, driving
//! [`flick_vm_stdlib::ListCbState`] on the Engine frame stack and fast loop.

use flick_core::ir::memory::ListCallbackIntrinsic;
use flick_vm_core::{Data, Error, Value};
use flick_vm_stdlib::{self as stdlib, DirectCbStep, FuelCounter, ListCbState, ListCbStep};

use super::machine::{End, Machine, RegVal};
use super::machine_fast_loop::{BudgetSync, FastExit};

impl Machine<'_, '_> {
    pub(super) fn exec_list_cb(
        &mut self,
        dst: usize,
        op: ListCallbackIntrinsic,
        args: &[usize],
    ) -> Result<(), Error> {
        let cb = self.take_value(args[0])?;
        let (acc, list) = if op.arity() == 3 {
            let seed = match self.take_value(args[1]) {
                Ok(v) => v,
                Err(err) => {
                    let _ = self.heap.drop_value(cb);
                    return Err(err);
                }
            };
            let list = match self.take_value(args[2]) {
                Ok(v) => v,
                Err(err) => {
                    let _ = self.heap.drop_values(vec![cb, seed]);
                    return Err(err);
                }
            };
            (Some(seed), list)
        } else {
            let list = match self.take_value(args[1]) {
                Ok(v) => v,
                Err(err) => {
                    let _ = self.heap.drop_value(cb);
                    return Err(err);
                }
            };
            (None, list)
        };
        let res = stdlib::start_list_cb(
            self.heap,
            op,
            cb,
            acc,
            list,
            &mut FuelCounter(&mut self.fuel),
        )?;
        self.drive_list_cb_step(res, dst)
    }

    pub(super) fn complete_list_cb_step(
        &mut self,
        mut state: Box<ListCbState>,
        dst: usize,
    ) -> Result<(), Error> {
        let reg = self.pending.take().expect("list callback return");
        let returned = self.materialize_reg(reg);
        if let Some((direct_code, has_captures)) = state.direct_entry() {
            match state.resume_direct_in_place(
                self.heap,
                returned,
                &mut FuelCounter(&mut self.fuel),
            )? {
                DirectCbStep::Return(value) => self.store_value(dst, value),
                DirectCbStep::Call1 { arg } => {
                    let callee = match self.heap.dup(state.cb_value()) {
                        Ok(c) => c,
                        Err(err) => {
                            let mut roots = vec![arg];
                            state.drain_roots(&mut roots);
                            let _ = self.heap.drop_values(roots);
                            return Err(err);
                        }
                    };
                    self.push_call(
                        direct_code,
                        [RegVal::from_value(callee), RegVal::from_value(arg)],
                        End::ListCb { state, dst },
                    )
                }
                DirectCbStep::Call2 { arg0, arg1 } => {
                    self.push_binary_cb_call(direct_code, has_captures, arg0, arg1, state, dst)
                }
            }
        } else {
            let step = stdlib::resume_list_cb(
                *state,
                self.heap,
                returned,
                &mut FuelCounter(&mut self.fuel),
            )?;
            self.drive_list_cb_step(step, dst)
        }
    }

    /// Completes an `End::ListCb` return directly inside `run_fast_batch`, reusing
    /// the frame and `Box<ListCbState>` in place for captureless binary and unary
    /// closure callbacks.
    pub(super) fn finish_fast_list_cb_return(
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
            self.pending.take().expect("staged list cb return")
        } else {
            self.registers[base..].fill_with(|| RegVal::Empty);
            reg
        };

        let is_fast_direct = matches!(
            &self.frames.last().expect("list cb frame").end,
            End::ListCb { state, .. } if matches!(state.direct_entry(), Some((_, false)))
        );
        if is_fast_direct {
            return self.finish_fast_direct_cb_return(reg, code, pc, base, sync, attn_mask);
        }

        if !has_leftover {
            self.registers.truncate(base);
        }
        let popped = self.frames.pop().expect("list cb frame");
        let End::ListCb { state, dst } = popped.end else {
            unreachable!("verified End::ListCb");
        };
        let caller = self.frames.last().expect("caller frame");
        self.current_evidence = caller.evidence;
        self.pending = Some(reg);
        self.flush_budget(sync);
        if let Err(error) = self.complete_list_cb_step(state, dst) {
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

    fn finish_fast_direct_cb_return(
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
        let End::ListCb { state, dst } = &mut self.frames.last_mut().expect("list cb frame").end
        else {
            unreachable!("verified End::ListCb");
        };
        let direct_code = state.direct_entry().expect("verified direct").0;
        let dst = *dst;
        let step_res =
            state.resume_direct_in_place(self.heap, returned, &mut FuelCounter(&mut cur_fuel));
        let fuel_used = fuel_before - cur_fuel;
        if fuel_used > 0 {
            let ok = self.consume_fast_fuel(sync, fuel_used);
            debug_assert!(ok);
        }
        match step_res {
            Ok(DirectCbStep::Call1 { arg }) => {
                let End::ListCb { state, .. } = &self.frames.last().expect("list cb frame").end
                else {
                    unreachable!("verified End::ListCb");
                };
                let callee = match self.heap.dup(state.cb_value()) {
                    Ok(c) => c,
                    Err(error) => {
                        let _ = self.heap.drop_value(arg);
                        self.flush_budget(sync);
                        return Some(FastExit::StepError { code, pc, error });
                    }
                };
                let func = &self.image.functions[direct_code];
                let target_len = base + func.slots;
                if self.registers.len() != target_len {
                    self.registers.resize_with(target_len, || RegVal::Empty);
                }
                self.registers[base + func.params[0]] = RegVal::from_value(callee);
                self.registers[base + func.params[1]] = RegVal::from_value(arg);
                let top = self.frames.last_mut().expect("list cb frame");
                top.code = direct_code;
                top.pc = 0;
                if sync.budget == 0 || (self.attn.mask() & attn_mask) != 0 {
                    self.flush_budget(sync);
                    return Some(FastExit::Continue);
                }
                None
            }
            Ok(DirectCbStep::Call2 { arg0, arg1 }) => {
                let func = &self.image.functions[direct_code];
                let target_len = base + func.slots;
                if self.registers.len() != target_len {
                    self.registers.resize_with(target_len, || RegVal::Empty);
                }
                self.registers[base + func.params[0]] = RegVal::from_value(arg0);
                self.registers[base + func.params[1]] = RegVal::from_value(arg1);
                let top = self.frames.last_mut().expect("list cb frame");
                top.code = direct_code;
                top.pc = 0;
                if sync.budget == 0 || (self.attn.mask() & attn_mask) != 0 {
                    self.flush_budget(sync);
                    return Some(FastExit::Continue);
                }
                None
            }
            Ok(DirectCbStep::Return(value)) => {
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

    fn match_unary_closure(&self, callee: &Value) -> Option<usize> {
        let Value::Object(tok) = callee else {
            return None;
        };
        let Data::Closure {
            execution, code, ..
        } = &self.heap.object(tok.id()).ok()?.data
        else {
            return None;
        };
        if *execution != self.execution {
            return None;
        }
        let &entry_code = self.image.code_indices.get(code)?;
        let func = &self.image.functions[entry_code];
        (func.params.len() == 2).then_some(entry_code)
    }

    fn push_binary_cb_call(
        &mut self,
        direct_code: usize,
        has_captures: bool,
        arg0: Value,
        arg1: Value,
        state: Box<ListCbState>,
        dst: usize,
    ) -> Result<(), Error> {
        if !has_captures {
            return self.push_call(
                direct_code,
                [RegVal::from_value(arg0), RegVal::from_value(arg1)],
                End::ListCb { state, dst },
            );
        }
        let Some(cap_reps) = self.extract_binary_captures(state.cb_value()) else {
            let mut roots = vec![arg0, arg1];
            state.drain_roots(&mut roots);
            let _ = self.heap.drop_values(roots);
            return Err(Error::UnsupportedPrimitive(
                "cached binary list callback lost closure layout".into(),
            ));
        };
        let mut owned_caps = Vec::with_capacity(cap_reps.len() + 2);
        for rep in &cap_reps {
            match self.heap.dup(rep) {
                Ok(val) => owned_caps.push(val),
                Err(err) => {
                    owned_caps.push(arg0);
                    owned_caps.push(arg1);
                    state.drain_roots(&mut owned_caps);
                    let _ = self.heap.drop_values(owned_caps);
                    return Err(err);
                }
            }
        }
        let call_args: Vec<RegVal> = owned_caps
            .into_iter()
            .chain([arg0, arg1])
            .map(RegVal::from_value)
            .collect();
        self.push_call(direct_code, call_args, End::ListCb { state, dst })
    }

    fn drive_list_cb_step(&mut self, step: ListCbStep, dst: usize) -> Result<(), Error> {
        match step {
            ListCbStep::Return(value) => self.store_value(dst, value),
            ListCbStep::Call {
                callee,
                arg,
                mut state,
            } => {
                if state.is_binary_callback() {
                    if state.is_first_stage()
                        && let Some((direct_code, has_captures)) =
                            self.match_binary_closure(&callee)
                    {
                        state.set_direct_entry(direct_code, has_captures);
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
                        return self.push_binary_cb_call(
                            direct_code,
                            has_captures,
                            arg,
                            second_arg,
                            state,
                            dst,
                        );
                    }
                } else if let Some(entry_code) = self.match_unary_closure(&callee) {
                    state.set_direct_entry(entry_code, false);
                    return self.push_call(
                        entry_code,
                        [RegVal::from_value(callee), RegVal::from_value(arg)],
                        End::ListCb { state, dst },
                    );
                }
                self.apply_reg(
                    RegVal::from_value(callee),
                    RegVal::from_value(arg),
                    End::ListCb { state, dst },
                    false,
                )
            }
        }
    }
}
