//! Engine dispatch adapter for `Intrinsic::ListCallback`, driving
//! [`flick_vm_stdlib::FlatListCbState`] on the Engine frame stack and fast loop.

use flick_core::ir::memory::ListCallbackIntrinsic;
use flick_vm_core::Error;
use flick_vm_core::flat::FlatVal;
use flick_vm_kernel::value::KernelValue;
use flick_vm_stdlib::{
    self as stdlib, FlatDirectCbStep, FlatListCbState, FlatListCbStep, FuelCounter,
};

use super::machine::{End, Machine, RegVal};
use super::machine_callbacks::{Callback, First};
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
                    let _ = self.heap.drop_val(cb);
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
                    let _ = self.heap.drop_val(cb);
                    return Err(err);
                }
            };
            (None, list)
        };
        let res = stdlib::start_list_cb_on(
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
        state: Box<FlatListCbState>,
        dst: usize,
    ) -> Result<(), Error> {
        let returned = self.pending.take().expect("list callback return");
        if let Some((code, has_captures)) = state.direct_entry() {
            let callback = Callback {
                code,
                closure: *state.cb_value(),
                first: if state.is_binary_callback() {
                    First::of_binary(has_captures)
                } else {
                    First::Closure
                },
            };
            return self.resume_callbacks(callback, End::ListCb { state, dst }, returned);
        }
        #[cfg(feature = "wasm-region-emit")]
        self.count_call();
        let step = stdlib::resume_list_cb_on(
            *state,
            self.heap,
            returned,
            &mut FuelCounter(&mut self.fuel),
        )?;
        self.drive_list_cb_step(step, dst)
    }

    /// Completes an `End::ListCb` return directly inside `run_fast_batch`, reusing
    /// the frame when the state can supply all the arguments of the next call.
    pub(super) fn finish_fast_list_cb_return(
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
            if let Err(error) = self.release_registers(base) {
                self.flush_budget(sync);
                self.frames.last_mut().expect("running frame").pc = pc + 1;
                return Some(FastExit::StepError { code, pc, error });
            }
            self.pending.take().expect("staged list cb return")
        } else {
            self.registers[base..].fill_with(|| FlatVal::UNINIT);
            reg
        };

        let is_fast_direct = matches!(
            &self.frames.last().expect("list cb frame").end,
            End::ListCb { state, .. } if matches!(
                state.direct_entry(),
                Some((code, captured)) if (!captured || state.has_kept_capture())
                    && !self.has_native_region_for(code)
            )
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
        returned: RegVal,
        code: usize,
        pc: usize,
        base: usize,
        sync: &mut BudgetSync,
        attn_mask: u32,
    ) -> Option<FastExit> {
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
            Ok(FlatDirectCbStep::Call1 { arg }) => {
                let End::ListCb { state, .. } = &self.frames.last().expect("list cb frame").end
                else {
                    unreachable!("verified End::ListCb");
                };
                let callee = match self.heap.dup(*state.cb_value()) {
                    Ok(c) => c,
                    Err(error) => {
                        let _ = self.heap.drop_val(arg);
                        self.flush_budget(sync);
                        return Some(FastExit::StepError { code, pc, error });
                    }
                };
                let func = &self.image.functions[direct_code];
                let target_len = base + func.slots;
                if self.registers.len() != target_len {
                    self.registers.resize_with(target_len, || FlatVal::UNINIT);
                }
                self.registers[base + func.params[0]] = callee;
                self.registers[base + func.params[1]] = arg;
                let top = self.frames.last_mut().expect("list cb frame");
                top.code = direct_code;
                top.pc = 0;
                if sync.budget == 0 || (self.attn.mask() & attn_mask) != 0 {
                    self.flush_budget(sync);
                    return Some(FastExit::Continue);
                }
                None
            }
            Ok(FlatDirectCbStep::Call2 { arg0, arg1 }) => {
                let func = &self.image.functions[direct_code];
                let target_len = base + func.slots;
                if self.registers.len() != target_len {
                    self.registers.resize_with(target_len, || FlatVal::UNINIT);
                }
                let top = self.frames.last_mut().expect("list cb frame");
                let params = &func.params;
                let offset = if params.len() == 3 {
                    let End::ListCb { state, .. } = &mut top.end else {
                        unreachable!("verified list callback");
                    };
                    self.registers[base + params[0]] =
                        state.take_kept_capture().expect("direct fold capture");
                    1
                } else {
                    0
                };
                self.registers[base + params[offset]] = arg0;
                self.registers[base + params[offset + 1]] = arg1;
                top.code = direct_code;
                top.pc = 0;
                if sync.budget == 0 || (self.attn.mask() & attn_mask) != 0 {
                    self.flush_budget(sync);
                    return Some(FastExit::Continue);
                }
                None
            }
            Ok(FlatDirectCbStep::Return(value)) => {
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

    fn match_unary_closure(&self, callee: FlatVal) -> Option<usize> {
        let entry_code = if let Some((code_idx, _)) = callee.as_static_closure() {
            code_idx as usize
        } else if let Some((execution, code, _)) = self.heap.closure_info(callee) {
            if execution != self.execution {
                return None;
            }
            *self.image.code_indices.get(&code)?
        } else {
            return None;
        };
        let func = &self.image.functions[entry_code];
        (func.params.len() == 2).then_some(entry_code)
    }

    fn drive_list_cb_step(&mut self, step: FlatListCbStep, dst: usize) -> Result<(), Error> {
        match step {
            FlatListCbStep::Return(value) => self.store_value(dst, value),
            FlatListCbStep::Call {
                callee,
                arg,
                mut state,
            } => {
                if state.is_binary_callback() {
                    if state.is_first_stage()
                        && let Some((direct_code, has_captures)) = self.match_binary_closure(callee)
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
                        if let Err(err) = self.heap.drop_val(callee) {
                            let mut roots = vec![arg, second_arg];
                            state.drain_roots(&mut roots);
                            let _ = self.heap.drop_values(roots);
                            return Err(err);
                        }
                        let callback = Callback {
                            code: direct_code,
                            closure: *state.cb_value(),
                            first: First::of_binary(has_captures),
                        };
                        let step = FlatDirectCbStep::Call2 {
                            arg0: arg,
                            arg1: second_arg,
                        };
                        return self.run_callbacks(callback, End::ListCb { state, dst }, step);
                    }
                } else if let Some(entry_code) = self.match_unary_closure(callee) {
                    state.set_direct_entry(entry_code, false);
                    return self.push_call(entry_code, [callee, arg], End::ListCb { state, dst });
                }
                self.apply_reg(callee, arg, End::ListCb { state, dst }, false)
            }
        }
    }
}
