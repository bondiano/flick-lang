//! Runtime execution of [`super::opcode::Instr::ClosureSpec`] and session-exit
//! normalization of specialized closures (`#981` Commit 2).

use std::mem;

use flick_vm_core::Error;
use flick_vm_core::flat::{FlatVal, UNKNOWN_TABLE_IDX};

use super::machine::{GlobalState, GuardMode, Machine};
use super::opcode::{Instr, PoolVal, SpecCaptureSource};
use flick_vm_kernel::SavedHeapLimit;

fn charge(fuel: &mut u64, amount: usize) -> Result<(), Error> {
    let cost = u64::try_from(amount).unwrap_or(u64::MAX);
    *fuel = fuel.checked_sub(cost).ok_or(Error::OutOfFuel)?;
    Ok(())
}

impl Machine<'_, '_> {
    pub(super) fn exec_base_closure(
        &mut self,
        dst: usize,
        code: usize,
        captures: &[usize],
    ) -> Result<(), Error> {
        if captures.is_empty() {
            let code_idx = u32::try_from(code).expect("closure code fits u32");
            self.store_raw(dst, FlatVal::static_closure(code_idx, UNKNOWN_TABLE_IDX));
        } else {
            self.stage_slots(captures)?;
            self.heap.admit_ordinary_slice(&self.scratch)?;
            let val =
                self.heap
                    .alloc_closure(self.execution, self.image.ir_codes[code], &self.scratch);
            self.scratch.clear();
            self.store_raw(dst, val);
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments, clippy::too_many_lines)]
    pub(super) fn exec_closure_spec(
        &mut self,
        dst: usize,
        base_code: usize,
        spec_code: usize,
        captures: &[usize],
        guard_globals: &[(usize, usize)],
        kept_captures: &[usize],
        hoisted: &[(usize, usize)],
        hit_pc: usize,
    ) -> Result<(), Error> {
        let mut guards_ok = self.guard_mode == GuardMode::Normal
            && !self.attn.has_debug()
            && !matches!(self.sandbox.saved_heap_limit, SavedHeapLimit::Restore(_))
            && guard_globals.iter().all(|&(g_idx, init_code)| {
                self.image.globals.get(g_idx) == Some(&init_code)
                    && !matches!(self.globals.get(g_idx), Some(GlobalState::Initializing))
            });

        if guards_ok {
            for &slot in captures {
                if let Ok(reg) = self.peek_reg(slot) {
                    if self.heap.admit_not_reuse_token(reg).is_err() {
                        guards_ok = false;
                        break;
                    }
                } else {
                    guards_ok = false;
                    break;
                }
            }
        }

        let mut hoisted_reps: Vec<FlatVal> = Vec::new();
        if guards_ok && !hoisted.is_empty() {
            hoisted_reps.reserve(hoisted.len());
            for &(src_idx, field_id) in hoisted {
                let target = self.image.dictionary_label_ids[field_id];
                let dict_val = if src_idx < captures.len() {
                    self.peek_reg(captures[src_idx]).ok()
                } else {
                    hoisted_reps.get(src_idx - captures.len()).copied()
                };
                let Some((ptr, entries)) = dict_val.and_then(|v| self.heap.dictionary(v).ok())
                else {
                    guards_ok = false;
                    break;
                };
                let mut found_val = None;
                let mut fuel_ok = true;
                for (at, (name, getter)) in entries.iter().enumerate() {
                    if charge(
                        &mut self.fuel,
                        name.byte_len()
                            .saturating_add(target.byte_len())
                            .saturating_add(1),
                    )
                    .is_err()
                    {
                        fuel_ok = false;
                        break;
                    }
                    if *name == target {
                        found_val = (!getter).then(|| self.heap.slot(ptr, at));
                        break;
                    }
                }
                if !fuel_ok {
                    return Err(Error::OutOfFuel);
                }
                let Some(rep) = found_val else {
                    guards_ok = false;
                    break;
                };
                hoisted_reps.push(rep);
            }
        }

        if !guards_ok {
            self.record_guard_fallback();
            if hit_pc != 0 {
                return Ok(());
            }
            return self.exec_base_closure(dst, base_code, captures);
        }

        let mut hoisted_owned = Vec::with_capacity(hoisted_reps.len());
        for &rep in &hoisted_reps {
            match self.heap.dup(rep) {
                Ok(v) => hoisted_owned.push(v),
                Err(e) => {
                    let _ = self.heap.drop_values(hoisted_owned);
                    return Err(e);
                }
            }
        }

        let mut taken: Vec<FlatVal> = Vec::with_capacity(captures.len());
        for &slot in captures {
            match self.take_reg(slot) {
                Ok(r) => taken.push(r),
                Err(e) => {
                    for r in taken {
                        let _ = self.drop_reg(r);
                    }
                    let _ = self.heap.drop_values(hoisted_owned);
                    return Err(e);
                }
            }
        }

        let mut spec_vals = Vec::with_capacity(kept_captures.len() + hoisted_owned.len());
        for &k_idx in kept_captures {
            spec_vals.push(mem::replace(&mut taken[k_idx], FlatVal::UNINIT));
        }
        for reg in taken {
            if let Err(e) = self.drop_reg(reg) {
                let _ = self.heap.drop_values(spec_vals);
                let _ = self.heap.drop_values(hoisted_owned);
                return Err(e);
            }
        }
        spec_vals.extend(hoisted_owned);

        if spec_vals.is_empty() {
            let code_idx = u32::try_from(spec_code).expect("spec closure code fits u32");
            self.store_raw(dst, FlatVal::static_closure(code_idx, UNKNOWN_TABLE_IDX));
        } else {
            let val =
                self.heap
                    .alloc_closure(self.execution, self.image.ir_codes[spec_code], &spec_vals);
            self.store_raw(dst, val);
        }
        if hit_pc != 0 {
            self.frame_mut().pc = hit_pc;
        }
        Ok(())
    }

    pub(super) fn normalize_session_closures(&mut self) -> Result<(), Error> {
        if self.image.spec_recipes.is_empty() {
            return Ok(());
        }
        for reg in mem::take(&mut self.pool_cache) {
            self.drop_reg(reg)?;
        }
        loop {
            let matches = self
                .heap
                .closure_ids_matching(|code| self.image.spec_recipes.contains_key(&code));
            if matches.is_empty() {
                break;
            }
            for (obj_id, syn_code) in matches {
                let recipe = self.image.spec_recipes[&syn_code].clone();
                let Ok((exec, _, cur_reps)) = self.heap.closure_parts_by_id(obj_id) else {
                    continue;
                };
                let mut base_caps = Vec::with_capacity(recipe.base_captures.len());
                for src in &recipe.base_captures {
                    let val = match src {
                        SpecCaptureSource::Kept(idx) => self.heap.dup(cur_reps[*idx])?,
                        SpecCaptureSource::Pool(pv) => {
                            if let PoolVal::Node(pid) = pv {
                                if self.pool_cache.len() <= *pid {
                                    self.pool_cache.resize_with(self.image.dict_pool.len(), || {
                                        FlatVal::UNINIT
                                    });
                                }
                                if self.pool_cache[*pid].is_uninit() {
                                    self.ensure_pool_materialized(*pid)?;
                                }
                            }
                            self.eval_pool_val(pv)?
                        }
                    };
                    base_caps.push(val);
                }
                self.heap
                    .replace_closure(obj_id, exec, recipe.base_ir_code, base_caps)?;
            }
            for reg in mem::take(&mut self.pool_cache) {
                self.drop_reg(reg)?;
            }
        }
        Ok(())
    }

    #[inline]
    pub(super) fn guard_callee_matches_at(
        &self,
        base: usize,
        fn_slot: usize,
        expected_code: usize,
    ) -> bool {
        match self.peek_reg_at(base, fn_slot) {
            Ok(v) => {
                if let Some((code_idx, _)) = v.as_static_closure() {
                    return code_idx as usize == expected_code;
                }
                if v.is_ptr() {
                    return match self.heap.closure_meta(v) {
                        Ok((execution, code)) => {
                            execution == self.execution
                                && self.image.code_indices.get(&code) == Some(&expected_code)
                        }
                        Err(_) => false,
                    };
                }
                false
            }
            Err(_) => false,
        }
    }

    #[inline]
    pub(super) fn guard_inlined_hit_at(
        &mut self,
        base: usize,
        instrs: &[Instr],
        callee: Option<(usize, usize)>,
        miss_pc: usize,
        has_debug: bool,
    ) -> bool {
        let mut ok = self.guard_mode == GuardMode::Normal
            && !has_debug
            && self.sandbox.max_stack_depth.is_none();
        let mut chained_arm = false;
        if ok && let Some((fn_slot, expected_code)) = callee {
            ok = self.guard_callee_matches_at(base, fn_slot, expected_code);
            if !ok
                && let Some(Instr::GuardInlined {
                    callee: Some((next_slot, _)),
                    ..
                }) = instrs.get(miss_pc)
                && *next_slot == fn_slot
            {
                chained_arm = true;
            }
        }
        if !ok && !chained_arm {
            self.record_guard_fallback();
        }
        ok
    }

    pub(super) fn exec_guard_inlined(&mut self, callee: Option<(usize, usize)>, miss_pc: usize) {
        let frame = self.frame();
        let base = frame.base;
        let instrs = self.image.functions[frame.code].instructions.as_slice();
        let has_debug = self.attn.has_debug();
        if !self.guard_inlined_hit_at(base, instrs, callee, miss_pc, has_debug) {
            self.frame_mut().pc = miss_pc;
        }
    }
}
