//! Runtime execution of [`super::opcode::Instr::ClosureSpec`] and session-exit
//! normalization of specialized closures (`#981` Commit 2).

use std::mem;

use crate::reference::{Data, DictionaryValue, Error, Value};

use super::machine::{GlobalState, GuardMode, Machine, RegVal};
use super::machine_sandbox::SavedHeapLimit;
use super::opcode::{PoolVal, SpecCaptureSource};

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
            self.store_raw(dst, RegVal::StaticClosure(code));
        } else {
            self.stage_slots(captures)?;
            self.heap.admit_values(&self.scratch)?;
            let captures_owned = mem::take(&mut self.scratch);
            let val = self.heap.allocate(Data::Closure {
                execution: self.execution,
                code: self.image.ir_codes[code],
                captures: captures_owned,
            });
            self.store_raw(dst, RegVal::Value(val));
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
                match self.peek_reg(slot) {
                    Ok(RegVal::Value(v)) if self.heap.admit_not_reuse_token(v).is_err() => {
                        guards_ok = false;
                        break;
                    }
                    Ok(_) => {}
                    Err(_) => {
                        guards_ok = false;
                        break;
                    }
                }
            }
        }

        let mut hoisted_reps: Vec<Value> = Vec::new();
        if guards_ok && !hoisted.is_empty() {
            hoisted_reps.reserve(hoisted.len());
            for &(src_idx, field_id) in hoisted {
                let target = self.image.dictionary_label_ids[field_id];
                let dict_id = if src_idx < captures.len() {
                    match self.peek_reg(captures[src_idx]) {
                        Ok(RegVal::Value(Value::Object(tok))) => Some(tok.id),
                        _ => None,
                    }
                } else {
                    match hoisted_reps.get(src_idx - captures.len()) {
                        Some(Value::Object(tok)) => Some(tok.id),
                        _ => None,
                    }
                };
                let Some(id) = dict_id else {
                    guards_ok = false;
                    break;
                };
                let Ok(obj) = self.heap.object(id) else {
                    guards_ok = false;
                    break;
                };
                let Data::Dictionary(entries) = &obj.data else {
                    guards_ok = false;
                    break;
                };
                let mut found_val = None;
                let mut fuel_ok = true;
                for (name, entry) in entries {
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
                        if let DictionaryValue::Value(v) = entry {
                            found_val = Some(v.representation());
                        }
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
        for rep in &hoisted_reps {
            match self.heap.dup(rep) {
                Ok(v) => hoisted_owned.push(v),
                Err(e) => {
                    let _ = self.heap.drop_values(hoisted_owned);
                    return Err(e);
                }
            }
        }

        let mut taken: Vec<Option<RegVal>> = Vec::with_capacity(captures.len());
        for &slot in captures {
            match self.take_reg(slot) {
                Ok(r) => taken.push(Some(r)),
                Err(e) => {
                    for r in taken.into_iter().flatten() {
                        let _ = self.drop_reg(r);
                    }
                    let _ = self.heap.drop_values(hoisted_owned);
                    return Err(e);
                }
            }
        }

        let mut spec_vals = Vec::with_capacity(kept_captures.len() + hoisted_owned.len());
        for &k_idx in kept_captures {
            let reg = taken[k_idx].take().expect("unique kept_captures index");
            spec_vals.push(self.materialize_reg(reg));
        }
        for reg in taken.into_iter().flatten() {
            if let Err(e) = self.drop_reg(reg) {
                let _ = self.heap.drop_values(spec_vals);
                let _ = self.heap.drop_values(hoisted_owned);
                return Err(e);
            }
        }
        spec_vals.extend(hoisted_owned);

        if spec_vals.is_empty() {
            self.store_raw(dst, RegVal::StaticClosure(spec_code));
        } else {
            let val = self.heap.allocate(Data::Closure {
                execution: self.execution,
                code: self.image.ir_codes[spec_code],
                captures: spec_vals,
            });
            self.store_raw(dst, RegVal::Value(val));
        }
        if hit_pc != 0 {
            self.frame_mut().pc = hit_pc;
        }
        Ok(())
    }

    /// Rewrites any surviving heap `Data::Closure` created by this image's
    /// specialized functions back to its canonical `(base_ir_code, base_captures)`
    /// representation before returning to a persistent `VmSession`.
    pub(super) fn normalize_session_closures(&mut self) -> Result<(), Error> {
        if self.image.spec_recipes.is_empty() {
            return Ok(());
        }
        for reg in mem::take(&mut self.pool_cache).into_iter().flatten() {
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
                let (exec, cur_reps): (usize, Vec<Value>) = {
                    let Data::Closure {
                        execution,
                        captures,
                        ..
                    } = &self.heap.object(obj_id)?.data
                    else {
                        continue;
                    };
                    (
                        *execution,
                        captures.iter().map(Value::representation).collect(),
                    )
                };
                let mut base_caps = Vec::with_capacity(recipe.base_captures.len());
                for src in &recipe.base_captures {
                    let val = match src {
                        SpecCaptureSource::Kept(idx) => self.heap.dup(&cur_reps[*idx])?,
                        SpecCaptureSource::Pool(pv) => {
                            if let PoolVal::Node(pid) = pv {
                                if self.pool_cache.len() <= *pid {
                                    self.pool_cache
                                        .resize_with(self.image.dict_pool.len(), || None);
                                }
                                if self.pool_cache[*pid].is_none() {
                                    self.ensure_pool_materialized(*pid)?;
                                }
                            }
                            self.eval_pool_val(pv)?
                        }
                    };
                    base_caps.push(val);
                }
                let old = self.heap.replace_object_data(
                    obj_id,
                    Data::Closure {
                        execution: exec,
                        code: recipe.base_ir_code,
                        captures: base_caps,
                    },
                )?;
                if let Data::Closure { captures, .. } = old {
                    self.heap.drop_values(captures)?;
                }
            }
            for reg in mem::take(&mut self.pool_cache).into_iter().flatten() {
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
            Ok(RegVal::StaticClosure(c)) => *c == expected_code,
            Ok(RegVal::Value(Value::Object(tok))) => match self.heap.object(tok.id) {
                Ok(obj) => match &obj.data {
                    Data::Closure {
                        execution, code, ..
                    } => {
                        *execution == self.execution
                            && self.image.code_indices.get(code) == Some(&expected_code)
                    }
                    _ => false,
                },
                Err(_) => false,
            },
            _ => false,
        }
    }

    pub(super) fn exec_guard_inlined(&mut self, callee: Option<(usize, usize)>, miss_pc: usize) {
        let mut ok = self.guard_mode == GuardMode::Normal
            && !self.attn.has_debug()
            && self.sandbox.max_stack_depth.is_none();
        if ok && let Some((fn_slot, expected_code)) = callee {
            ok = self.guard_callee_matches_at(self.frame().base, fn_slot, expected_code);
        }
        if !ok {
            self.record_guard_fallback();
            self.frame_mut().pc = miss_pc;
        }
    }

    pub(super) fn exec_unpack_owned(
        &mut self,
        object: usize,
        reuse_dst: Option<usize>,
        dsts: &[(usize, usize)],
        hit_pc: usize,
    ) -> Result<(), Error> {
        let can_fast = self.guard_mode == GuardMode::Normal
            && !self.attn.has_debug()
            && match self.peek_reg(object) {
                Ok(RegVal::Value(val)) => {
                    self.heap.can_unpack_owned(val, reuse_dst.is_some(), dsts)
                }
                _ => false,
            };
        if !can_fast {
            self.record_guard_fallback();
            return Ok(());
        }
        let candidate = self.take_value(object)?;
        let (extracted, reuse_tok) =
            self.heap
                .unpack_owned_tagged(candidate, reuse_dst.is_some(), dsts)?;
        if let (Some(r_slot), Some(tok_val)) = (reuse_dst, reuse_tok) {
            self.store_raw(r_slot, RegVal::Value(tok_val));
        }
        for (val, &(_, d_slot)) in extracted.into_iter().zip(dsts) {
            self.store_raw(d_slot, RegVal::Value(val));
        }
        self.frame_mut().pc = hit_pc;
        Ok(())
    }
}
