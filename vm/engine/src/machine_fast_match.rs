//! Batched fast-path execution for `MatchBranch`, `MatchFlag`, `SwitchTag`, and
//! `UnpackOwned` inside [`Machine::run_fast_batch`], plus shared `SwitchTag`
//! and `UnpackOwned` execution helpers for `step_at`.

use flick_core::ir::Pat;
use flick_vm_core::Error;
use flick_vm_core::flat::{FlatVal, intern_tag, patterns as flat_patterns};

use super::machine::{GuardMode, Machine};
use super::machine_fast_loop::BudgetSync;
use super::opcode::{Instr, SwitchTagOp};

impl Machine<'_, '_> {
    /// Dispatches `MatchBranch`, `MatchFlag`, `SwitchTag`, and `UnpackOwned`
    /// directly inside `run_fast_batch` without flushing step budgets or
    /// reloading frame pointers, returning the next `pc`.
    #[cfg_attr(not(target_arch = "wasm32"), inline)]
    #[cfg_attr(target_arch = "wasm32", inline(never))]
    pub(super) fn exec_fast_match_op(
        &mut self,
        base: usize,
        code: usize,
        pc: usize,
        instr: &Instr,
        sync: &mut BudgetSync,
    ) -> Result<usize, Error> {
        match instr {
            Instr::MatchBranch {
                object,
                pattern,
                then_pc,
                else_pc,
            } => {
                let matched = self.eval_match_flag_fast(base, *object, pattern, code, pc, sync)?;
                Ok(if matched { *then_pc } else { *else_pc })
            }
            Instr::MatchFlag {
                dst,
                object,
                pattern,
            } => {
                let matched = self.eval_match_flag_fast(base, *object, pattern, code, pc, sync)?;
                self.store_raw_at(base, *dst, FlatVal::from_bool(matched));
                Ok(pc + 1)
            }
            Instr::SwitchTag(op) => self.exec_switch_tag_at(base, code, pc, op),
            Instr::UnpackOwned {
                object,
                reuse_dst,
                dsts,
                hit_pc,
            } => self.exec_unpack_owned_at(base, pc, *object, *reuse_dst, dsts, *hit_pc),
            Instr::HamtGetBranch {
                dst,
                key,
                map,
                some_pc,
                none_pc,
                fallback_pc,
            } => self.exec_hamt_get_branch(
                base,
                *dst,
                *key,
                *map,
                *some_pc,
                *none_pc,
                *fallback_pc,
                Some(sync),
            ),
            _ => unreachable!("non-match instruction routed to exec_fast_match_op"),
        }
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline)]
    #[cfg_attr(target_arch = "wasm32", inline(never))]
    fn eval_match_flag_fast(
        &mut self,
        base: usize,
        object: usize,
        pattern: &Pat,
        code: usize,
        pc: usize,
        sync: &mut BudgetSync,
    ) -> Result<bool, Error> {
        let receiver = self.peek_value_rep_at(base, object)?;
        let mut cur_fuel = self.rem_fuel_in_batch(sync);
        let fuel_before = cur_fuel;
        let aux = self.flat_tables().fn_aux[code][pc] as usize;
        let res = if let Some(fallback) = &self.fallback_flat_tables {
            if let Some(pat) = fallback.patterns.get(aux) {
                flat_patterns::test_compiled(self.heap, receiver, pat, &mut cur_fuel)
            } else {
                flat_patterns::test_only(self.heap, receiver, pattern, &mut cur_fuel)
            }
        } else if let Some(pat) = self.image.flat_tables.patterns.get(aux) {
            flat_patterns::test_compiled(self.heap, receiver, pat, &mut cur_fuel)
        } else {
            flat_patterns::test_only(self.heap, receiver, pattern, &mut cur_fuel)
        };
        let fuel_used = fuel_before - cur_fuel;
        if fuel_used > 0 {
            let ok = self.consume_fast_fuel(sync, fuel_used);
            debug_assert!(ok);
        }
        res
    }

    /// Executes `Instr::UnpackOwned` at register frame `base` and instruction
    /// offset `pc`, returning `hit_pc` on unique-owner hit or `pc + 1` on
    /// guard miss without heap-allocating for `<= 8` extracted fields.
    #[cfg_attr(not(target_arch = "wasm32"), inline)]
    #[cfg_attr(target_arch = "wasm32", inline(never))]
    pub(super) fn exec_unpack_owned_at(
        &mut self,
        base: usize,
        pc: usize,
        object: usize,
        reuse_dst: Option<usize>,
        dsts: &[(usize, usize)],
        hit_pc: usize,
    ) -> Result<usize, Error> {
        let can_fast = self.guard_mode == GuardMode::Normal
            && !self.attn.has_debug()
            && self
                .peek_value_rep_at(base, object)
                .is_ok_and(|val| self.heap.can_unpack_owned(val, reuse_dst.is_some(), dsts));
        if !can_fast {
            self.record_guard_fallback();
            return Ok(pc + 1);
        }
        let candidate = self.take_value_at(base, object)?;
        if dsts.len() <= 8 {
            let mut extracted = [FlatVal::UNINIT; 8];
            let reuse_tok = self.heap.unpack_owned_tagged_into(
                candidate,
                reuse_dst.is_some(),
                dsts,
                &mut extracted[..dsts.len()],
            )?;
            if let (Some(r_slot), Some(tok_val)) = (reuse_dst, reuse_tok) {
                self.store_raw_at(base, r_slot, tok_val);
            }
            for (&val, &(_, d_slot)) in extracted[..dsts.len()].iter().zip(dsts) {
                self.store_raw_at(base, d_slot, val);
            }
        } else {
            let mut extracted = vec![FlatVal::UNINIT; dsts.len()];
            let reuse_tok = self.heap.unpack_owned_tagged_into(
                candidate,
                reuse_dst.is_some(),
                dsts,
                &mut extracted,
            )?;
            if let (Some(r_slot), Some(tok_val)) = (reuse_dst, reuse_tok) {
                self.store_raw_at(base, r_slot, tok_val);
            }
            for (val, &(_, d_slot)) in extracted.into_iter().zip(dsts) {
                self.store_raw_at(base, d_slot, val);
            }
        }
        Ok(hit_pc)
    }

    /// Executes `Instr::SwitchTag` in O(1) over precompiled interned tag tables,
    /// preserving exact `PatternKind` / `PatternLayout` / `PatternEvidenceLayout`
    /// and ownership admission errors.
    #[cfg_attr(not(target_arch = "wasm32"), inline)]
    #[cfg_attr(target_arch = "wasm32", inline(never))]
    pub(super) fn exec_switch_tag_at(
        &mut self,
        base: usize,
        code: usize,
        pc: usize,
        op: &SwitchTagOp,
    ) -> Result<usize, Error> {
        let receiver = self.peek_value_rep_at(base, op.object)?;
        let (tag, ord, len) = flat_patterns::inspect_constructor_tag(self.heap, receiver)?;
        let tables = self.flat_tables();
        let aux = tables.fn_aux[code][pc] as usize;
        if let Some(compiled) = tables.switches.get(aux) {
            let Some(arm) = compiled.find(tag) else {
                return Ok(compiled.default_pc);
            };
            return check_switch_arm_layout(
                ord,
                len,
                arm.arity as usize,
                arm.dicts as usize,
                arm.target_pc as usize,
            );
        }
        for arm in &op.arms {
            let arm_tag = tables
                .tag_ids
                .get(arm.tag)
                .copied()
                .unwrap_or_else(|| intern_tag(&self.image.tags[arm.tag]));
            if arm_tag == tag {
                return check_switch_arm_layout(ord, len, arm.arity, arm.dicts, arm.target_pc);
            }
        }
        Ok(op.default_pc)
    }
}

#[inline]
fn check_switch_arm_layout(
    ord: usize,
    len: usize,
    arity: usize,
    dicts: usize,
    target_pc: usize,
) -> Result<usize, Error> {
    let expected = arity + dicts;
    if len != expected {
        return Err(Error::PatternLayout {
            expected,
            actual: len,
        });
    }
    if ord != arity || len - ord != dicts {
        return Err(Error::PatternEvidenceLayout {
            expected_fields: arity,
            actual_fields: ord,
            expected_dicts: dicts,
            actual_dicts: len - ord,
        });
    }
    Ok(target_pc)
}
