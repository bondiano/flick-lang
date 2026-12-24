//! Specialized closure body rewriting, inner closure cascading, and dead
//! dictionary-slot elimination (`#981` Commit 2).

use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::memory::MemorySpan;

use super::opcode::{ClosureSpecOp, CompiledFunction, Instr, Prepared};
use super::opt_closure_hoist::{find_hoistable_methods, materialize_const_chunk};
use super::opt_closure_spec::{CapSpec, MAX_SPEC_DEPTH, SpecEngine};
use super::opt_const_eval::{ConstVal, EvalCtx, GuardSet};
use super::opt_pc::rewrite_with_pc_map;
use super::opt_slots::{entry_block_end, instr_reads_slot, instr_writes_slot};

impl SpecEngine {
    #[allow(clippy::too_many_lines)]
    pub(super) fn build_specialized_body(
        &mut self,
        prepared: &mut Prepared,
        base_code: usize,
        cap_specs: &[CapSpec],
        hoisted: &[(usize, usize)],
        depth: usize,
    ) -> Option<(CompiledFunction, GuardSet)> {
        let base_func = prepared.functions[base_code].clone();
        let self_slot = base_func.params[0];
        let instrs = &base_func.instructions;
        let spans = &base_func.spans;
        let entry_end = entry_block_end(instrs);
        let kept_count = cap_specs
            .iter()
            .filter(|c| matches!(c, CapSpec::Runtime(_)))
            .count();

        let mut extra_guards = BTreeSet::new();
        let mut next_slot = base_func.slots;
        let mut known_entry: BTreeMap<usize, ConstVal> = BTreeMap::new();
        let mut known_proj_defs: Vec<(usize, usize, bool)> = Vec::new();
        let mut runtime_dict_defs: Vec<(usize, usize, usize, usize, bool)> = Vec::new();

        let mut chunks: Vec<Vec<(Instr, Option<MemorySpan>)>> = instrs
            .iter()
            .cloned()
            .zip(spans.iter().copied())
            .map(|p| vec![p])
            .collect();
        let mut load_pool_chunks: Vec<(usize, usize)> = Vec::new();

        for pc in 0..instrs.len() {
            let span = spans[pc];
            let in_entry = pc < entry_end;
            match &instrs[pc] {
                Instr::Project { dst, object, field }
                | Instr::ProjectOwned { dst, object, field }
                    if *object == self_slot =>
                {
                    let is_owned = matches!(instrs[pc], Instr::ProjectOwned { .. });
                    let spec = cap_specs.get(*field)?;
                    match spec {
                        CapSpec::Runtime(kept_idx) => {
                            let new_instr = if is_owned {
                                Instr::ProjectOwned {
                                    dst: *dst,
                                    object: self_slot,
                                    field: *kept_idx,
                                }
                            } else {
                                Instr::Project {
                                    dst: *dst,
                                    object: self_slot,
                                    field: *kept_idx,
                                }
                            };
                            chunks[pc] = vec![(new_instr, span)];
                            known_entry.remove(dst);
                            if in_entry
                                && hoisted.iter().any(|&(c, _)| c == *field)
                                && !base_func.params.contains(dst)
                                && instrs.iter().filter(|i| instr_writes_slot(i, *dst)).count() == 1
                            {
                                runtime_dict_defs.push((pc, *dst, *field, *kept_idx, is_owned));
                            }
                        }
                        CapSpec::Known(cv, _) => {
                            let cv_spec = self.specialize_const_val(
                                prepared,
                                cv,
                                depth + 1,
                                &mut extra_guards,
                            );
                            let mut chunk = Vec::new();
                            if is_owned {
                                chunk.push((Instr::Drop { src: self_slot }, span));
                            }
                            let prefix_len = chunk.len();
                            let (mat, lp_off) = materialize_const_chunk(
                                *dst,
                                &cv_spec,
                                &mut self.interner,
                                span,
                                &mut next_slot,
                            );
                            chunk.extend(mat);
                            if let Some(off) = lp_off {
                                load_pool_chunks.push((pc, prefix_len + off));
                            }
                            chunks[pc] = chunk;
                            if in_entry {
                                known_entry.insert(*dst, cv_spec);
                                if !base_func.params.contains(dst)
                                    && instrs.iter().filter(|i| instr_writes_slot(i, *dst)).count()
                                        == 1
                                {
                                    known_proj_defs.push((pc, *dst, is_owned));
                                }
                            }
                        }
                    }
                }
                Instr::Literal { dst, value } if in_entry => {
                    known_entry.insert(*dst, ConstVal::Immediate(*value));
                }
                Instr::String { dst, value } if in_entry => {
                    known_entry.insert(*dst, ConstVal::String(value.clone()));
                }
                Instr::Dup { src, dst } if in_entry => {
                    if let Some(cv) = known_entry.get(src).cloned() {
                        known_entry.insert(*dst, cv);
                    } else {
                        known_entry.remove(dst);
                    }
                }
                Instr::Method {
                    dst,
                    dictionary,
                    field,
                } if in_entry && *dst != *dictionary => {
                    if let Some(recv_cv) = known_entry.get(dictionary).cloned()
                        && let Some((out_cv, m_guards)) =
                            self.eval_known_method(prepared, &recv_cv, *field)
                        && !out_cv.contains_aggregate()
                    {
                        extra_guards.extend(m_guards);
                        let out_spec = self.specialize_const_val(
                            prepared,
                            &out_cv,
                            depth + 1,
                            &mut extra_guards,
                        );
                        let (mat, lp_off) = materialize_const_chunk(
                            *dst,
                            &out_spec,
                            &mut self.interner,
                            span,
                            &mut next_slot,
                        );
                        if let Some(off) = lp_off {
                            load_pool_chunks.push((pc, off));
                        }
                        chunks[pc] = mat;
                        known_entry.insert(*dst, out_spec);
                    } else {
                        known_entry.remove(dst);
                    }
                }
                Instr::Closure {
                    dst,
                    code: inner_code,
                    captures: inner_caps,
                } if in_entry => {
                    if inner_caps.is_empty() {
                        known_entry.insert(
                            *dst,
                            ConstVal::Closure {
                                code: *inner_code,
                                captures: Vec::new(),
                            },
                        );
                    } else if let Some((new_instr, sub_guards)) = self.try_specialize_inner_closure(
                        prepared,
                        *dst,
                        *inner_code,
                        inner_caps,
                        &known_entry,
                        depth + 1,
                    ) {
                        extra_guards.extend(sub_guards);
                        for s in inner_caps {
                            known_entry.remove(s);
                        }
                        known_entry.remove(dst);
                        chunks[pc] = vec![(new_instr, span)];
                    } else {
                        for s in inner_caps {
                            known_entry.remove(s);
                        }
                        known_entry.remove(dst);
                    }
                }
                other => {
                    if in_entry {
                        for s in 0..base_func.slots {
                            if instr_writes_slot(other, s) || instr_reads_slot(other, s) {
                                known_entry.remove(&s);
                            }
                        }
                    }
                }
            }
        }

        rewrite_hoisted_methods(
            &mut chunks,
            spans,
            entry_end,
            self_slot,
            kept_count,
            hoisted,
            &runtime_dict_defs,
        );

        for &(def_pc, d_slot, was_owned) in &known_proj_defs {
            if slot_only_dropped_after(&chunks, def_pc, d_slot) {
                load_pool_chunks.retain(|&(p, _)| p != def_pc);
                chunks[def_pc] = if was_owned {
                    vec![(Instr::Drop { src: self_slot }, spans[def_pc])]
                } else {
                    Vec::new()
                };
                delete_slot_drops(&mut chunks, d_slot);
            }
        }
        for &(def_pc, d_slot, _, _, _) in &runtime_dict_defs {
            if matches!(
                chunks[def_pc].as_slice(),
                [(Instr::Project { object, .. }, _)] if *object == self_slot
            ) && slot_only_dropped_after(&chunks, def_pc, d_slot)
            {
                chunks[def_pc].clear();
                delete_slot_drops(&mut chunks, d_slot);
            }
        }

        let mut extra_fixes = Vec::new();
        let mut cursor = 0usize;
        for (old_pc, chunk) in chunks.iter().enumerate() {
            if let Some(&(_, lp_off)) = load_pool_chunks.iter().find(|&&(p, _)| p == old_pc) {
                extra_fixes.push((cursor + lp_off, old_pc + 1));
            }
            cursor += chunk.len();
        }

        let (new_instrs, new_spans) = rewrite_with_pc_map(chunks, &extra_fixes);
        Some((
            CompiledFunction {
                params: base_func.params,
                slots: next_slot,
                instructions: new_instrs,
                spans: new_spans,
                reserve: None,
                block_len: Box::new([]),
                debug: base_func.debug,
            },
            extra_guards,
        ))
    }

    fn specialize_const_val(
        &mut self,
        prepared: &mut Prepared,
        val: &ConstVal,
        depth: usize,
        extra_guards: &mut GuardSet,
    ) -> ConstVal {
        if depth > MAX_SPEC_DEPTH {
            return val.clone();
        }
        if let ConstVal::Closure { code, captures } = val
            && !captures.is_empty()
            && !val.contains_aggregate()
        {
            let cap_specs: Vec<CapSpec> = captures
                .iter()
                .map(|c| {
                    let c_spec = self.specialize_const_val(prepared, c, depth + 1, extra_guards);
                    let pv = self.interner.intern_val(&c_spec, &[]);
                    CapSpec::Known(c_spec, pv)
                })
                .collect();
            if let Some((spec_code, sub_guards)) =
                self.specialize_closure(prepared, *code, &cap_specs, &[], depth)
            {
                extra_guards.extend(sub_guards);
                return ConstVal::Closure {
                    code: spec_code,
                    captures: Vec::new(),
                };
            }
        }
        val.clone()
    }

    fn eval_known_method(
        &mut self,
        prepared: &Prepared,
        recv_cv: &ConstVal,
        field: usize,
    ) -> Option<(ConstVal, GuardSet)> {
        let mut regs = vec![Some(recv_cv.clone()), None];
        let mut guards = BTreeSet::new();
        let mut dict_ops = false;
        let mut ctx = EvalCtx {
            prepared,
            global_cache: &mut self.global_cache,
            active_globals: BTreeSet::new(),
            steps: 0,
        };
        ctx.step_pure_instr(
            &Instr::Method {
                dst: 1,
                dictionary: 0,
                field,
            },
            &mut regs,
            &mut guards,
            &mut dict_ops,
            0,
        )?;
        Some((regs[1].take()?, guards))
    }

    fn try_specialize_inner_closure(
        &mut self,
        prepared: &mut Prepared,
        dst: usize,
        inner_code: usize,
        inner_caps: &[usize],
        known_entry: &BTreeMap<usize, ConstVal>,
        depth: usize,
    ) -> Option<(Instr, GuardSet)> {
        let mut cap_specs = Vec::with_capacity(inner_caps.len());
        let mut kept_indices = Vec::new();
        let mut kept_slots = Vec::new();
        let mut runtime_orig_caps = BTreeSet::new();
        let mut any_known = false;

        for (orig_idx, &slot) in inner_caps.iter().enumerate() {
            if let Some(cv) = known_entry.get(&slot)
                && !cv.contains_aggregate()
            {
                let pv = self.interner.intern_val(cv, &[]);
                cap_specs.push(CapSpec::Known(cv.clone(), pv));
                any_known = true;
            } else {
                let k_idx = kept_indices.len();
                kept_indices.push(orig_idx);
                kept_slots.push(slot);
                runtime_orig_caps.insert(orig_idx);
                cap_specs.push(CapSpec::Runtime(k_idx));
            }
        }

        let hoisted = find_hoistable_methods(
            &prepared.functions[inner_code],
            &runtime_orig_caps,
            &self.only_getter_fields,
        );
        if !any_known && hoisted.is_empty() {
            return None;
        }

        let (spec_code, sub_guards) =
            self.specialize_closure(prepared, inner_code, &cap_specs, &hoisted, depth)?;
        let instr = if hoisted.is_empty() {
            Instr::Closure {
                dst,
                code: spec_code,
                captures: kept_slots,
            }
        } else {
            Instr::ClosureSpec(Box::new(ClosureSpecOp {
                dst,
                base_code: inner_code,
                spec_code,
                captures: inner_caps.to_vec(),
                guard_globals: Vec::new(),
                kept_captures: kept_indices,
                hoisted,
                hit_pc: 0,
            }))
        };
        Some((instr, sub_guards))
    }
}

fn rewrite_hoisted_methods(
    chunks: &mut [Vec<(Instr, Option<MemorySpan>)>],
    spans: &[Option<MemorySpan>],
    entry_end: usize,
    self_slot: usize,
    kept_count: usize,
    hoisted: &[(usize, usize)],
    runtime_dict_defs: &[(usize, usize, usize, usize, bool)],
) {
    for &(def_pc, d_slot, orig_cap, kept_idx, was_owned) in runtime_dict_defs {
        let mut method_pcs = Vec::new();
        for (m_pc, chunk) in chunks.iter().enumerate().take(entry_end).skip(def_pc + 1) {
            if let [
                (
                    Instr::Method {
                        dst: m_slot,
                        dictionary,
                        field: fid,
                    },
                    _,
                ),
            ] = chunk.as_slice()
                && *dictionary == d_slot
                && let Some(h_pos) = hoisted.iter().position(|&p| p == (orig_cap, *fid))
            {
                method_pcs.push((m_pc, *m_slot, kept_count + h_pos));
            }
        }
        if method_pcs.is_empty() {
            continue;
        }
        if was_owned {
            chunks[def_pc] = vec![(
                Instr::Project {
                    dst: d_slot,
                    object: self_slot,
                    field: kept_idx,
                },
                spans[def_pc],
            )];
        }
        let last_idx = method_pcs.len() - 1;
        for (idx, &(m_pc, m_slot, h_cap_idx)) in method_pcs.iter().enumerate() {
            let proj = if was_owned && idx == last_idx {
                Instr::ProjectOwned {
                    dst: m_slot,
                    object: self_slot,
                    field: h_cap_idx,
                }
            } else {
                Instr::Project {
                    dst: m_slot,
                    object: self_slot,
                    field: h_cap_idx,
                }
            };
            chunks[m_pc] = vec![(proj, spans[m_pc])];
        }
    }
}

fn slot_only_dropped_after(
    chunks: &[Vec<(Instr, Option<MemorySpan>)>],
    def_pc: usize,
    slot: usize,
) -> bool {
    for (pc, chunk) in chunks.iter().enumerate() {
        if pc == def_pc {
            continue;
        }
        for (instr, _) in chunk {
            if instr_writes_slot(instr, slot) {
                return false;
            }
            if instr_reads_slot(instr, slot)
                && !matches!(instr, Instr::Drop { src } if *src == slot)
            {
                return false;
            }
        }
    }
    true
}

fn delete_slot_drops(chunks: &mut [Vec<(Instr, Option<MemorySpan>)>], slot: usize) {
    for chunk in chunks.iter_mut() {
        chunk.retain(|(instr, _)| !matches!(instr, Instr::Drop { src } if *src == slot));
    }
}
