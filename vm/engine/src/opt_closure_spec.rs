//! Closure specialization for known static/pooled captures and hoisted
//! dictionary entries (`#981` Commit 2).
//!
//! Lean soundness lemmas: `Flick.Bytecode.specializeClosures_sim` and
//! `Flick.Bytecode.specializeClosures_translate_correct` in
//! `formal/Formal/Bytecode/Opt/ClosureSpec.lean`.

use std::collections::{BTreeMap, BTreeSet};
use std::mem;
use std::sync::atomic::{AtomicU32, Ordering};

use flick_core::ir::memory::{CodeId, MemorySpan};

use super::opcode::{
    ClosureSpecOp, Immediate, Instr, PoolNodeKind, PoolVal, Prepared, SpecCaptureSource, SpecRecipe,
};
use super::opt_closure_hoist::{
    can_specialize_self_param, collect_only_getter_fields, find_hoistable_methods,
    pool_entry_to_const, pool_val_to_const,
};
use super::opt_const_eval::{ConstVal, GlobalEvalCache, GuardSet, PoolInterner};
use super::opt_pc::is_block_end;
use super::opt_slots::{collect_branch_targets, instr_reads_slot, instr_writes_slot};
use super::opt_synth::{MAX_SPEC_FUNCTIONS, can_synth};

const DET_SYNTH_CODE_BASE: CodeId = 0x8000_0000;
static SESSION_SYNTH_CODE_NEXT: AtomicU32 = AtomicU32::new(0x9000_0000);
pub(super) const MAX_SPEC_DEPTH: usize = 8;

#[derive(Clone)]
pub(super) enum CapSpec {
    Runtime(usize),
    Known(ConstVal, PoolVal),
}

struct CachedSpec {
    base_code: usize,
    caps: Vec<Option<PoolVal>>,
    hoisted: Vec<(usize, usize)>,
    spec_code: usize,
    extra_guards: GuardSet,
}

type ActiveSpecKey = (usize, Vec<Option<PoolVal>>, Vec<(usize, usize)>);

pub(super) struct SpecEngine {
    pub(super) interner: PoolInterner,
    pub(super) global_cache: GlobalEvalCache,
    pub(super) only_getter_fields: BTreeSet<usize>,
    cache: Vec<CachedSpec>,
    active: Vec<ActiveSpecKey>,
    session_mode: bool,
    next_det_code: CodeId,
    created: usize,
}

fn imm_bits_eq(a: Immediate, b: Immediate) -> bool {
    match (a, b) {
        (Immediate::Float(x), Immediate::Float(y)) => x.to_bits() == y.to_bits(),
        (Immediate::Float32(x), Immediate::Float32(y)) => x.to_bits() == y.to_bits(),
        _ => a == b,
    }
}

fn pool_val_bits_eq(a: &PoolVal, b: &PoolVal) -> bool {
    match (a, b) {
        (PoolVal::Immediate(x), PoolVal::Immediate(y)) => imm_bits_eq(*x, *y),
        _ => a == b,
    }
}

fn caps_key_eq(a: &[Option<PoolVal>], b: &[Option<PoolVal>]) -> bool {
    a.len() == b.len()
        && a.iter().zip(b).all(|(x, y)| match (x, y) {
            (None, None) => true,
            (Some(px), Some(py)) => pool_val_bits_eq(px, py),
            _ => false,
        })
}

/// Runs closure specialization across `prepared.dict_pool` and `prepared.functions`.
pub(super) fn optimize_closure_specs(prepared: &mut Prepared, session_mode: bool) {
    let max_ir = prepared.ir_codes.iter().copied().max().unwrap_or(0);
    let next_det_code = max_ir.saturating_add(1).max(DET_SYNTH_CODE_BASE);
    let pool = mem::take(&mut prepared.dict_pool);
    let only_getter_fields = collect_only_getter_fields(prepared, &pool);
    let mut engine = SpecEngine {
        interner: PoolInterner::new(pool),
        global_cache: GlobalEvalCache::new(),
        only_getter_fields,
        cache: Vec::new(),
        active: Vec::new(),
        session_mode,
        next_det_code,
        created: 0,
    };

    let orig_fn_count = prepared.functions.len();
    engine.specialize_pool_closures(prepared);
    for code in 0..orig_fn_count {
        if let Some((new_instrs, new_spans)) = engine.rewrite_caller_function(prepared, code) {
            prepared.functions[code].instructions = new_instrs;
            prepared.functions[code].spans = new_spans;
        }
    }

    prepared.dict_pool = engine.interner.entries;
}

impl SpecEngine {
    fn alloc_synth_ir_code(&mut self) -> CodeId {
        if self.session_mode {
            SESSION_SYNTH_CODE_NEXT.fetch_add(1, Ordering::Relaxed)
        } else {
            let id = self.next_det_code;
            self.next_det_code = self.next_det_code.saturating_add(1);
            id
        }
    }

    fn specialize_pool_closures(&mut self, prepared: &mut Prepared) {
        let mut upgraded_static: BTreeMap<usize, (usize, GuardSet)> = BTreeMap::new();
        let pool_len = self.interner.entries.len();
        for id in 0..pool_len {
            let mut inherited_guards = BTreeSet::new();
            let upgrade_pv =
                |pv: &mut PoolVal, map: &BTreeMap<usize, (usize, GuardSet)>, inh: &mut GuardSet| {
                    if let PoolVal::Node(cid) = pv
                        && let Some((sc, g)) = map.get(cid)
                    {
                        *pv = PoolVal::StaticClosure(*sc);
                        inh.extend(g.iter().copied());
                    }
                };
            match &mut self.interner.entries[id].kind {
                PoolNodeKind::Closure { captures, .. } => {
                    for c in captures {
                        upgrade_pv(c, &upgraded_static, &mut inherited_guards);
                    }
                }
                PoolNodeKind::Dictionary { entries } => {
                    for (_, _, v) in entries {
                        upgrade_pv(v, &upgraded_static, &mut inherited_guards);
                    }
                }
                PoolNodeKind::Tagged { fields, dicts, .. } => {
                    for v in fields.iter_mut().chain(dicts.iter_mut()) {
                        upgrade_pv(v, &upgraded_static, &mut inherited_guards);
                    }
                }
                PoolNodeKind::Record { fields } => {
                    for (_, v) in fields {
                        upgrade_pv(v, &upgraded_static, &mut inherited_guards);
                    }
                }
            }
            extend_guard_vec(
                &mut self.interner.entries[id].guard_globals,
                &inherited_guards,
            );

            let PoolNodeKind::Closure { code, captures } = self.interner.entries[id].kind.clone()
            else {
                continue;
            };
            if captures.is_empty() {
                continue;
            }
            let mut cap_specs = Vec::with_capacity(captures.len());
            let mut all_ok = true;
            for pv in &captures {
                if let Some(cv) = pool_val_to_const(&self.interner.entries, pv)
                    && !cv.contains_aggregate()
                {
                    cap_specs.push(CapSpec::Known(cv, pv.clone()));
                } else {
                    all_ok = false;
                    break;
                }
            }
            if !all_ok {
                continue;
            }
            if let Some((spec_code, mut extra_guards)) =
                self.specialize_closure(prepared, code, &cap_specs, &[], 0)
            {
                extend_guard_vec(&mut self.interner.entries[id].guard_globals, &extra_guards);
                extra_guards.extend(self.interner.entries[id].guard_globals.iter().copied());
                self.interner.entries[id].kind = PoolNodeKind::Closure {
                    code: spec_code,
                    captures: Vec::new(),
                };
                upgraded_static.insert(id, (spec_code, extra_guards));
            }
        }
    }

    #[allow(clippy::too_many_lines)]
    fn rewrite_caller_function(
        &mut self,
        prepared: &mut Prepared,
        code: usize,
    ) -> Option<(Vec<Instr>, Vec<Option<MemorySpan>>)> {
        let instrs = prepared.functions[code].instructions.clone();
        let spans = prepared.functions[code].spans.clone();
        let slots_len = prepared.functions[code].slots;
        let branch_targets = collect_branch_targets(&instrs);

        let mut known_slots: BTreeMap<usize, (ConstVal, GuardSet)> = BTreeMap::new();
        let mut changed = false;
        let mut out_instrs = instrs.clone();

        let mut pc = 0usize;
        while pc < instrs.len() {
            if pc > 0 && branch_targets.contains(&pc) {
                known_slots.clear();
            }
            if is_block_end(&instrs[pc]) {
                known_slots.clear();
                pc += 1;
                continue;
            }

            if let Instr::LoadPool {
                dst,
                pool_id,
                hit_pc,
            } = &instrs[pc]
                && !(pc + 1..=*hit_pc).any(|p| branch_targets.contains(&p))
            {
                if let Some(cv) = pool_entry_to_const(&self.interner.entries, *pool_id) {
                    let guards: GuardSet = self.interner.entries[*pool_id]
                        .guard_globals
                        .iter()
                        .copied()
                        .collect();
                    known_slots.insert(*dst, (cv, guards));
                } else {
                    known_slots.remove(dst);
                }
                pc = *hit_pc;
                continue;
            }

            match &instrs[pc] {
                Instr::Literal { dst, value } => {
                    known_slots.insert(*dst, (ConstVal::Immediate(*value), BTreeSet::new()));
                    pc += 1;
                    continue;
                }
                Instr::String { dst, value } => {
                    known_slots.insert(*dst, (ConstVal::String(value.clone()), BTreeSet::new()));
                    pc += 1;
                    continue;
                }
                Instr::Dup { src, dst } => {
                    if let Some(v) = known_slots.get(src).cloned() {
                        known_slots.insert(*dst, v);
                    } else {
                        known_slots.remove(dst);
                    }
                    pc += 1;
                    continue;
                }
                Instr::Closure {
                    dst,
                    code: target,
                    captures,
                } => {
                    if captures.is_empty() {
                        known_slots.insert(
                            *dst,
                            (
                                ConstVal::Closure {
                                    code: *target,
                                    captures: Vec::new(),
                                },
                                BTreeSet::new(),
                            ),
                        );
                        pc += 1;
                        continue;
                    }
                    if let Some(rewritten) = self.try_rewrite_closure_site(
                        prepared,
                        *dst,
                        *target,
                        captures,
                        &known_slots,
                    ) {
                        for s in captures {
                            known_slots.remove(s);
                        }
                        known_slots.remove(dst);
                        out_instrs[pc] = rewritten;
                        changed = true;
                        pc += 1;
                        continue;
                    }
                }
                _ => {}
            }

            for s in 0..slots_len {
                if instr_writes_slot(&instrs[pc], s) || instr_reads_slot(&instrs[pc], s) {
                    known_slots.remove(&s);
                }
            }
            pc += 1;
        }

        changed.then_some((out_instrs, spans))
    }

    fn try_rewrite_closure_site(
        &mut self,
        prepared: &mut Prepared,
        dst: usize,
        target: usize,
        captures: &[usize],
        known_slots: &BTreeMap<usize, (ConstVal, GuardSet)>,
    ) -> Option<Instr> {
        let mut cap_specs = Vec::with_capacity(captures.len());
        let mut kept_captures = Vec::new();
        let mut runtime_orig_caps = BTreeSet::new();
        let mut guards = BTreeSet::new();
        let mut any_known = false;

        for (orig_idx, &slot) in captures.iter().enumerate() {
            if let Some((cv, g)) = known_slots.get(&slot)
                && !cv.contains_aggregate()
            {
                let pv = self.interner.intern_val(cv, &[]);
                cap_specs.push(CapSpec::Known(cv.clone(), pv));
                guards.extend(g.iter().copied());
                any_known = true;
            } else {
                let kept_idx = kept_captures.len();
                kept_captures.push(orig_idx);
                runtime_orig_caps.insert(orig_idx);
                cap_specs.push(CapSpec::Runtime(kept_idx));
            }
        }

        let hoisted = find_hoistable_methods(
            &prepared.functions[target],
            &runtime_orig_caps,
            &self.only_getter_fields,
        );
        if !any_known && hoisted.is_empty() {
            return None;
        }

        let (spec_code, extra_guards) =
            self.specialize_closure(prepared, target, &cap_specs, &hoisted, 0)?;
        guards.extend(extra_guards);
        Some(Instr::ClosureSpec(Box::new(ClosureSpecOp {
            dst,
            base_code: target,
            spec_code,
            captures: captures.to_vec(),
            guard_globals: guards.into_iter().collect(),
            kept_captures,
            hoisted,
            hit_pc: 0,
        })))
    }

    pub(super) fn specialize_closure(
        &mut self,
        prepared: &mut Prepared,
        base_code: usize,
        cap_specs: &[CapSpec],
        hoisted: &[(usize, usize)],
        depth: usize,
    ) -> Option<(usize, GuardSet)> {
        if depth > MAX_SPEC_DEPTH || self.created >= MAX_SPEC_FUNCTIONS || !can_synth(prepared, 1) {
            return None;
        }
        if !can_specialize_self_param(&prepared.functions[base_code]) {
            return None;
        }

        let key_caps: Vec<Option<PoolVal>> = cap_specs
            .iter()
            .map(|c| match c {
                CapSpec::Runtime(_) => None,
                CapSpec::Known(_, pv) => Some(pv.clone()),
            })
            .collect();
        if let Some(hit) = self.cache.iter().find(|entry| {
            entry.base_code == base_code
                && entry.hoisted == hoisted
                && caps_key_eq(&entry.caps, &key_caps)
        }) {
            return Some((hit.spec_code, hit.extra_guards.clone()));
        }
        if self.active.iter().any(|(b, kc, h)| {
            *b == base_code && h.as_slice() == hoisted && caps_key_eq(kc, &key_caps)
        }) {
            return None;
        }

        self.active
            .push((base_code, key_caps.clone(), hoisted.to_vec()));
        let built = self.build_specialized_body(prepared, base_code, cap_specs, hoisted, depth);
        self.active.pop();
        let (spec_func, extra_guards) = built?;
        if self.created >= MAX_SPEC_FUNCTIONS || !can_synth(prepared, 1) {
            return None;
        }

        let spec_code = prepared.functions.len();
        let syn_ir_code = self.alloc_synth_ir_code();
        let mut origin = base_code;
        while let Some(&prev) = prepared.spec_origins.get(&origin) {
            origin = prev;
        }
        let base_ir_code = prepared.ir_codes[base_code];
        let base_captures = cap_specs
            .iter()
            .map(|c| match c {
                CapSpec::Runtime(idx) => SpecCaptureSource::Kept(*idx),
                CapSpec::Known(_, pv) => SpecCaptureSource::Pool(pv.clone()),
            })
            .collect();

        prepared.functions.push(spec_func);
        prepared.ir_codes.push(syn_ir_code);
        prepared.code_indices.insert(syn_ir_code, spec_code);
        prepared.spec_origins.insert(spec_code, origin);
        prepared.spec_recipes.insert(
            syn_ir_code,
            SpecRecipe {
                base_ir_code,
                base_captures,
            },
        );
        self.created += 1;
        self.cache.push(CachedSpec {
            base_code,
            caps: key_caps,
            hoisted: hoisted.to_vec(),
            spec_code,
            extra_guards: extra_guards.clone(),
        });
        Some((spec_code, extra_guards))
    }
}

fn extend_guard_vec(vec: &mut Vec<(usize, usize)>, extra: &GuardSet) {
    if extra.is_empty() {
        return;
    }
    let mut set: GuardSet = vec.iter().copied().collect();
    set.extend(extra.iter().copied());
    *vec = set.into_iter().collect();
}
