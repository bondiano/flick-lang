//! Guarded multi-field owned unpacking (`Instr::UnpackOwned`) and in-place
//! constructor retagging (`UnpackOwned` + `Reuse`) (`#981` Commit 4, part 2).

use std::collections::{BTreeMap, BTreeSet};
use std::mem;

use flick_core::ir::memory::{MemorySpan, ValueRep};
use flick_core::ir::{Pat, Rep};

use super::opcode::{Instr, PoolNodeKind, Prepared};
use super::opt_owned_proj::is_safe_intervening;
use super::opt_pc::{
    collect_jump_targets, compute_fallback_pcs, is_block_end, rewrite_with_pc_map,
};
use super::opt_slots::{instr_reads_slot, instr_writes_slot};

type UnpackChain = (usize, Vec<(usize, usize)>, bool);

pub(super) fn optimize_unpack_and_retag(prepared: &mut Prepared) {
    let closure_codes = collect_closure_like_codes(prepared);
    for func_idx in 0..prepared.functions.len() {
        let self_slot = if closure_codes.contains(&func_idx) {
            prepared.functions[func_idx].params.first().copied()
        } else {
            None
        };
        rewrite_unpack_in_function(prepared, func_idx, self_slot);
    }
}

fn collect_closure_like_codes(prepared: &Prepared) -> BTreeSet<usize> {
    let mut codes = BTreeSet::new();
    for entry in &prepared.dict_pool {
        if let PoolNodeKind::Closure { code, .. } = &entry.kind {
            codes.insert(*code);
        }
    }
    for func in &prepared.functions {
        for instr in &func.instructions {
            match instr {
                Instr::Closure { code, .. }
                | Instr::Task { code, .. }
                | Instr::GenerateLazy { code, .. } => {
                    codes.insert(*code);
                }
                Instr::ClosureSpec(op) => {
                    codes.insert(op.base_code);
                    codes.insert(op.spec_code);
                }
                _ => {}
            }
        }
    }
    codes
}

#[allow(clippy::too_many_lines)]
fn rewrite_unpack_in_function(prepared: &mut Prepared, func_idx: usize, self_slot: Option<usize>) {
    let instrs = prepared.functions[func_idx].instructions.clone();
    let spans = prepared.functions[func_idx].spans.clone();
    let len = instrs.len();
    if len < 2 {
        return;
    }

    let jump_targets = collect_jump_targets(&instrs);
    let fallback_pcs = compute_fallback_pcs(&instrs);
    let in_degree = compute_jump_in_degree(&instrs, len);
    let mut closure_slots: BTreeSet<usize> = self_slot.into_iter().collect();
    for instr in &instrs {
        if let Instr::Closure { dst, .. } = instr {
            closure_slots.insert(*dst);
        } else if let Instr::ClosureSpec(op) = instr {
            closure_slots.insert(op.dst);
        }
    }
    let mut entry_arity: BTreeMap<usize, (usize, usize)> = BTreeMap::new();
    for instr in &instrs {
        if let Instr::MatchBranch {
            object,
            pattern,
            then_pc,
            else_pc,
        } = instr
            && let Pat::Con(con, subs) = pattern.as_ref()
            && matches!(con.rep, Rep::Tagged)
            && then_pc != else_pc
            && subs.iter().all(|p| matches!(p, Pat::Wild | Pat::Bind(_)))
            && in_degree[*then_pc] == 1
            && (*then_pc == 0 || is_block_end(&instrs[*then_pc - 1]))
        {
            entry_arity.insert(*then_pc, (*object, subs.len()));
        }
    }

    let mut next_slot = prepared.functions[func_idx].slots;
    let mut replacements: Vec<Vec<(Instr, Option<MemorySpan>)>> = instrs
        .iter()
        .cloned()
        .zip(spans.iter().copied())
        .map(|x| vec![x])
        .collect();
    let mut extra_fixes: Vec<(usize, usize)> = Vec::new();
    let mut retagged_constructs: BTreeMap<usize, usize> = BTreeMap::new();
    let mut live_arity: BTreeMap<usize, usize> = BTreeMap::new();
    let mut changed = false;

    let mut pc = 0usize;
    while pc < len {
        if jump_targets.contains(&pc) {
            live_arity.clear();
            if let Some(&(obj, ar)) = entry_arity.get(&pc) {
                live_arity.insert(obj, ar);
            }
        }
        if let Some(&tok_slot) = retagged_constructs.get(&pc) {
            if let Instr::Construct {
                dst,
                tag,
                fields,
                dicts,
                layout,
                ..
            } = &instrs[pc]
            {
                replacements[pc] = vec![(
                    Instr::Reuse {
                        dst: *dst,
                        object: tok_slot,
                        tag: *tag,
                        fields: fields.clone(),
                        dicts: dicts.clone(),
                        layout: layout.clone(),
                    },
                    spans[pc],
                )];
            }
            step_live_arity(&instrs[pc], &mut live_arity);
            pc += 1;
            continue;
        }

        if !fallback_pcs[pc]
            && let Some(span) = match_unpack_chain(&instrs, pc, &jump_targets, &retagged_constructs)
            && !closure_slots.contains(&span.obj)
        {
            let UnpackSpan {
                obj,
                dsts,
                end_pc,
                existing_reuse,
            } = span;
            let retag_pc = if existing_reuse.is_none() {
                live_arity
                    .get(&obj)
                    .filter(|_| dsts.iter().all(|&(_, d)| d != obj))
                    .and_then(|&arity| {
                        find_retag_construct(
                            prepared,
                            &instrs,
                            end_pc,
                            arity,
                            &jump_targets,
                            &retagged_constructs,
                        )
                    })
            } else {
                None
            };

            if let Some(c_pc) = retag_pc {
                let tok_slot = next_slot;
                next_slot += 1;
                let mut chunk = Vec::with_capacity(2 + dsts.len());
                chunk.push((
                    Instr::UnpackOwned {
                        object: obj,
                        reuse_dst: Some(tok_slot),
                        dsts: dsts.clone(),
                        hit_pc: 0,
                    },
                    spans[pc],
                ));
                for &(f_idx, d_slot) in &dsts {
                    chunk.push((
                        Instr::Project {
                            dst: d_slot,
                            object: obj,
                            field: f_idx,
                        },
                        spans[pc],
                    ));
                }
                chunk.push((
                    Instr::DropReuse {
                        dst: tok_slot,
                        object: obj,
                    },
                    spans[end_pc],
                ));
                replacements[pc] = chunk;
                for item in replacements.iter_mut().take(end_pc + 1).skip(pc + 1) {
                    item.clear();
                }
                extra_fixes.push((pc, end_pc + 1));
                retagged_constructs.insert(c_pc, tok_slot);
                live_arity.remove(&obj);
                for &(_, d) in &dsts {
                    live_arity.remove(&d);
                }
                changed = true;
                pc = end_pc + 1;
                continue;
            } else if existing_reuse.is_some() && !dsts.is_empty() || dsts.len() >= 2 {
                let mut chunk = vec![
                    (
                        Instr::UnpackOwned {
                            object: obj,
                            reuse_dst: existing_reuse,
                            dsts: dsts.clone(),
                            hit_pc: 0,
                        },
                        spans[pc],
                    ),
                    (instrs[pc].clone(), spans[pc]),
                ];
                // Keep `pc + 1 ..= end_pc` in place as fallback.
                replacements[pc] = mem::take(&mut chunk);
                extra_fixes.push((pc, end_pc + 1));
                live_arity.remove(&obj);
                for &(_, d) in &dsts {
                    live_arity.remove(&d);
                }
                changed = true;
                pc = end_pc + 1;
                continue;
            }
        }

        step_live_arity(&instrs[pc], &mut live_arity);
        pc += 1;
    }

    if !changed {
        return;
    }

    // Map `extra_fixes` from `(old_pc_of_unpack, old_hit_pc)` to `(new_idx, old_hit_pc)`.
    let mut cur_new = 0usize;
    let mut new_start_of_old = vec![0usize; len];
    for (old_p, ch) in replacements.iter().enumerate() {
        new_start_of_old[old_p] = cur_new;
        cur_new += ch.len();
    }
    let mapped_fixes: Vec<(usize, usize)> = extra_fixes
        .into_iter()
        .map(|(old_u, old_hit)| (new_start_of_old[old_u], old_hit))
        .collect();

    let (new_instrs, new_spans) = rewrite_with_pc_map(replacements, &mapped_fixes);
    let func = &mut prepared.functions[func_idx];
    func.instructions = new_instrs;
    func.spans = new_spans;
    func.slots = next_slot;
}

struct UnpackSpan {
    obj: usize,
    dsts: Vec<(usize, usize)>,
    end_pc: usize,
    existing_reuse: Option<usize>,
}

fn match_unpack_chain(
    instrs: &[Instr],
    start_pc: usize,
    jump_targets: &BTreeSet<usize>,
    retagged: &BTreeMap<usize, usize>,
) -> Option<UnpackSpan> {
    if retagged.contains_key(&start_pc) {
        return None;
    }
    let (obj, mut dsts, finished): UnpackChain = match &instrs[start_pc] {
        Instr::Project { dst, object, field } if dst != object => {
            (*object, vec![(*field, *dst)], false)
        }
        Instr::ProjectOwned { dst, object, field } => (*object, vec![(*field, *dst)], true),
        Instr::Drop { src } => (*src, Vec::new(), true),
        _ => return None,
    };
    if finished {
        return Some(UnpackSpan {
            obj,
            dsts,
            end_pc: start_pc,
            existing_reuse: None,
        });
    }

    let mut seen_fields: BTreeSet<usize> = dsts.iter().map(|&(f, _)| f).collect();
    let mut seen_dsts: BTreeSet<usize> = dsts.iter().map(|&(_, d)| d).collect();
    let mut p = start_pc + 1;
    while p < instrs.len() && !jump_targets.contains(&p) && !retagged.contains_key(&p) {
        match &instrs[p] {
            Instr::Project { dst, object, field } if *object == obj && *dst != obj => {
                if !seen_fields.insert(*field) || !seen_dsts.insert(*dst) {
                    return None;
                }
                dsts.push((*field, *dst));
                p += 1;
            }
            Instr::ProjectOwned { dst, object, field } if *object == obj => {
                if !seen_fields.insert(*field) || !seen_dsts.insert(*dst) {
                    return None;
                }
                dsts.push((*field, *dst));
                return Some(UnpackSpan {
                    obj,
                    dsts,
                    end_pc: p,
                    existing_reuse: None,
                });
            }
            Instr::Drop { src } if *src == obj => {
                return Some(UnpackSpan {
                    obj,
                    dsts,
                    end_pc: p,
                    existing_reuse: None,
                });
            }
            Instr::DropReuse { dst, object } if *object == obj && !seen_dsts.contains(dst) => {
                return Some(UnpackSpan {
                    obj,
                    dsts,
                    end_pc: p,
                    existing_reuse: Some(*dst),
                });
            }
            _ => return None,
        }
    }
    None
}

fn find_retag_construct(
    prepared: &Prepared,
    instrs: &[Instr],
    end_proj_pc: usize,
    arity: usize,
    jump_targets: &BTreeSet<usize>,
    retagged: &BTreeMap<usize, usize>,
) -> Option<usize> {
    if arity == 0 {
        return None;
    }
    let limit = (end_proj_pc + 9).min(instrs.len());
    for (q, ins) in instrs.iter().enumerate().take(limit).skip(end_proj_pc + 1) {
        if jump_targets.contains(&q) || retagged.contains_key(&q) {
            return None;
        }
        if let Instr::Construct {
            tag,
            fields,
            dicts,
            rep: ValueRep::Cell,
            layout: None,
            ..
        } = ins
            && dicts.is_empty()
            && fields.len() == arity
            && prepared.tags.get(*tag).is_some_and(|t| !t.starts_with('$'))
        {
            return Some(q);
        }
        if !is_safe_intervening(ins) {
            return None;
        }
    }
    None
}

fn step_live_arity(instr: &Instr, live: &mut BTreeMap<usize, usize>) {
    if is_block_end(instr) {
        live.clear();
        return;
    }
    if matches!(instr, Instr::Drop { .. } | Instr::ProjectOwned { .. }) {
        let keys: Vec<usize> = live
            .keys()
            .copied()
            .filter(|&s| instr_reads_slot(instr, s))
            .collect();
        for k in keys {
            live.remove(&k);
        }
    }
    let written: Vec<usize> = live
        .keys()
        .copied()
        .filter(|&s| instr_writes_slot(instr, s))
        .collect();
    for k in written {
        live.remove(&k);
    }
}

fn compute_jump_in_degree(instrs: &[Instr], len: usize) -> Vec<usize> {
    let mut deg = vec![0usize; len + 1];
    let mut add = |t: usize| {
        if t <= len {
            deg[t] += 1;
        }
    };
    for instr in instrs {
        match instr {
            Instr::Branch {
                then_pc, else_pc, ..
            }
            | Instr::CompareBranch {
                then_pc, else_pc, ..
            }
            | Instr::MatchBranch {
                then_pc, else_pc, ..
            } => {
                add(*then_pc);
                add(*else_pc);
            }
            Instr::LoadPool { hit_pc, .. } | Instr::UnpackOwned { hit_pc, .. } => add(*hit_pc),
            Instr::ClosureSpec(op) if op.hit_pc != 0 => add(op.hit_pc),
            Instr::TryCall(op) => add(op.hit_pc),
            Instr::CallDirect(op) | Instr::TailCallDirect(op) => add(op.hit_pc),
            Instr::Jump { target }
            | Instr::GuardInlined {
                miss_pc: target, ..
            } => add(*target),
            _ => {}
        }
    }
    deg
}
