//! Multi-way tagged constructor switch pass (`#2250`).
//!
//! Collapses linear chains of 2 or more disjoint `Rep::Tagged` wildcard
//! `Instr::MatchBranch` tests on the same scrutinee slot (bridging any
//! intervening non-scrutinee `Instr::Drop`s via drop pads and optionally
//! folding a trailing `Pat::Wild` arm into `default_pc`) into a single
//! `Instr::SwitchTag` instruction dispatched in O(1) over interned tag IDs.

use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::memory::MemorySpan;
use flick_core::ir::{Pat, Rep};

use super::opcode::{CompiledFunction, Instr, Prepared, SwitchTagArm, SwitchTagOp};
use super::opt_join_calls::thread_jumps;
use super::opt_pc::{
    collect_target_counts, compact_reachable, compute_fallback_pcs, rewrite_with_pc_map,
};

/// Folds disjoint tagged constructor `MatchBranch` chains into `Instr::SwitchTag`
/// across all functions in `prepared`.
#[cfg_attr(target_arch = "wasm32", inline(never))]
pub(super) fn optimize_switch_tag(prepared: &mut Prepared) {
    let mut tag_map: BTreeMap<String, usize> = prepared
        .tags
        .iter()
        .enumerate()
        .map(|(i, s)| (s.clone(), i))
        .collect();
    for func in &mut prepared.functions {
        fold_switch_tags_in_fn(func, &mut prepared.tags, &mut tag_map);
    }
}

fn analyze_tagged_wild_con(pat: &Pat) -> Option<(String, usize, usize)> {
    let Pat::Con(con, subs) = pat else {
        return None;
    };
    if !matches!(con.rep, Rep::Tagged)
        || subs.len() != con.arity + con.dicts
        || !subs.iter().all(|p| matches!(p, Pat::Wild))
    {
        return None;
    }
    let full_tag = format!("{}.{}.{}", con.module, con.ty, con.name);
    Some((full_tag, con.arity, con.dicts))
}

struct PlannedArm {
    tag_name: String,
    arity: usize,
    dicts: usize,
    target_pc: usize,
    drops: Vec<usize>,
}

struct SwitchPlan {
    start_pc: usize,
    object: usize,
    arms: Vec<PlannedArm>,
    default_pc: usize,
    default_drops: Vec<usize>,
    chain_pcs: Vec<usize>,
}

#[expect(
    clippy::too_many_lines,
    reason = "linear verifier for multi-arm tagged constructor MatchBranch chains"
)]
fn try_plan_switch(
    instrs: &[Instr],
    start_pc: usize,
    target_counts: &[usize],
    fallback_pcs: &[bool],
    claimed: &[bool],
) -> Option<SwitchPlan> {
    let len = instrs.len();
    if fallback_pcs[start_pc] || claimed[start_pc] {
        return None;
    }
    let Instr::MatchBranch {
        object,
        pattern,
        then_pc,
        else_pc,
    } = &instrs[start_pc]
    else {
        return None;
    };
    let object = *object;
    let (tag0, arity0, dicts0) = analyze_tagged_wild_con(pattern)?;

    let mut seen_tags = BTreeSet::new();
    seen_tags.insert(tag0.clone());

    let mut arms = vec![PlannedArm {
        tag_name: tag0,
        arity: arity0,
        dicts: dicts0,
        target_pc: *then_pc,
        drops: Vec::new(),
    }];
    let mut chain_pcs = vec![start_pc];
    let mut accum_drops: Vec<usize> = Vec::new();
    let mut cur_else = *else_pc;
    let default_pc;
    let mut default_drops: Vec<usize> = Vec::new();

    loop {
        if cur_else >= len
            || target_counts[cur_else] != 1
            || fallback_pcs[cur_else]
            || claimed[cur_else]
            || chain_pcs.contains(&cur_else)
        {
            default_pc = cur_else;
            default_drops.clone_from(&accum_drops);
            break;
        }

        let mut step_drops = Vec::new();
        let mut step_pcs = Vec::new();
        let mut p = cur_else;
        let mut drop_ok = true;
        while let Some(Instr::Drop { src }) = instrs.get(p) {
            if *src == object
                || (p > cur_else && target_counts[p] != 0)
                || fallback_pcs[p]
                || claimed[p]
                || chain_pcs.contains(&p)
                || step_pcs.contains(&p)
            {
                drop_ok = false;
                break;
            }
            step_drops.push(*src);
            step_pcs.push(p);
            p += 1;
        }
        if !drop_ok
            || p >= len
            || (p > cur_else && target_counts[p] != 0)
            || fallback_pcs[p]
            || claimed[p]
            || chain_pcs.contains(&p)
            || step_pcs.contains(&p)
        {
            default_pc = cur_else;
            default_drops.clone_from(&accum_drops);
            break;
        }

        let Instr::MatchBranch {
            object: obj_next,
            pattern: pat_next,
            then_pc: t_next,
            else_pc: e_next,
        } = &instrs[p]
        else {
            default_pc = cur_else;
            default_drops.clone_from(&accum_drops);
            break;
        };
        if *obj_next != object {
            default_pc = cur_else;
            default_drops.clone_from(&accum_drops);
            break;
        }

        if let Some((tag_n, arity_n, dicts_n)) = analyze_tagged_wild_con(pat_next) {
            if !seen_tags.insert(tag_n.clone()) {
                default_pc = cur_else;
                default_drops.clone_from(&accum_drops);
                break;
            }
            accum_drops.extend(step_drops);
            chain_pcs.extend(step_pcs);
            chain_pcs.push(p);
            arms.push(PlannedArm {
                tag_name: tag_n,
                arity: arity_n,
                dicts: dicts_n,
                target_pc: *t_next,
                drops: accum_drops.clone(),
            });
            cur_else = *e_next;
            continue;
        }

        if matches!(pat_next.as_ref(), Pat::Wild) {
            accum_drops.extend(step_drops);
            chain_pcs.extend(step_pcs);
            chain_pcs.push(p);
            default_pc = *t_next;
            default_drops.clone_from(&accum_drops);
            break;
        }

        default_pc = cur_else;
        default_drops.clone_from(&accum_drops);
        break;
    }

    if arms.len() < 2 {
        return None;
    }

    let interior = &chain_pcs[1..];
    if interior.contains(&default_pc) || arms.iter().any(|a| interior.contains(&a.target_pc)) {
        return None;
    }

    Some(SwitchPlan {
        start_pc,
        object,
        arms,
        default_pc,
        default_drops,
        chain_pcs,
    })
}

fn intern_prepared_tag(
    tags: &mut Vec<String>,
    tag_map: &mut BTreeMap<String, usize>,
    name: String,
) -> usize {
    if let Some(&idx) = tag_map.get(&name) {
        return idx;
    }
    let idx = tags.len();
    tags.push(name.clone());
    tag_map.insert(name, idx);
    idx
}

fn emit_pad(
    drops: &[usize],
    target_pc: usize,
    span: Option<MemorySpan>,
    out: &mut Vec<(Instr, Option<MemorySpan>)>,
) -> Option<usize> {
    if drops.is_empty() {
        return None;
    }
    let start_rel = out.len();
    for &src in drops {
        out.push((Instr::Drop { src }, span));
    }
    out.push((Instr::Jump { target: target_pc }, None));
    Some(start_rel)
}

fn fold_switch_tags_in_fn(
    func: &mut CompiledFunction,
    tags: &mut Vec<String>,
    tag_map: &mut BTreeMap<String, usize>,
) {
    let old_len = func.instructions.len();
    if old_len < 2 {
        return;
    }
    let target_counts = collect_target_counts(&func.instructions);
    let fallback_pcs = compute_fallback_pcs(&func.instructions);
    let mut claimed = vec![false; old_len];
    let mut plans = Vec::new();

    for pc in 0..old_len {
        if let Some(plan) = try_plan_switch(
            &func.instructions,
            pc,
            &target_counts,
            &fallback_pcs,
            &claimed,
        ) {
            for &p in &plan.chain_pcs {
                claimed[p] = true;
            }
            plans.push(plan);
        }
    }

    if plans.is_empty() {
        return;
    }

    let mut repls: Vec<Vec<(Instr, Option<MemorySpan>)>> = func
        .instructions
        .iter()
        .zip(&func.spans)
        .map(|(ins, &sp)| vec![(ins.clone(), sp)])
        .collect();
    let mut pad_patches: Vec<(usize, Vec<Option<usize>>, Option<usize>)> =
        Vec::with_capacity(plans.len());

    for plan in plans {
        let sp = func.spans[plan.start_pc];
        let mut switch_arms = Vec::with_capacity(plan.arms.len());
        let mut chunk = vec![(
            Instr::SwitchTag(Box::new(SwitchTagOp {
                object: plan.object,
                arms: Vec::new(),
                default_pc: plan.default_pc,
            })),
            sp,
        )];
        let mut arm_pads = Vec::with_capacity(plan.arms.len());
        for arm in plan.arms {
            let tag = intern_prepared_tag(tags, tag_map, arm.tag_name);
            let pad = emit_pad(&arm.drops, arm.target_pc, sp, &mut chunk);
            arm_pads.push(pad);
            switch_arms.push(SwitchTagArm {
                tag,
                arity: arm.arity,
                dicts: arm.dicts,
                target_pc: arm.target_pc,
            });
        }
        let default_pad = emit_pad(&plan.default_drops, plan.default_pc, sp, &mut chunk);
        if let Instr::SwitchTag(op) = &mut chunk[0].0 {
            op.arms = switch_arms;
        }
        repls[plan.start_pc] = chunk;
        pad_patches.push((plan.start_pc, arm_pads, default_pad));
    }

    let mut starts = Vec::with_capacity(old_len);
    let mut cursor = 0usize;
    for chunk in &repls {
        starts.push(cursor);
        cursor += chunk.len();
    }

    let (mut new_instrs, new_spans) = rewrite_with_pc_map(repls, &[]);
    for (start_pc, arm_pads, default_pad) in pad_patches {
        let base = starts[start_pc];
        if let Instr::SwitchTag(op) = &mut new_instrs[base] {
            for (arm, pad) in op.arms.iter_mut().zip(arm_pads) {
                if let Some(rel) = pad {
                    arm.target_pc = base + rel;
                }
            }
            if let Some(rel) = default_pad {
                op.default_pc = base + rel;
            }
        }
    }

    thread_jumps(&mut new_instrs);
    func.instructions = new_instrs;
    func.spans = new_spans;
    compact_reachable(func);
}
