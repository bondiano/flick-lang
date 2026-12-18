//! Fused list-iterator advancement and pattern-binding pass (`#2112`).
//!
//! Rewrites `SeqNext` immediately followed by `Match(Some($each.elem))` (and,
//! for irrefutable `Pat::Bind` or `Pat::Wild` loop patterns, the inner pattern
//! match as well) into [`Instr::SeqNextBranch`], preserving the original
//! `SeqNext` chain at `fallback_pc` for resumable generators and guard-fail.
//!
//! Soundness of the fused `SeqNextBranch` rewrite (`Flick.Bytecode.seqNext_sim`,
//! `Flick.Bytecode.optimizeAll_sim`) is proved in Lean in
//! `formal/Formal/Bytecode/Opt/SeqNext.lean`.

use std::collections::BTreeSet;

use flick_core::ir::Pat;
use flick_core::ir::memory::MemorySpan;

use super::opcode::{CompiledFunction, Instr, Prepared};
use super::opt_join_calls::thread_jumps;
use super::opt_list_get::{
    emit_drop_pad, is_some_bind, scan_drop_opt_prefix, scan_else_none_arm, scan_some_bind_prefix,
};
use super::opt_pc::{
    collect_jump_targets, compute_fallback_pcs, rewrite_with_pc_map, slot_dead_from_pcs,
};
use super::opt_slots::{instr_reads_slot, instr_writes_slot};

#[cfg_attr(target_arch = "wasm32", inline(never))]
pub(super) fn optimize_seq_next(prepared: &mut Prepared) {
    for func in &mut prepared.functions {
        fuse_seq_next_in_function(func);
    }
}

struct SeqNextPlan {
    seq_pc: usize,
    match_pc: usize,
    dst: Option<usize>,
    iterator: usize,
    some_drops: Vec<usize>,
    some_body_pc: usize,
    none_drops: Vec<usize>,
    none_body_pc: usize,
}

fn is_commutable_prefix_instr(ins: &Instr, next: usize, iterator: usize) -> bool {
    matches!(
        ins,
        Instr::Dup { .. } | Instr::Move { .. } | Instr::Literal { .. } | Instr::Drop { .. }
    ) && !instr_reads_slot(ins, next)
        && !instr_writes_slot(ins, next)
        && !instr_reads_slot(ins, iterator)
        && !instr_writes_slot(ins, iterator)
}

/// Matches `Match(m, obj, pred)` followed by optional `Drop(obj)`, `Project(f, m, 0)`,
/// and `Branch(f, then_pc, else_pc)`. Returns `(m, f, dropped_obj_early, then_pc, else_pc)`.
fn match_bind_branch(
    instrs: &[Instr],
    pc: usize,
    obj: usize,
    jump_targets: &BTreeSet<usize>,
    pat_ok: impl FnOnce(&Pat) -> bool,
) -> Option<(usize, usize, bool, usize, usize)> {
    let Instr::Match {
        dst: m,
        object,
        pattern,
    } = instrs.get(pc)?
    else {
        return None;
    };
    if *object != obj || !pat_ok(pattern) {
        return None;
    }
    let mut cur = pc + 1;
    let mut dropped_early = false;
    if let Some(Instr::Drop { src }) = instrs.get(cur)
        && *src == obj
        && !jump_targets.contains(&cur)
    {
        dropped_early = true;
        cur += 1;
    }
    if cur + 1 >= instrs.len() || jump_targets.contains(&cur) || jump_targets.contains(&(cur + 1)) {
        return None;
    }
    let Instr::Project {
        dst: flag,
        object: m2,
        field: 0,
    } = instrs[cur]
    else {
        return None;
    };
    let Instr::Branch {
        condition: f2,
        then_pc,
        else_pc,
    } = instrs[cur + 1]
    else {
        return None;
    };
    if m2 != *m || f2 != flag {
        return None;
    }
    Some((*m, flag, dropped_early, then_pc, else_pc))
}

/// Scans `then_pc` after `Match(m, obj, ...)`: extracts `ProjectOwned(dst, m, 1)`
/// and drops `obj` unless `dropped_early` already dropped it before `Branch`.
fn scan_bind_then_arm(
    instrs: &[Instr],
    mut pc: usize,
    obj: usize,
    m_slot: usize,
    dropped_early: bool,
) -> Option<(usize, Vec<usize>, usize)> {
    if !dropped_early {
        return scan_some_bind_prefix(instrs, pc, obj, m_slot);
    }
    let mut drops = Vec::new();
    while pc < instrs.len() {
        match instrs[pc] {
            Instr::Drop { src } if src != m_slot && src != obj => {
                drops.push(src);
                pc += 1;
            }
            Instr::ProjectOwned {
                dst,
                object,
                field: 1,
            } if object == m_slot => {
                return (!drops.contains(&dst)).then_some((dst, drops, pc + 1));
            }
            _ => return None,
        }
    }
    None
}

/// Scans `else_pc` after `Match(m, obj, Some(_))`: collects drops until `m`
/// (and `obj`, unless `dropped_early`) have been dropped.
fn scan_none_else_arm(
    instrs: &[Instr],
    mut pc: usize,
    obj: usize,
    m_slot: usize,
    dropped_early: bool,
) -> Option<(Vec<usize>, usize)> {
    if !dropped_early {
        return scan_else_none_arm(instrs, pc, obj, Some(m_slot));
    }
    let mut drops = Vec::new();
    while let Some(Instr::Drop { src }) = instrs.get(pc) {
        if *src == m_slot {
            return Some((drops, pc + 1));
        }
        if *src == obj {
            return None;
        }
        drops.push(*src);
        pc += 1;
    }
    None
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks deadness of skipped slots against plan endpoints"
)]
fn slots_all_dead(
    instrs: &[Instr],
    seq_pc: usize,
    match_pc: usize,
    some_body_pc: usize,
    none_body_pc: usize,
    iterator: usize,
    dst: Option<usize>,
    some_drops: &[usize],
    none_drops: &[usize],
    dead_slots: &[usize],
) -> bool {
    dead_slots.iter().all(|&slot| {
        slot != iterator
            && dst != Some(slot)
            && !some_drops.contains(&slot)
            && !none_drops.contains(&slot)
            && !(seq_pc + 1..match_pc)
                .any(|p| instr_reads_slot(&instrs[p], slot) || instr_writes_slot(&instrs[p], slot))
            && slot_dead_from_pcs(instrs, seq_pc, &[some_body_pc, none_body_pc], slot)
    })
}

struct InnerPatFusion {
    dst: Option<usize>,
    drops: Vec<usize>,
    body_pc: usize,
    dead: Vec<usize>,
}

/// Attempts to also fuse an irrefutable inner `Pat::Bind(_)` or `Pat::Wild`
/// match immediately consuming `elem` in the `Some` arm.
fn try_fuse_inner_pat(
    instrs: &[Instr],
    elem: usize,
    elem_ready_pc: usize,
    jump_targets: &BTreeSet<usize>,
    fallback_pcs: &[bool],
) -> Option<InnerPatFusion> {
    let mut p2 = elem_ready_pc;
    let mut extra_drops = Vec::new();
    while p2 < instrs.len()
        && !fallback_pcs[p2]
        && (p2 == elem_ready_pc || !jump_targets.contains(&p2))
    {
        match instrs[p2] {
            Instr::Drop { src } if src != elem => {
                extra_drops.push(src);
                p2 += 1;
            }
            _ => break,
        }
    }
    if p2 >= instrs.len() || fallback_pcs[p2] || (p2 > elem_ready_pc && jump_targets.contains(&p2))
    {
        return None;
    }

    // `for x <- xs` -> `Match(elem, Pat::Bind(_)) + [Drop(elem)] + Project(.0) + Branch`
    if let Some((m2, f2, dropped_early, ok_start, _)) =
        match_bind_branch(instrs, p2, elem, jump_targets, |p| {
            matches!(p, Pat::Bind(_))
        })
    {
        let (x_dst, mut inner_drops, body_pc) =
            scan_bind_then_arm(instrs, ok_start, elem, m2, dropped_early)?;
        extra_drops.append(&mut inner_drops);
        if extra_drops.contains(&x_dst) {
            return None;
        }
        return Some(InnerPatFusion {
            dst: Some(x_dst),
            drops: extra_drops,
            body_pc,
            dead: vec![elem, m2, f2],
        });
    }

    match &instrs[p2] {
        // `for _ <- xs` -> `MatchFlag(f2, elem, Wild) + [Drop(elem)] + Branch(f2, ok, _)`
        Instr::MatchFlag {
            dst: f2,
            object,
            pattern,
        } if *object == elem && matches!(pattern.as_ref(), Pat::Wild) => {
            let mut cur = p2 + 1;
            let mut dropped_early = false;
            if let Some(Instr::Drop { src }) = instrs.get(cur)
                && *src == elem
                && !jump_targets.contains(&cur)
            {
                dropped_early = true;
                cur += 1;
            }
            if cur >= instrs.len() || jump_targets.contains(&cur) {
                return None;
            }
            let Instr::Branch {
                condition,
                then_pc: ok_start,
                ..
            } = instrs[cur]
            else {
                return None;
            };
            if condition != *f2 {
                return None;
            }
            let body_pc = if dropped_early {
                ok_start
            } else {
                let (mut inner_drops, pc) = scan_drop_opt_prefix(instrs, ok_start, elem, None)?;
                extra_drops.append(&mut inner_drops);
                pc
            };
            Some(InnerPatFusion {
                dst: None,
                drops: extra_drops,
                body_pc,
                dead: vec![elem, *f2],
            })
        }
        // `for _ <- xs` -> `MatchBranch(elem, Pat::Wild, then_pc, _)`
        Instr::MatchBranch {
            object,
            pattern,
            then_pc: ok_start,
            ..
        } if *object == elem && matches!(pattern.as_ref(), Pat::Wild) => {
            let (mut inner_drops, body_pc) = scan_drop_opt_prefix(instrs, *ok_start, elem, None)?;
            extra_drops.append(&mut inner_drops);
            Some(InnerPatFusion {
                dst: None,
                drops: extra_drops,
                body_pc,
                dead: vec![elem],
            })
        }
        _ => None,
    }
}

fn match_seq_next_site(
    instrs: &[Instr],
    pc: usize,
    jump_targets: &BTreeSet<usize>,
    fallback_pcs: &[bool],
) -> Option<SeqNextPlan> {
    if fallback_pcs[pc] || pc + 3 >= instrs.len() {
        return None;
    }
    let Instr::SeqNext {
        dst: next,
        iterator,
    } = instrs[pc]
    else {
        return None;
    };

    let mut match_pc = pc + 1;
    while match_pc < instrs.len()
        && !jump_targets.contains(&match_pc)
        && !fallback_pcs[match_pc]
        && is_commutable_prefix_instr(&instrs[match_pc], next, iterator)
    {
        match_pc += 1;
    }
    if match_pc >= instrs.len() || jump_targets.contains(&match_pc) || fallback_pcs[match_pc] {
        return None;
    }

    let (m1, f1, dropped_early, some_start, else_start) =
        match_bind_branch(instrs, match_pc, next, jump_targets, is_some_bind)?;
    let (elem, outer_some_drops, elem_ready_pc) =
        scan_bind_then_arm(instrs, some_start, next, m1, dropped_early)?;
    let (none_drops, none_body_pc) =
        scan_none_else_arm(instrs, else_start, next, m1, dropped_early)?;

    if let Some(InnerPatFusion {
        dst: inner_dst,
        drops: inner_drops,
        body_pc: inner_body_pc,
        dead: mut inner_dead,
    }) = try_fuse_inner_pat(instrs, elem, elem_ready_pc, jump_targets, fallback_pcs)
    {
        let mut combined_drops = outer_some_drops.clone();
        combined_drops.extend(inner_drops);
        inner_dead.extend([next, m1, f1]);
        if inner_dst.is_none_or(|d| !combined_drops.contains(&d))
            && slots_all_dead(
                instrs,
                pc,
                match_pc,
                inner_body_pc,
                none_body_pc,
                iterator,
                inner_dst,
                &combined_drops,
                &none_drops,
                &inner_dead,
            )
        {
            return Some(SeqNextPlan {
                seq_pc: pc,
                match_pc,
                dst: inner_dst,
                iterator,
                some_drops: combined_drops,
                some_body_pc: inner_body_pc,
                none_drops,
                none_body_pc,
            });
        }
    }

    let dead = [next, m1, f1];
    if !slots_all_dead(
        instrs,
        pc,
        match_pc,
        elem_ready_pc,
        none_body_pc,
        iterator,
        Some(elem),
        &outer_some_drops,
        &none_drops,
        &dead,
    ) {
        return None;
    }

    Some(SeqNextPlan {
        seq_pc: pc,
        match_pc,
        dst: Some(elem),
        iterator,
        some_drops: outer_some_drops,
        some_body_pc: elem_ready_pc,
        none_drops,
        none_body_pc,
    })
}

fn fuse_seq_next_in_function(func: &mut CompiledFunction) -> bool {
    let old_len = func.instructions.len();
    if old_len < 4 {
        return false;
    }
    let jump_targets = collect_jump_targets(&func.instructions);
    let fallback_pcs = compute_fallback_pcs(&func.instructions);

    let plans: Vec<SeqNextPlan> = (0..old_len)
        .filter_map(|pc| match_seq_next_site(&func.instructions, pc, &jump_targets, &fallback_pcs))
        .collect();
    if plans.is_empty() {
        return false;
    }

    let mut repls: Vec<Vec<(Instr, Option<MemorySpan>)>> = func
        .instructions
        .iter()
        .zip(&func.spans)
        .map(|(ins, &sp)| vec![(ins.clone(), sp)])
        .collect();
    let mut patch_rel = Vec::with_capacity(plans.len());

    for plan in plans {
        let sp = func.spans[plan.seq_pc];
        let mut chunk = Vec::new();
        for p in plan.seq_pc + 1..plan.match_pc {
            chunk.push((func.instructions[p].clone(), func.spans[p]));
            repls[p].clear();
        }
        let branch_rel = chunk.len();
        chunk.push((
            Instr::SeqNextBranch {
                dst: plan.dst,
                iterator: plan.iterator,
                some_pc: plan.some_body_pc,
                none_pc: plan.none_body_pc,
                fallback_pc: plan.seq_pc,
            },
            sp,
        ));
        let some_pad_rel = emit_drop_pad(
            &func.instructions,
            &func.spans,
            &plan.some_drops,
            plan.some_body_pc,
            sp,
            &mut chunk,
        );
        let none_pad_rel = emit_drop_pad(
            &func.instructions,
            &func.spans,
            &plan.none_drops,
            plan.none_body_pc,
            sp,
            &mut chunk,
        );
        let fb_rel = chunk.len();
        chunk.push((func.instructions[plan.seq_pc].clone(), sp));
        repls[plan.seq_pc] = chunk;
        patch_rel.push((plan.seq_pc, branch_rel, some_pad_rel, none_pad_rel, fb_rel));
    }

    let mut starts = Vec::with_capacity(old_len);
    let mut cursor = 0usize;
    for chunk in &repls {
        starts.push(cursor);
        cursor += chunk.len();
    }

    let (mut new_instrs, new_spans) = rewrite_with_pc_map(repls, &[]);
    for (seq_pc, branch_rel, some_pad_rel, none_pad_rel, fb_rel) in patch_rel {
        let base = starts[seq_pc];
        if let Instr::SeqNextBranch {
            some_pc,
            none_pc,
            fallback_pc,
            ..
        } = &mut new_instrs[base + branch_rel]
        {
            if let Some(rel) = some_pad_rel {
                *some_pc = base + rel;
            }
            if let Some(rel) = none_pad_rel {
                *none_pc = base + rel;
            }
            *fallback_pc = base + fb_rel;
        }
    }
    thread_jumps(&mut new_instrs);
    func.instructions = new_instrs;
    func.spans = new_spans;
    true
}
