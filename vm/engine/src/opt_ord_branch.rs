//! 3-way `PrimitiveCompare` -> `Instr::CompareOrdBranch` fusion pass (`#1849`).
//!
//! Fuses `Primitive(PrimitiveCompare)` immediately followed by an exhaustive
//! 3-way `Prelude.Ordering.{LT, EQ, GT}` `MatchBranch` chain (handling both
//! `Drop` and `DropReuse`+`Reuse` consumption of the `Ordering` value) into a
//! single `Instr::CompareOrdBranch`.

use flick_core::ir::memory::{Intrinsic, MemorySpan, ValueRep};
use flick_core::ir::{Pat, Rep};

use super::opcode::{CompiledFunction, Instr};
use super::opt_join_calls::thread_jumps;
use super::opt_pc::{
    collect_target_counts, compact_reachable, compute_fallback_pcs, rewrite_with_pc_map,
    slot_dead_from_pcs,
};
use super::opt_slots::{instr_reads_slot, instr_writes_slot};

#[derive(Clone, Copy, PartialEq, Eq)]
enum OrdTag {
    Lt,
    Eq,
    Gt,
}

impl OrdTag {
    const fn idx(self) -> usize {
        match self {
            Self::Lt => 0,
            Self::Eq => 1,
            Self::Gt => 2,
        }
    }

    const fn from_idx(i: usize) -> Self {
        match i {
            0 => Self::Lt,
            1 => Self::Eq,
            _ => Self::Gt,
        }
    }
}

fn match_ord_tag(pat: &Pat) -> Option<OrdTag> {
    let Pat::Con(con, subs) = pat else {
        return None;
    };
    if con.module != "Prelude"
        || con.ty != "Ordering"
        || !matches!(con.rep, Rep::Tagged)
        || con.arity != 0
        || con.dicts != 0
        || !subs.is_empty()
    {
        return None;
    }
    match con.name.as_str() {
        "LT" => Some(OrdTag::Lt),
        "EQ" => Some(OrdTag::Eq),
        "GT" => Some(OrdTag::Gt),
        _ => None,
    }
}

struct OrdArm {
    drops: Vec<usize>,
    body_pc: usize,
    drop_reuse_fix: Option<(usize, usize)>,
}

struct OrdFusePlan {
    prim_pc: usize,
    left: usize,
    right: usize,
    arms: [OrdArm; 3],
}

fn scan_ord_arm_consume(
    instrs: &[Instr],
    arm_start: usize,
    ord: usize,
    pre_drops: &[usize],
    target_counts: &[usize],
    claimed: &[bool],
) -> Option<OrdArm> {
    let len = instrs.len();
    let mut drops = pre_drops.to_vec();
    let mut cur = arm_start;
    while cur < len {
        if cur > arm_start && target_counts[cur] != 0 {
            return None;
        }
        match instrs[cur] {
            Instr::Drop { src } if src == ord => {
                return Some(OrdArm {
                    drops,
                    body_pc: cur + 1,
                    drop_reuse_fix: None,
                });
            }
            Instr::Drop { src } => {
                drops.push(src);
                cur += 1;
            }
            Instr::DropReuse {
                dst: tok,
                object: src,
            } if src == ord && tok != ord && target_counts[arm_start] == 1 && !claimed[cur] => {
                let mut scan = cur + 1;
                let limit = (cur + 16).min(len);
                let mut reuse_pc = None;
                while scan < limit {
                    if target_counts[scan] != 0 || claimed[scan] {
                        return None;
                    }
                    let ins = &instrs[scan];
                    if let Instr::Reuse { object, .. } = ins
                        && *object == tok
                    {
                        reuse_pc = Some(scan);
                        break;
                    }
                    if instr_reads_slot(ins, tok)
                        || instr_writes_slot(ins, tok)
                        || ins.meta().control.ends_block()
                    {
                        return None;
                    }
                    scan += 1;
                }
                let r_pc = reuse_pc?;
                if !slot_dead_from_pcs(instrs, cur, &[r_pc + 1], tok) {
                    return None;
                }
                return Some(OrdArm {
                    drops,
                    body_pc: cur + 1,
                    drop_reuse_fix: Some((cur, r_pc)),
                });
            }
            _ => return None,
        }
    }
    None
}

#[expect(
    clippy::too_many_lines,
    reason = "linear matcher for exhaustive 3-way Ordering MatchBranch chains"
)]
fn try_plan_ord_fuse(
    instrs: &[Instr],
    prim_pc: usize,
    target_counts: &[usize],
    fallback_pcs: &[bool],
    claimed: &[bool],
) -> Option<OrdFusePlan> {
    let len = instrs.len();
    if prim_pc + 1 >= len || fallback_pcs[prim_pc] || claimed[prim_pc] {
        return None;
    }
    let Instr::Primitive {
        dst: ord,
        kind: Intrinsic::PrimitiveCompare,
        args,
    } = &instrs[prim_pc]
    else {
        return None;
    };
    let &[left, right] = args.as_slice() else {
        return None;
    };
    let ord = *ord;
    let p1 = prim_pc + 1;
    if target_counts[p1] != 0 || fallback_pcs[p1] || claimed[p1] {
        return None;
    }
    let Instr::MatchBranch {
        object: o1,
        pattern: pat1,
        then_pc: t1,
        else_pc: e1,
    } = &instrs[p1]
    else {
        return None;
    };
    if *o1 != ord {
        return None;
    }
    let tag1 = match_ord_tag(pat1)?;

    if *e1 >= len || target_counts[*e1] != 1 || fallback_pcs[*e1] || claimed[*e1] {
        return None;
    }
    let mut drops2 = Vec::new();
    let mut p2 = *e1;
    while let Some(Instr::Drop { src }) = instrs.get(p2) {
        if *src == ord || (p2 > *e1 && target_counts[p2] != 0) || claimed[p2] {
            return None;
        }
        drops2.push(*src);
        p2 += 1;
    }
    if p2 >= len || (p2 > *e1 && target_counts[p2] != 0) || fallback_pcs[p2] || claimed[p2] {
        return None;
    }
    let Instr::MatchBranch {
        object: o2,
        pattern: pat2,
        then_pc: t2,
        else_pc: e2,
    } = &instrs[p2]
    else {
        return None;
    };
    if *o2 != ord {
        return None;
    }
    let tag2 = match_ord_tag(pat2)?;
    if tag2 == tag1 {
        return None;
    }
    let tag3 = OrdTag::from_idx(3 - tag1.idx() - tag2.idx());

    if *e2 >= len || target_counts[*e2] != 1 || fallback_pcs[*e2] || claimed[*e2] {
        return None;
    }
    let mut drops3 = drops2.clone();
    let mut p3 = *e2;
    while let Some(Instr::Drop { src }) = instrs.get(p3) {
        if *src == ord {
            break;
        }
        if (p3 > *e2 && target_counts[p3] != 0) || claimed[p3] {
            return None;
        }
        drops3.push(*src);
        p3 += 1;
    }
    if p3 >= len || (p3 > *e2 && target_counts[p3] != 0) || fallback_pcs[p3] || claimed[p3] {
        return None;
    }
    let t3 = match &instrs[p3] {
        Instr::MatchBranch {
            object,
            pattern,
            then_pc,
            ..
        } if *object == ord
            && (match_ord_tag(pattern) == Some(tag3) || matches!(pattern.as_ref(), Pat::Wild)) =>
        {
            *then_pc
        }
        _ => p3,
    };

    let arm1 = scan_ord_arm_consume(instrs, *t1, ord, &[], target_counts, claimed)?;
    let arm2 = scan_ord_arm_consume(instrs, *t2, ord, &drops2, target_counts, claimed)?;
    let arm3 = scan_ord_arm_consume(instrs, t3, ord, &drops3, target_counts, claimed)?;

    let mut ordered: [Option<OrdArm>; 3] = [None, None, None];
    ordered[tag1.idx()] = Some(arm1);
    ordered[tag2.idx()] = Some(arm2);
    ordered[tag3.idx()] = Some(arm3);
    let [Some(lt_arm), Some(eq_arm), Some(gt_arm)] = ordered else {
        return None;
    };

    if !slot_dead_from_pcs(
        instrs,
        prim_pc,
        &[lt_arm.body_pc, eq_arm.body_pc, gt_arm.body_pc],
        ord,
    ) {
        return None;
    }

    Some(OrdFusePlan {
        prim_pc,
        left,
        right,
        arms: [lt_arm, eq_arm, gt_arm],
    })
}

fn emit_pad(
    drops: &[usize],
    body_pc: usize,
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
    out.push((Instr::Jump { target: body_pc }, None));
    Some(start_rel)
}

#[cfg_attr(target_arch = "wasm32", inline(never))]
#[expect(
    clippy::too_many_lines,
    reason = "single-pass 3-way CompareOrdBranch rewrite and drop-pad patching"
)]
pub(super) fn fuse_compare_ord_in_fn(func: &mut CompiledFunction) {
    let old_len = func.instructions.len();
    if old_len < 4 {
        return;
    }
    let target_counts = collect_target_counts(&func.instructions);
    let fallback_pcs = compute_fallback_pcs(&func.instructions);
    let mut claimed = vec![false; old_len];
    let mut plans = Vec::new();

    for pc in 0..old_len {
        if let Some(plan) = try_plan_ord_fuse(
            &func.instructions,
            pc,
            &target_counts,
            &fallback_pcs,
            &claimed,
        ) {
            claimed[plan.prim_pc] = true;
            claimed[plan.prim_pc + 1] = true;
            for arm in &plan.arms {
                if let Some((dr, ru)) = arm.drop_reuse_fix {
                    claimed[dr] = true;
                    claimed[ru] = true;
                }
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
    let mut pad_patches: Vec<(usize, [Option<usize>; 3])> = Vec::with_capacity(plans.len());

    for plan in plans {
        let sp = func.spans[plan.prim_pc];
        let [lt_arm, eq_arm, gt_arm] = plan.arms;
        for fix in [
            lt_arm.drop_reuse_fix,
            eq_arm.drop_reuse_fix,
            gt_arm.drop_reuse_fix,
        ]
        .into_iter()
        .flatten()
        {
            let (dr_pc, ru_pc) = fix;
            repls[dr_pc].clear();
            if let Instr::Reuse {
                dst,
                tag,
                fields,
                dicts,
                layout,
                ..
            } = &func.instructions[ru_pc]
            {
                repls[ru_pc] = vec![(
                    Instr::Construct {
                        dst: *dst,
                        tag: *tag,
                        fields: fields.clone(),
                        dicts: dicts.clone(),
                        rep: ValueRep::Cell,
                        layout: layout.clone(),
                    },
                    func.spans[ru_pc],
                )];
            }
        }

        let mut chunk = vec![(
            Instr::CompareOrdBranch {
                left: plan.left,
                right: plan.right,
                lt_pc: lt_arm.body_pc,
                eq_pc: eq_arm.body_pc,
                gt_pc: gt_arm.body_pc,
            },
            sp,
        )];
        let lt_pad = emit_pad(&lt_arm.drops, lt_arm.body_pc, sp, &mut chunk);
        let eq_pad = emit_pad(&eq_arm.drops, eq_arm.body_pc, sp, &mut chunk);
        let gt_pad = emit_pad(&gt_arm.drops, gt_arm.body_pc, sp, &mut chunk);
        repls[plan.prim_pc] = chunk;
        pad_patches.push((plan.prim_pc, [lt_pad, eq_pad, gt_pad]));
    }

    let mut starts = Vec::with_capacity(old_len);
    let mut cursor = 0usize;
    for chunk in &repls {
        starts.push(cursor);
        cursor += chunk.len();
    }

    let (mut new_instrs, new_spans) = rewrite_with_pc_map(repls, &[]);
    for (prim_pc, [lt_pad, eq_pad, gt_pad]) in pad_patches {
        let base = starts[prim_pc];
        if let Instr::CompareOrdBranch {
            lt_pc,
            eq_pc,
            gt_pc,
            ..
        } = &mut new_instrs[base]
        {
            if let Some(rel) = lt_pad {
                *lt_pc = base + rel;
            }
            if let Some(rel) = eq_pad {
                *eq_pc = base + rel;
            }
            if let Some(rel) = gt_pad {
                *gt_pc = base + rel;
            }
        }
    }
    thread_jumps(&mut new_instrs);
    func.instructions = new_instrs;
    func.spans = new_spans;
    compact_reachable(func);
}
