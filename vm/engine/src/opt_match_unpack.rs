//! Constructor-match unpacking pass (`#1849`).
//!
//! Rewrites tagged constructor matches `Match(Pat::Con with Bind/Wild) +
//! Project(.0) + Branch` into `MatchBranch(Pat::Con with Wilds)` followed by
//! direct `Project`/`ProjectOwned` projections from the matched object,
//! eliminating the temporary `$match(true, ...)` heap tuple allocation.

use flick_core::ir::memory::MemorySpan;
use flick_core::ir::{Pat, Rep};

use super::opcode::{CompiledFunction, Instr, Prepared};
use super::opt_join_calls::thread_jumps;
use super::opt_ord_branch::fuse_compare_ord_in_fn;
use super::opt_pc::{
    collect_target_counts, compute_fallback_pcs, rewrite_with_pc_map, slot_dead_from_pcs,
};

/// Runs constructor-match unpacking and 3-way `CompareOrdBranch` fusion across
/// all functions in `prepared`.
#[cfg_attr(target_arch = "wasm32", inline(never))]
pub(super) fn optimize_match_unpack_and_ord(prepared: &mut Prepared) {
    for func in &mut prepared.functions {
        unpack_con_matches_in_fn(func);
        fuse_compare_ord_in_fn(func);
    }
}

struct UnpackPlan {
    match_pc: usize,
    obj: usize,
    wild_pat: Box<Pat>,
    then_pc: usize,
    else_pc: usize,
    obj_drop_pc: Option<usize>,
    m_drop_pc: Option<usize>,
    unpack_span: Option<(usize, usize)>,
    projs: Vec<(usize, usize, usize)>,
    else_drop_m_pc: usize,
}

fn analyze_con_bind_pat(pat: &Pat) -> Option<(Box<Pat>, Vec<usize>)> {
    let Pat::Con(con, subs) = pat else {
        return None;
    };
    if !matches!(con.rep, Rep::Tagged) || con.dicts != 0 || subs.len() != con.arity {
        return None;
    }
    let mut binds: Vec<(&str, usize)> = Vec::new();
    for (field_idx, sub) in subs.iter().enumerate() {
        match sub {
            Pat::Bind(name) => {
                if binds.iter().any(|&(n, _)| n == name.as_str()) {
                    return None;
                }
                binds.push((name.as_str(), field_idx));
            }
            Pat::Wild => {}
            _ => return None,
        }
    }
    if binds.is_empty() {
        return None;
    }
    for i in 1..binds.len() {
        let mut j = i;
        while j > 0 && binds[j - 1].0 > binds[j].0 {
            binds.swap(j - 1, j);
            j -= 1;
        }
    }
    let field_map = binds.into_iter().map(|(_, idx)| idx).collect();
    let wild_pat = Box::new(Pat::Con(con.clone(), vec![Pat::Wild; subs.len()]));
    Some((wild_pat, field_map))
}

#[expect(
    clippy::too_many_lines,
    reason = "linear verifier for constructor Match + Project + Branch unpacking"
)]
fn try_plan_unpack(
    instrs: &[Instr],
    pc: usize,
    target_counts: &[usize],
    fallback_pcs: &[bool],
    claimed: &[bool],
) -> Option<UnpackPlan> {
    let len = instrs.len();
    if pc + 2 >= len
        || fallback_pcs[pc]
        || claimed[pc]
        || claimed[pc + 1]
        || claimed[pc + 2]
        || target_counts[pc + 1] != 0
        || target_counts[pc + 2] != 0
    {
        return None;
    }
    let Instr::Match {
        dst: m,
        object: obj,
        pattern,
    } = &instrs[pc]
    else {
        return None;
    };
    let (m, obj) = (*m, *obj);
    if m == obj {
        return None;
    }
    let (wild_pat, field_map) = analyze_con_bind_pat(pattern)?;
    let Instr::Project {
        dst: flag,
        object: m2,
        field: 0,
    } = instrs[pc + 1]
    else {
        return None;
    };
    if m2 != m || flag == m || flag == obj {
        return None;
    }
    let Instr::Branch {
        condition: f2,
        then_pc,
        else_pc,
    } = instrs[pc + 2]
    else {
        return None;
    };
    if f2 != flag
        || then_pc == else_pc
        || then_pc >= len
        || else_pc >= len
        || target_counts[then_pc] != 1
        || target_counts[else_pc] != 1
    {
        return None;
    }

    let mut cur = then_pc;
    let mut obj_drop_pc = None;
    let mut m_drop_pc = None;
    let mut unpack_span = None;
    let mut projs: Vec<(usize, usize, usize)> = Vec::new();
    let m_resume_pc = loop {
        if cur >= len
            || claimed[cur]
            || (cur >= pc && cur <= pc + 2)
            || (cur > then_pc && target_counts[cur] != 0)
        {
            return None;
        }
        match &instrs[cur] {
            Instr::Drop { src } if *src == m => {
                m_drop_pc = Some(cur);
                break cur + 1;
            }
            Instr::Drop { src } if *src == obj => {
                if obj_drop_pc.is_some() {
                    return None;
                }
                obj_drop_pc = Some(cur);
            }
            Instr::Drop { .. } => {}
            Instr::Project { dst, object, field } if *object == m => {
                if *dst == m || *field == 0 || *field > field_map.len() {
                    return None;
                }
                projs.push((cur, *dst, field_map[*field - 1]));
            }
            Instr::ProjectOwned { dst, object, field } if *object == m => {
                if *dst == m || *field == 0 || *field > field_map.len() {
                    return None;
                }
                projs.push((cur, *dst, field_map[*field - 1]));
                break cur + 1;
            }
            Instr::UnpackOwned {
                object,
                reuse_dst: None,
                dsts,
                hit_pc,
            } if *object == m
                && projs.is_empty()
                && !dsts.is_empty()
                && *hit_pc > cur
                && *hit_pc <= len =>
            {
                for p in cur..*hit_pc {
                    if claimed[p] || (p >= pc && p <= pc + 2) || (p > cur && target_counts[p] != 0)
                    {
                        return None;
                    }
                }
                for &(field, dst) in dsts {
                    if dst == m || field == 0 || field > field_map.len() {
                        return None;
                    }
                    projs.push((cur, dst, field_map[field - 1]));
                }
                unpack_span = Some((cur, *hit_pc));
                if obj_drop_pc.is_none()
                    && *hit_pc < len
                    && !claimed[*hit_pc]
                    && !(*hit_pc >= pc && *hit_pc <= pc + 2)
                    && target_counts[*hit_pc] == 0
                    && matches!(instrs[*hit_pc], Instr::Drop { src } if src == obj)
                    && !projs.iter().any(|&(_, d, _)| d == obj)
                {
                    obj_drop_pc = Some(*hit_pc);
                }
                break *hit_pc;
            }
            _ => return None,
        }
        cur += 1;
    };

    if projs.len() > 1 && projs[..projs.len() - 1].iter().any(|&(_, d, _)| d == obj) {
        return None;
    }
    if obj_drop_pc.is_none() && projs.iter().any(|&(_, d, _)| d == obj) {
        return None;
    }

    let mut cur_e = else_pc;
    let else_drop_m_pc = loop {
        if cur_e >= len
            || claimed[cur_e]
            || (cur_e >= pc && cur_e <= pc + 2)
            || (cur_e >= then_pc && cur_e < m_resume_pc)
            || (cur_e > else_pc && target_counts[cur_e] != 0)
        {
            return None;
        }
        match instrs[cur_e] {
            Instr::Drop { src } if src == m => break cur_e,
            Instr::Drop { .. } => cur_e += 1,
            _ => return None,
        }
    };

    if !slot_dead_from_pcs(instrs, pc, &[then_pc, else_pc], flag)
        || !slot_dead_from_pcs(instrs, pc, &[m_resume_pc, else_drop_m_pc + 1], m)
    {
        return None;
    }

    Some(UnpackPlan {
        match_pc: pc,
        obj,
        wild_pat,
        then_pc,
        else_pc,
        obj_drop_pc,
        m_drop_pc,
        unpack_span,
        projs,
        else_drop_m_pc,
    })
}

fn apply_unpack_plan(
    plan: UnpackPlan,
    func: &CompiledFunction,
    repls: &mut [Vec<(Instr, Option<MemorySpan>)>],
) {
    repls[plan.match_pc] = vec![(
        Instr::MatchBranch {
            object: plan.obj,
            pattern: plan.wild_pat,
            then_pc: plan.then_pc,
            else_pc: plan.else_pc,
        },
        func.spans[plan.match_pc],
    )];
    repls[plan.match_pc + 1].clear();
    repls[plan.match_pc + 2].clear();
    if let Some(p) = plan.m_drop_pc {
        repls[p].clear();
    }
    repls[plan.else_drop_m_pc].clear();

    let consume_obj = plan.obj_drop_pc.is_some() && !plan.projs.is_empty();
    if consume_obj && let Some(drop_pc) = plan.obj_drop_pc {
        repls[drop_pc].clear();
    }
    let last_idx = plan.projs.len().saturating_sub(1);
    let make_proj = |i: usize, dst: usize, field: usize| {
        if consume_obj && i == last_idx {
            Instr::ProjectOwned {
                dst,
                object: plan.obj,
                field,
            }
        } else {
            Instr::Project {
                dst,
                object: plan.obj,
                field,
            }
        }
    };
    if let Some((u_pc, hit_pc)) = plan.unpack_span {
        let sp = func.spans[u_pc];
        repls[u_pc] = plan
            .projs
            .iter()
            .enumerate()
            .map(|(i, &(_, dst, field))| (make_proj(i, dst, field), sp))
            .collect();
        for item in repls.iter_mut().take(hit_pc).skip(u_pc + 1) {
            item.clear();
        }
    } else {
        for (i, &(proj_pc, dst, field)) in plan.projs.iter().enumerate() {
            repls[proj_pc] = vec![(make_proj(i, dst, field), func.spans[proj_pc])];
        }
    }
}

fn unpack_con_matches_in_fn(func: &mut CompiledFunction) {
    let old_len = func.instructions.len();
    if old_len < 4 {
        return;
    }
    let target_counts = collect_target_counts(&func.instructions);
    let fallback_pcs = compute_fallback_pcs(&func.instructions);
    let mut claimed = vec![false; old_len];
    let mut plans = Vec::new();

    for pc in 0..old_len {
        if let Some(plan) = try_plan_unpack(
            &func.instructions,
            pc,
            &target_counts,
            &fallback_pcs,
            &claimed,
        ) {
            claimed[plan.match_pc] = true;
            claimed[plan.match_pc + 1] = true;
            claimed[plan.match_pc + 2] = true;
            if let Some(p) = plan.obj_drop_pc {
                claimed[p] = true;
            }
            if let Some(p) = plan.m_drop_pc {
                claimed[p] = true;
            }
            if let Some((u_pc, hit_pc)) = plan.unpack_span {
                for item in claimed.iter_mut().take(hit_pc).skip(u_pc) {
                    *item = true;
                }
            } else {
                for &(p, _, _) in &plan.projs {
                    claimed[p] = true;
                }
            }
            claimed[plan.else_drop_m_pc] = true;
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

    for plan in plans {
        apply_unpack_plan(plan, func, &mut repls);
    }

    let (mut new_instrs, new_spans) = rewrite_with_pc_map(repls, &[]);
    thread_jumps(&mut new_instrs);
    func.instructions = new_instrs;
    func.spans = new_spans;
}
