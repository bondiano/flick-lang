//! Fused `List.get` + immediate `Option` match / `Option.with_default`
//! optimization pass (`#1858`).
//!
//! Eliminates intermediate `Option` (`Some`/`None`) and `Match` tuple
//! allocations as well as wrapper call frames (`Option.with_default` and tiny
//! `List.get` helpers) by rewriting `ListIntrinsic::Get` immediately followed
//! by a `Some`/`None` match into [`Instr::ListGetBranch`].
//!
//! Soundness of the fused `ListGetBranch` rewrite (`Flick.Bytecode.listGet_sim`,
//! `Flick.Bytecode.optimizeAll_sim`) is proved in Lean in
//! `formal/Formal/Bytecode/Opt/ListGet.lean`.

use std::collections::BTreeSet;

use flick_core::ir::memory::{Intrinsic, ListIntrinsic, MemorySpan};
use flick_core::ir::{Pat, Rep};

use super::opcode::{CompiledFunction, Instr, Prepared};
use super::opt_join_calls::thread_jumps;
use super::opt_list_get_inline::splice_direct_list_get_calls;
use super::opt_pc::{collect_jump_targets, compute_fallback_pcs, rewrite_with_pc_map};
use super::opt_slots::{instr_reads_slot, instr_writes_slot};

const MAX_ROUNDS: usize = 4;

pub(super) fn optimize_list_get(prepared: &mut Prepared, session_mode: bool) {
    for _ in 0..MAX_ROUNDS {
        let mut changed = false;
        if !session_mode && splice_direct_list_get_calls(prepared) {
            changed = true;
        }
        for func in &mut prepared.functions {
            if fuse_list_get_in_function(func) {
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
}

fn is_option_con(pat: &Pat, name: &str, arity: usize) -> bool {
    matches!(
        pat,
        Pat::Con(con, subs)
            if con.module == "Prelude"
                && con.ty == "Option"
                && con.name == name
                && matches!(con.rep, Rep::Tagged)
                && subs.len() == arity
    )
}

pub(super) fn is_some_bind(pat: &Pat) -> bool {
    is_option_con(pat, "Some", 1)
        && matches!(pat, Pat::Con(_, subs) if matches!(subs.as_slice(), [Pat::Bind(_)]))
}

pub(super) fn is_some_wild(pat: &Pat) -> bool {
    is_option_con(pat, "Some", 1)
        && matches!(pat, Pat::Con(_, subs) if matches!(subs.as_slice(), [Pat::Wild]))
}

pub(super) fn is_none_pat(pat: &Pat) -> bool {
    is_option_con(pat, "None", 0)
}

struct FusedPlan {
    prim_pc: usize,
    match_pc: usize,
    dst: Option<usize>,
    index: usize,
    list: usize,
    some_drops: Vec<usize>,
    some_body_pc: usize,
    none_drops: Vec<usize>,
    none_body_pc: usize,
}

fn scan_drop_opt_prefix(
    instrs: &[Instr],
    mut pc: usize,
    opt: usize,
    skip_m: Option<usize>,
) -> Option<(Vec<usize>, usize)> {
    let mut drops = Vec::new();
    while let Some(Instr::Drop { src }) = instrs.get(pc) {
        if *src == opt {
            return Some((drops, pc + 1));
        }
        if Some(*src) != skip_m {
            drops.push(*src);
        }
        pc += 1;
    }
    None
}

fn scan_some_bind_prefix(
    instrs: &[Instr],
    mut pc: usize,
    opt: usize,
    m_slot: usize,
) -> Option<(usize, Vec<usize>, usize)> {
    let mut drops = Vec::new();
    let mut dropped_opt = false;
    let mut v_dst = None;
    while pc < instrs.len() && (!dropped_opt || v_dst.is_none()) {
        match instrs[pc] {
            Instr::Drop { src } if src == opt && !dropped_opt => dropped_opt = true,
            Instr::Drop { src } if src != m_slot => drops.push(src),
            Instr::ProjectOwned {
                dst,
                object,
                field: 1,
            } if object == m_slot && v_dst.is_none() => v_dst = Some(dst),
            _ => return None,
        }
        pc += 1;
    }
    let dst = v_dst?;
    (dropped_opt && !drops.contains(&dst)).then_some((dst, drops, pc))
}

fn scan_else_none_arm(
    instrs: &[Instr],
    mut pc: usize,
    opt: usize,
    m_slot: Option<usize>,
) -> Option<(Vec<usize>, usize)> {
    let mut drops = Vec::new();
    while pc < instrs.len() {
        match &instrs[pc] {
            Instr::Drop { src } if Some(*src) == m_slot => pc += 1,
            Instr::Drop { src } if *src == opt => return Some((drops, pc + 1)),
            Instr::Drop { src } => {
                drops.push(*src);
                pc += 1;
            }
            Instr::MatchBranch {
                object,
                pattern,
                then_pc,
                ..
            } if *object == opt
                && (is_none_pat(pattern) || matches!(pattern.as_ref(), Pat::Wild)) =>
            {
                let (mut more, body_pc) = scan_drop_opt_prefix(instrs, *then_pc, opt, m_slot)?;
                drops.append(&mut more);
                return Some((drops, body_pc));
            }
            _ => return None,
        }
    }
    None
}

struct ElseSomeArm {
    dst: Option<usize>,
    drops: Vec<usize>,
    body_pc: usize,
    extra_dead: [Option<usize>; 2],
}

/// Returns the `Some` arm info for the `else` branch following
/// `MatchBranch(opt, None)`.
fn scan_else_some_arm(instrs: &[Instr], mut pc: usize, opt: usize) -> Option<ElseSomeArm> {
    let mut drops = Vec::new();
    while pc < instrs.len() {
        match &instrs[pc] {
            Instr::Drop { src } if *src == opt => {
                return Some(ElseSomeArm {
                    dst: None,
                    drops,
                    body_pc: pc + 1,
                    extra_dead: [None, None],
                });
            }
            Instr::Drop { src } => {
                drops.push(*src);
                pc += 1;
            }
            Instr::Match {
                dst: m,
                object,
                pattern,
            } if *object == opt && is_some_bind(pattern) && pc + 2 < instrs.len() => {
                let Instr::Project {
                    dst: flag,
                    object: m2,
                    field: 0,
                } = instrs[pc + 1]
                else {
                    return None;
                };
                let Instr::Branch {
                    condition: f2,
                    then_pc: some_arm,
                    ..
                } = instrs[pc + 2]
                else {
                    return None;
                };
                if m2 != *m || f2 != flag {
                    return None;
                }
                let (v_dst, mut more, body_pc) = scan_some_bind_prefix(instrs, some_arm, opt, *m)?;
                drops.append(&mut more);
                if drops.contains(&v_dst) {
                    return None;
                }
                return Some(ElseSomeArm {
                    dst: Some(v_dst),
                    drops,
                    body_pc,
                    extra_dead: [Some(*m), Some(flag)],
                });
            }
            Instr::MatchBranch {
                object,
                pattern,
                then_pc: some_arm,
                ..
            } if *object == opt
                && (is_some_wild(pattern) || matches!(pattern.as_ref(), Pat::Wild)) =>
            {
                let (mut more, body_pc) = scan_drop_opt_prefix(instrs, *some_arm, opt, None)?;
                drops.append(&mut more);
                return Some(ElseSomeArm {
                    dst: None,
                    drops,
                    body_pc,
                    extra_dead: [None, None],
                });
            }
            _ => return None,
        }
    }
    None
}

/// Checks that `slot` is never read before being overwritten along any path
/// reachable from `[some_pc, none_pc]` after `prim_pc` is replaced by
/// `ListGetBranch`.
fn slot_dead_from(
    instrs: &[Instr],
    prim_pc: usize,
    some_pc: usize,
    none_pc: usize,
    slot: usize,
) -> bool {
    let len = instrs.len();
    let mut seen = vec![false; len];
    let mut work = vec![some_pc, none_pc];
    while let Some(pc) = work.pop() {
        if pc >= len || seen[pc] {
            continue;
        }
        seen[pc] = true;
        if pc == prim_pc {
            continue;
        }
        let ins = &instrs[pc];
        if instr_reads_slot(ins, slot) {
            return false;
        }
        if instr_writes_slot(ins, slot) {
            continue;
        }
        if !ins.meta().control.ends_block() && pc + 1 < len {
            work.push(pc + 1);
        }
        ins.for_each_pc_target(|t| {
            if t < len && !seen[t] {
                work.push(t);
            }
        });
    }
    true
}

fn is_commutable_prefix_instr(ins: &Instr, opt: usize, index: usize, list: usize) -> bool {
    matches!(
        ins,
        Instr::Dup { .. } | Instr::Move { .. } | Instr::Literal { .. } | Instr::Drop { .. }
    ) && !instr_reads_slot(ins, opt)
        && !instr_writes_slot(ins, opt)
        && !instr_reads_slot(ins, index)
        && !instr_writes_slot(ins, index)
        && !instr_reads_slot(ins, list)
        && !instr_writes_slot(ins, list)
}

#[expect(
    clippy::too_many_lines,
    reason = "matches all three Option match lowering shapes following List.get"
)]
fn match_list_get_site(
    instrs: &[Instr],
    pc: usize,
    jump_targets: &BTreeSet<usize>,
    fallback_pcs: &[bool],
) -> Option<FusedPlan> {
    if fallback_pcs[pc] || pc + 1 >= instrs.len() {
        return None;
    }
    let Instr::Primitive {
        dst: opt,
        kind: Intrinsic::List(ListIntrinsic::Get),
        args,
    } = &instrs[pc]
    else {
        return None;
    };
    let &[index, list] = args.as_slice() else {
        return None;
    };
    let opt = *opt;

    let mut match_pc = pc + 1;
    while match_pc < instrs.len()
        && !jump_targets.contains(&match_pc)
        && !fallback_pcs[match_pc]
        && is_commutable_prefix_instr(&instrs[match_pc], opt, index, list)
    {
        match_pc += 1;
    }
    if match_pc >= instrs.len() || jump_targets.contains(&match_pc) || fallback_pcs[match_pc] {
        return None;
    }

    let (dst, some_drops, some_body_pc, none_drops, none_body_pc, extra_dead) = match &instrs
        [match_pc]
    {
        // Shape 1a: `match List.get i xs with | Some v -> ... | None/_ -> ...`
        Instr::Match {
            dst: m,
            object,
            pattern,
        } if *object == opt && is_some_bind(pattern) && match_pc + 2 < instrs.len() => {
            if jump_targets.contains(&(match_pc + 1)) || jump_targets.contains(&(match_pc + 2)) {
                return None;
            }
            let Instr::Project {
                dst: flag,
                object: m2,
                field: 0,
            } = instrs[match_pc + 1]
            else {
                return None;
            };
            let Instr::Branch {
                condition: f2,
                then_pc: some_start,
                else_pc: else_start,
            } = instrs[match_pc + 2]
            else {
                return None;
            };
            if m2 != *m || f2 != flag {
                return None;
            }
            let (v_dst, some_drops, some_body_pc) =
                scan_some_bind_prefix(instrs, some_start, opt, *m)?;
            let (none_drops, none_body_pc) = scan_else_none_arm(instrs, else_start, opt, Some(*m))?;
            (
                Some(v_dst),
                some_drops,
                some_body_pc,
                none_drops,
                none_body_pc,
                [Some(*m), Some(flag)],
            )
        }
        // Shape 1b: `match List.get i xs with | Some _ -> ... | None/_ -> ...`
        Instr::MatchBranch {
            object,
            pattern,
            then_pc: some_start,
            else_pc: else_start,
        } if *object == opt && is_some_wild(pattern) => {
            let (some_drops, some_body_pc) = scan_drop_opt_prefix(instrs, *some_start, opt, None)?;
            let (none_drops, none_body_pc) = scan_else_none_arm(instrs, *else_start, opt, None)?;
            (
                None,
                some_drops,
                some_body_pc,
                none_drops,
                none_body_pc,
                [None, None],
            )
        }
        // Shape 2: `match List.get i xs with | None -> ... | Some v / Some _ / _ -> ...`
        Instr::MatchBranch {
            object,
            pattern,
            then_pc: none_start,
            else_pc: else_start,
        } if *object == opt && is_none_pat(pattern) => {
            let (none_drops, none_body_pc) = scan_drop_opt_prefix(instrs, *none_start, opt, None)?;
            let arm = scan_else_some_arm(instrs, *else_start, opt)?;
            (
                arm.dst,
                arm.drops,
                arm.body_pc,
                none_drops,
                none_body_pc,
                arm.extra_dead,
            )
        }
        _ => return None,
    };

    for slot in [Some(opt), extra_dead[0], extra_dead[1]]
        .into_iter()
        .flatten()
    {
        if slot == index
            || slot == list
            || dst == Some(slot)
            || some_drops.contains(&slot)
            || none_drops.contains(&slot)
            || (pc + 1..match_pc)
                .any(|p| instr_reads_slot(&instrs[p], slot) || instr_writes_slot(&instrs[p], slot))
            || !slot_dead_from(instrs, pc, some_body_pc, none_body_pc, slot)
        {
            return None;
        }
    }

    Some(FusedPlan {
        prim_pc: pc,
        match_pc,
        dst,
        index,
        list,
        some_drops,
        some_body_pc,
        none_drops,
        none_body_pc,
    })
}

fn emit_drop_pad(
    orig_instrs: &[Instr],
    orig_spans: &[Option<MemorySpan>],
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
    match orig_instrs.get(body_pc) {
        Some(Instr::Return { value }) => {
            out.push((Instr::Return { value: *value }, orig_spans[body_pc]));
        }
        Some(Instr::ReturnUnit) => out.push((Instr::ReturnUnit, orig_spans[body_pc])),
        _ => out.push((Instr::Jump { target: body_pc }, None)),
    }
    Some(start_rel)
}

fn compact_reachable(func: &mut CompiledFunction) {
    let len = func.instructions.len();
    if len == 0 {
        return;
    }
    let mut reach = vec![false; len];
    let mut stack = vec![0usize];
    while let Some(pc) = stack.pop() {
        if pc >= len || reach[pc] {
            continue;
        }
        reach[pc] = true;
        let instr = &func.instructions[pc];
        if !instr.meta().control.ends_block() && pc + 1 < len {
            stack.push(pc + 1);
        }
        instr.for_each_pc_target(|t| {
            if t < len && !reach[t] {
                stack.push(t);
            }
        });
    }
    if reach.iter().all(|&r| r) {
        return;
    }
    let repls = func
        .instructions
        .iter()
        .zip(&func.spans)
        .enumerate()
        .map(|(pc, (ins, &sp))| {
            if reach[pc] {
                vec![(ins.clone(), sp)]
            } else {
                Vec::new()
            }
        })
        .collect();
    let (new_instrs, new_spans) = rewrite_with_pc_map(repls, &[]);
    func.instructions = new_instrs;
    func.spans = new_spans;
}

fn fuse_list_get_in_function(func: &mut CompiledFunction) -> bool {
    let old_len = func.instructions.len();
    if old_len < 2 {
        return false;
    }
    let jump_targets = collect_jump_targets(&func.instructions);
    let fallback_pcs = compute_fallback_pcs(&func.instructions);

    let plans: Vec<FusedPlan> = (0..old_len)
        .filter_map(|pc| match_list_get_site(&func.instructions, pc, &jump_targets, &fallback_pcs))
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
        let sp = func.spans[plan.prim_pc];
        let mut chunk = Vec::new();
        for p in plan.prim_pc + 1..plan.match_pc {
            chunk.push((func.instructions[p].clone(), func.spans[p]));
        }
        let branch_rel = chunk.len();
        chunk.push((
            Instr::ListGetBranch {
                dst: plan.dst,
                index: plan.index,
                list: plan.list,
                some_pc: plan.some_body_pc,
                none_pc: plan.none_body_pc,
            },
            sp,
        ));
        // Keep the `None` pad before the `Some` pad so the hot `Some` return
        // sits last and falls through without a trailing `Jump` when spliced.
        let none_pad_rel = if plan.none_drops.is_empty()
            && !plan.some_drops.is_empty()
            && matches!(
                func.instructions.get(plan.none_body_pc),
                Some(Instr::Return { .. } | Instr::ReturnUnit)
            ) {
            let rel = chunk.len();
            chunk.push((
                func.instructions[plan.none_body_pc].clone(),
                func.spans[plan.none_body_pc],
            ));
            Some(rel)
        } else {
            emit_drop_pad(
                &func.instructions,
                &func.spans,
                &plan.none_drops,
                plan.none_body_pc,
                sp,
                &mut chunk,
            )
        };
        let some_pad_rel = emit_drop_pad(
            &func.instructions,
            &func.spans,
            &plan.some_drops,
            plan.some_body_pc,
            sp,
            &mut chunk,
        );
        repls[plan.prim_pc] = chunk;
        patch_rel.push((plan.prim_pc, branch_rel, some_pad_rel, none_pad_rel));
    }

    let mut starts = Vec::with_capacity(old_len);
    let mut cursor = 0usize;
    for chunk in &repls {
        starts.push(cursor);
        cursor += chunk.len();
    }

    let (mut new_instrs, new_spans) = rewrite_with_pc_map(repls, &[]);
    for (prim_pc, branch_rel, some_pad_rel, none_pad_rel) in patch_rel {
        let base = starts[prim_pc];
        if let Instr::ListGetBranch {
            some_pc, none_pc, ..
        } = &mut new_instrs[base + branch_rel]
        {
            if let Some(rel) = some_pad_rel {
                *some_pc = base + rel;
            }
            if let Some(rel) = none_pad_rel {
                *none_pc = base + rel;
            }
        }
    }
    thread_jumps(&mut new_instrs);
    func.instructions = new_instrs;
    func.spans = new_spans;
    compact_reachable(func);
    true
}
