//! Multi-register `ReturnMulti` optimization for 2-tag sums (`Option`,
//! `Result`, and 2-variant `0..=1`-field ADTs) across direct calls (`#2117`).
//!
//! Runs after `opt_match_unpack_and_ord` so both arms of an immediate
//! exhaustive caller match have the uniform `MatchBranch + ProjectOwned/Drop`
//! shape. Synthesizes a 2-register `[disc: Bool, payload: Val]` entry point
//! for each eligible callee and appends a compact fast-path `Branch` stub per
//! matched call site while keeping the original boxed fallback intact.

use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::memory::{CodeId, MemorySpan};
use flick_core::ir::{Pat, Rep};
use flick_vm_core::tag_eq_con_parts;

use super::block_table::{compute_block_lengths, is_straight_line_batchable};
use super::opcode::{CompiledFunction, Instr, Prepared};
use super::opt_pc::{collect_target_counts, compute_fallback_pcs, slot_dead_from_pcs};
use super::opt_slots::{instr_reads_slot, instr_writes_slot};
use super::opt_synth::{can_synth, register_synth_function};
use super::opt_tagged_return_synth::{
    SumRetPlan, SumRetShape, analyze_sum_callee, synthesize_sum_sret_fn,
};

const MAX_TAGGED_SUM_RET_FUNCTIONS: usize = 128;
const DET_TAGGED_SUM_CODE_BASE: CodeId = 0xC800_0000;
/// Maximum straight-line instructions cloned into a non-reused arm stub to
/// avoid an extra `Jump` dispatch into the original arm body.
const MAX_ARM_TAIL_INLINE_INSTRS: usize = 8;

struct ArmMatch {
    body_pc: usize,
    payload_dst: Option<usize>,
    proj_pc: Option<usize>,
}

struct CallerSumMatch {
    call_pc: usize,
    ret_slot: usize,
    true_arm: ArmMatch,
    false_arm: ArmMatch,
    true_pat: Option<Pat>,
}

/// Runs 2-tag sum multi-register return optimization over `prepared`.
#[cfg_attr(target_arch = "wasm32", inline(never))]
pub(super) fn optimize_tagged_sum_returns(prepared: &mut Prepared, session_mode: bool) {
    // 1. Find all single-dst `CallDirect` callees that return a 2-tag sum.
    let mut call_targets = BTreeSet::new();
    for func in &prepared.functions {
        for instr in &func.instructions {
            if let Instr::CallDirect(op) = instr
                && op.dsts.len() == 1
            {
                call_targets.insert(op.code);
            }
        }
    }
    let mut ret_plans: BTreeMap<usize, SumRetPlan> = BTreeMap::new();
    for code in call_targets {
        if let Some(plan) = analyze_sum_callee(&prepared.functions[code], code) {
            ret_plans.insert(code, plan);
        }
    }
    if ret_plans.is_empty() {
        return;
    }

    // 2. Scan callers to find eligible immediate exhaustive matches and record
    //    the exact `true_tag` wild pattern (for `SelfTail` fallback unpacking).
    let mut used_callees: BTreeMap<usize, Option<Pat>> = BTreeMap::new();
    for func in &prepared.functions {
        let target_counts = collect_target_counts(&func.instructions);
        let fallback_pcs = compute_fallback_pcs(&func.instructions);
        for (pc, instr) in func.instructions.iter().enumerate() {
            if fallback_pcs[pc] {
                continue;
            }
            if let Instr::CallDirect(op) = instr
                && op.dsts.len() == 1
                && let Some(plan) = ret_plans.get(&op.code)
                && let Some(site) = match_caller_sum_match(
                    prepared,
                    func,
                    pc,
                    op.dsts[0],
                    op.hit_pc,
                    plan.shape,
                    &target_counts,
                    &fallback_pcs,
                )
            {
                let entry = used_callees.entry(op.code).or_insert(None);
                if entry.is_none() && site.true_pat.is_some() {
                    *entry = site.true_pat;
                }
            }
        }
    }
    if used_callees.is_empty() {
        return;
    }

    // 3. Synthesize one 2-register `sret` entry point per used callee.
    let mut next_ir: CodeId = prepared
        .ir_codes
        .iter()
        .copied()
        .max()
        .unwrap_or(0)
        .saturating_add(1)
        .max(DET_TAGGED_SUM_CODE_BASE);
    let mut created = 0usize;
    let mut sret_codes: BTreeMap<usize, (usize, SumRetShape)> = BTreeMap::new();
    for (base_code, true_pat) in used_callees {
        if created >= MAX_TAGGED_SUM_RET_FUNCTIONS || !can_synth(prepared, 1) {
            break;
        }
        let plan = &ret_plans[&base_code];
        let sret_code = prepared.functions.len();
        let Some(sret_fn) = synthesize_sum_sret_fn(
            &prepared.functions[base_code],
            plan,
            sret_code,
            true_pat.as_ref(),
        ) else {
            continue;
        };
        let registered =
            register_synth_function(prepared, sret_fn, base_code, session_mode, &mut next_ir);
        debug_assert_eq!(registered, sret_code);
        sret_codes.insert(base_code, (sret_code, plan.shape));
        created += 1;
    }
    if sret_codes.is_empty() {
        return;
    }

    // 4. Rewrite eligible caller sites in place, appending compact stubs.
    for func_idx in 0..prepared.functions.len() {
        rewrite_sum_ret_sites_in_function(prepared, func_idx, &sret_codes);
    }
}

fn resolve_con_tag(prepared: &Prepared, pat: &Pat) -> Option<(usize, usize)> {
    let Pat::Con(con, subs) = pat else {
        return None;
    };
    if !matches!(con.rep, Rep::Tagged)
        || con.dicts != 0
        || con.arity != subs.len()
        || !subs.iter().all(|s| matches!(s, Pat::Wild))
    {
        return None;
    }
    let tag_id = prepared
        .tags
        .iter()
        .position(|t| tag_eq_con_parts(t, &con.module, &con.ty, &con.name))?;
    Some((tag_id, con.arity))
}

fn follow_jumps(instrs: &[Instr], mut pc: usize) -> Option<usize> {
    let mut steps = 0usize;
    while pc < instrs.len() && steps < 8 {
        if let Instr::Jump { target } = instrs[pc] {
            pc = target;
            steps += 1;
        } else {
            return Some(pc);
        }
    }
    (pc < instrs.len()).then_some(pc)
}

fn parse_arm_unpack(
    instrs: &[Instr],
    arm_pc: usize,
    ret_slot: usize,
    arity: usize,
    target_counts: &[usize],
    fallback_pcs: &[bool],
) -> Option<ArmMatch> {
    let pc = follow_jumps(instrs, arm_pc)?;
    if pc >= instrs.len() || fallback_pcs[pc] {
        return None;
    }
    match &instrs[pc] {
        Instr::Drop { src } if *src == ret_slot => Some(ArmMatch {
            body_pc: pc + 1,
            payload_dst: None,
            proj_pc: None,
        }),
        Instr::ProjectOwned { dst, object, field }
            if arity == 1 && *object == ret_slot && *field == 0 && *dst != ret_slot =>
        {
            Some(ArmMatch {
                body_pc: pc + 1,
                payload_dst: Some(*dst),
                proj_pc: Some(pc),
            })
        }
        Instr::Project { dst, object, field }
            if arity == 1
                && *object == ret_slot
                && *field == 0
                && *dst != ret_slot
                && pc + 1 < instrs.len()
                && target_counts[pc + 1] == 0
                && !fallback_pcs[pc + 1]
                && matches!(instrs[pc + 1], Instr::Drop { src } if src == ret_slot) =>
        {
            Some(ArmMatch {
                body_pc: pc + 2,
                payload_dst: Some(*dst),
                proj_pc: Some(pc),
            })
        }
        _ => None,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "single-pass recognizer over MatchBranch two-arm or wildcard-second exhaustive matches"
)]
fn match_caller_sum_match(
    prepared: &Prepared,
    func: &CompiledFunction,
    call_pc: usize,
    ret_slot: usize,
    hit_pc: usize,
    shape: SumRetShape,
    target_counts: &[usize],
    fallback_pcs: &[bool],
) -> Option<CallerSumMatch> {
    let instrs = &func.instructions;
    let start = follow_jumps(instrs, hit_pc)?;
    if start >= instrs.len() || fallback_pcs[start] {
        return None;
    }
    let Instr::MatchBranch {
        object: obj1,
        pattern: pat1,
        then_pc: then1,
        else_pc: else1,
    } = &instrs[start]
    else {
        return None;
    };
    if *obj1 != ret_slot {
        return None;
    }
    let (tag1, con1_arity) = resolve_con_tag(prepared, pat1)?;
    let (arm1_is_true, arity1, other_tag, other_arity) =
        if tag1 == shape.true_tag && con1_arity == shape.true_arity {
            (true, shape.true_arity, shape.false_tag, shape.false_arity)
        } else if tag1 == shape.false_tag && con1_arity == shape.false_arity {
            (false, shape.false_arity, shape.true_tag, shape.true_arity)
        } else {
            return None;
        };

    let arm1 = parse_arm_unpack(
        instrs,
        *then1,
        ret_slot,
        arity1,
        target_counts,
        fallback_pcs,
    )?;

    // Second arm at `else1`: either an explicit `MatchBranch` for `other_tag`
    // or a wildcard catch-all `Drop { src: ret_slot }`.
    let else_pc = follow_jumps(instrs, *else1)?;
    if else_pc >= instrs.len() || fallback_pcs[else_pc] || target_counts[*else1] != 1 {
        return None;
    }
    let (arm2, true_pat) = match &instrs[else_pc] {
        Instr::MatchBranch {
            object: obj2,
            pattern: pat2,
            then_pc: then2,
            ..
        } if *obj2 == ret_slot => {
            let (tag2, con2_arity) = resolve_con_tag(prepared, pat2)?;
            if tag2 != other_tag || con2_arity != other_arity {
                return None;
            }
            let a2 = parse_arm_unpack(
                instrs,
                *then2,
                ret_slot,
                other_arity,
                target_counts,
                fallback_pcs,
            )?;
            let tp = if arm1_is_true {
                Some((**pat1).clone())
            } else {
                Some((**pat2).clone())
            };
            (a2, tp)
        }
        Instr::Drop { src } if *src == ret_slot => {
            let a2 = ArmMatch {
                body_pc: else_pc + 1,
                payload_dst: None,
                proj_pc: None,
            };
            let tp = arm1_is_true.then(|| (**pat1).clone());
            (a2, tp)
        }
        _ => return None,
    };

    if !slot_dead_from_pcs(instrs, call_pc, &[arm1.body_pc, arm2.body_pc], ret_slot) {
        return None;
    }

    let (true_arm, false_arm) = if arm1_is_true {
        (arm1, arm2)
    } else {
        (arm2, arm1)
    };
    Some(CallerSumMatch {
        call_pc,
        ret_slot,
        true_arm,
        false_arm,
        true_pat,
    })
}

fn can_reuse_payload_dst(
    func: &CompiledFunction,
    call_args: &[usize],
    ret_slot: usize,
    dst: usize,
    proj_pc: usize,
    other_dst: Option<usize>,
) -> bool {
    if dst == ret_slot
        || Some(dst) == other_dst
        || func.params.contains(&dst)
        || call_args.contains(&dst)
    {
        return false;
    }
    let mut writes = 0usize;
    for (pc, ins) in func.instructions.iter().enumerate() {
        if instr_writes_slot(ins, dst) {
            if pc != proj_pc {
                return false;
            }
            writes += 1;
        }
    }
    if writes != 1 {
        return false;
    }
    // Confirm `dst` is not read at `proj_pc` or anywhere before it in the
    // straight-line call->match region.
    !instr_reads_slot(&func.instructions[proj_pc], dst)
}

fn rewrite_sum_ret_sites_in_function(
    prepared: &mut Prepared,
    func_idx: usize,
    sret_codes: &BTreeMap<usize, (usize, SumRetShape)>,
) {
    let func_snap = prepared.functions[func_idx].clone();
    let target_counts = collect_target_counts(&func_snap.instructions);
    let fallback_pcs = compute_fallback_pcs(&func_snap.instructions);

    let mut sites: Vec<(CallerSumMatch, usize)> = Vec::new();
    for (pc, instr) in func_snap.instructions.iter().enumerate() {
        if fallback_pcs[pc] {
            continue;
        }
        let Instr::CallDirect(op) = instr else {
            continue;
        };
        if op.dsts.len() != 1 {
            continue;
        }
        let Some(&(sret_code, shape)) = sret_codes.get(&op.code) else {
            continue;
        };
        if let Some(site) = match_caller_sum_match(
            prepared,
            &func_snap,
            pc,
            op.dsts[0],
            op.hit_pc,
            shape,
            &target_counts,
            &fallback_pcs,
        ) {
            sites.push((site, sret_code));
        }
    }
    if sites.is_empty() {
        return;
    }

    let func = &mut prepared.functions[func_idx];
    let mut next_slot = func.slots;

    for (site, sret_code) in sites {
        emit_sum_ret_stub(func, &func_snap, &site, sret_code, &mut next_slot);
    }

    func.slots = next_slot;
    func.block_len = compute_block_lengths(&func.instructions);
}

fn emit_sum_ret_stub(
    func: &mut CompiledFunction,
    func_snap: &CompiledFunction,
    site: &CallerSumMatch,
    sret_code: usize,
    next_slot: &mut usize,
) {
    let call_args = match &func.instructions[site.call_pc] {
        Instr::CallDirect(op) => op.args.clone(),
        _ => return,
    };
    let sp = func.spans[site.call_pc];
    let disc_slot = *next_slot;
    *next_slot += 1;

    let reuse_true = site
        .true_arm
        .payload_dst
        .zip(site.true_arm.proj_pc)
        .is_some_and(|(d, p)| {
            can_reuse_payload_dst(
                func_snap,
                &call_args,
                site.ret_slot,
                d,
                p,
                site.false_arm.payload_dst,
            )
        });
    let reuse_false = !reuse_true
        && site
            .false_arm
            .payload_dst
            .zip(site.false_arm.proj_pc)
            .is_some_and(|(d, p)| {
                can_reuse_payload_dst(
                    func_snap,
                    &call_args,
                    site.ret_slot,
                    d,
                    p,
                    site.true_arm.payload_dst,
                )
            });
    let payload_slot = if reuse_true {
        site.true_arm.payload_dst.expect("checked true_arm dst")
    } else if reuse_false {
        site.false_arm.payload_dst.expect("checked false_arm dst")
    } else {
        let s = *next_slot;
        *next_slot += 1;
        s
    };

    let stub_pc = func.instructions.len();
    func.instructions.push(Instr::Branch {
        condition: disc_slot,
        then_pc: 0,
        else_pc: 0,
    });
    func.spans.push(sp);

    let then_pc = emit_arm_stub(
        func,
        func_snap,
        &site.true_arm,
        reuse_true,
        payload_slot,
        sp,
    );
    let else_pc = emit_arm_stub(
        func,
        func_snap,
        &site.false_arm,
        reuse_false,
        payload_slot,
        sp,
    );

    if let Instr::Branch {
        then_pc: t,
        else_pc: e,
        ..
    } = &mut func.instructions[stub_pc]
    {
        *t = then_pc;
        *e = else_pc;
    }
    if let Instr::CallDirect(op) = &mut func.instructions[site.call_pc] {
        op.dsts = vec![disc_slot, payload_slot];
        op.code = sret_code;
        op.hit_pc = stub_pc;
    }
}

/// Returns the inclusive end PC of a short straight-line arm body starting at
/// `start_pc` and terminating in a `Jump` or `Return*`, so the arm stub can
/// fold `Move`/`Drop` directly into the arm's basic block without an extra
/// trampoline `Jump`.
fn short_straight_line_arm_end(func_snap: &CompiledFunction, start_pc: usize) -> Option<usize> {
    let instrs = &func_snap.instructions;
    let limit = instrs
        .len()
        .min(start_pc.saturating_add(MAX_ARM_TAIL_INLINE_INSTRS + 1));
    let mut pc = start_pc;
    while pc < limit {
        match &instrs[pc] {
            Instr::Jump { .. }
            | Instr::Return { .. }
            | Instr::ReturnUnit
            | Instr::ReturnMulti { .. } => return Some(pc),
            ins if is_straight_line_batchable(ins) => pc += 1,
            _ => return None,
        }
    }
    None
}

fn emit_arm_stub(
    func: &mut CompiledFunction,
    func_snap: &CompiledFunction,
    arm: &ArmMatch,
    reuse: bool,
    payload_slot: usize,
    sp: Option<MemorySpan>,
) -> usize {
    if reuse {
        return arm.body_pc;
    }
    let pc = func.instructions.len();
    if let Some(dst) = arm.payload_dst {
        func.instructions.push(Instr::Move {
            dst,
            src: payload_slot,
        });
    } else {
        func.instructions.push(Instr::Drop { src: payload_slot });
    }
    func.spans.push(sp);
    if let Some(end_pc) = short_straight_line_arm_end(func_snap, arm.body_pc) {
        for p in arm.body_pc..=end_pc {
            func.instructions.push(func_snap.instructions[p].clone());
            func.spans.push(func_snap.spans[p]);
        }
    } else {
        func.instructions.push(Instr::Jump {
            target: arm.body_pc,
        });
        func.spans.push(sp);
    }
    pc
}
