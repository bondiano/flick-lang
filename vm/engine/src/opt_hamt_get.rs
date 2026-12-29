//! Fused canonical primitive-key `HashMap.get` + immediate `Option` consumer
//! optimization pass (`#2116`).
//!
//! Rewrites direct calls to standard `HashMap.get` immediately followed by a
//! `Some`/`None` match (including spliced `Option.with_default` and `Some _`
//! presence tests) into [`Instr::HamtGetBranch`], keeping the original
//! `CallDirect` and consumer intact at `fallback_pc` for custom witnesses,
//! guard-fail testing, and any non-primitive map representation.
//!
//! Soundness of the fused `HamtGetBranch` rewrite (`Flick.Bytecode.hamtGet_sim`,
//! `Flick.Bytecode.optimizeAll_sim`) is proved in Lean in
//! `formal/Formal/Bytecode/Opt/HamtGet.lean`.

use std::collections::BTreeSet;

use flick_core::ir::memory::{HamtIntrinsic, Intrinsic, MemorySpan};

use super::opcode::{CompiledFunction, DirectCallOp, Instr, Prepared};
use super::opt_join_calls::thread_jumps;
use super::opt_list_get::{
    is_none_pat, is_some_bind, is_some_wild, scan_drop_opt_prefix, scan_else_none_arm,
    scan_some_bind_prefix,
};
use super::opt_pc::{
    collect_jump_targets, compact_reachable, compute_fallback_pcs, slot_dead_from_pcs,
};
use super::opt_slots::{instr_reads_slot, instr_writes_slot};

#[cfg_attr(target_arch = "wasm32", inline(never))]
pub(super) fn optimize_hamt_get(prepared: &mut Prepared, session_mode: bool) {
    if session_mode {
        return;
    }
    let get_codes = collect_canonical_hamt_get_codes(prepared);
    if get_codes.is_empty() {
        return;
    }
    let mut updated = Vec::new();
    for (idx, func) in prepared.functions.iter().enumerate() {
        if let Some(new_func) = fuse_hamt_get_in_function(prepared, func, &get_codes) {
            updated.push((idx, new_func));
        }
    }
    for (idx, new_func) in updated {
        prepared.functions[idx] = new_func;
    }
}

fn guard_globals_static_ok(prepared: &Prepared, guards: &[(usize, usize)]) -> bool {
    guards.iter().all(|&(g_idx, init_code)| {
        prepared.globals.get(g_idx) == Some(&init_code)
            && matches!(
                prepared.functions.get(init_code).map(|f| f.instructions.as_slice()),
                Some([
                    Instr::Closure { dst, captures, .. },
                    Instr::Return { value },
                ]) if dst == value && captures.is_empty()
            )
    })
}

fn callee_uses_prim_get(func: &CompiledFunction) -> bool {
    func.instructions.iter().any(|ins| {
        matches!(
            ins,
            Instr::Primitive {
                kind: Intrinsic::Hamt(HamtIntrinsic::PrimGet),
                ..
            }
        )
    })
}

fn collect_canonical_hamt_get_codes(prepared: &Prepared) -> BTreeSet<usize> {
    let mut codes = BTreeSet::new();
    for func in &prepared.functions {
        for ins in &func.instructions {
            if let Instr::CallDirect(op) = ins
                && is_canonical_hamt_get_call(prepared, op)
            {
                codes.insert(op.code);
            }
        }
    }
    codes
}

fn is_canonical_hamt_get_call(prepared: &Prepared, op: &DirectCallOp) -> bool {
    if op.dsts.len() != 1
        || op.args.len() != 2
        || op.args[0] == op.args[1]
        || op.guard_globals.len() != 1
        || !guard_globals_static_ok(prepared, &op.guard_globals)
    {
        return false;
    }
    let g_idx = op.guard_globals[0].0;
    let Some(name) = prepared.global_names.get(g_idx) else {
        return false;
    };
    name.module == "HashMap"
        && name.name == "lookup"
        && prepared
            .functions
            .get(op.code)
            .is_some_and(callee_uses_prim_get)
}

struct HamtGetPlan {
    call_pc: usize,
    hit_pc: usize,
    match_pc: usize,
    dst: Option<usize>,
    key: usize,
    map: usize,
    some_drops: Vec<usize>,
    some_body_pc: usize,
    none_drops: Vec<usize>,
    none_body_pc: usize,
}

fn is_commutable_prefix_instr(ins: &Instr, opt: usize, key: usize, map: usize) -> bool {
    matches!(
        ins,
        Instr::Dup { .. } | Instr::Move { .. } | Instr::Literal { .. } | Instr::Drop { .. }
    ) && !instr_reads_slot(ins, opt)
        && !instr_writes_slot(ins, opt)
        && !instr_reads_slot(ins, key)
        && !instr_writes_slot(ins, key)
        && !instr_reads_slot(ins, map)
        && !instr_writes_slot(ins, map)
}

fn scan_some_branch_prefix(
    instrs: &[Instr],
    mut pc: usize,
    opt: usize,
) -> Option<(Option<usize>, Vec<usize>, usize)> {
    let mut drops = Vec::new();
    while let Some(ins) = instrs.get(pc) {
        match *ins {
            Instr::Drop { src } if src == opt => return Some((None, drops, pc + 1)),
            Instr::Drop { src } => {
                drops.push(src);
                pc += 1;
            }
            Instr::ProjectOwned {
                dst,
                object,
                field: 0,
            } if object == opt && !drops.contains(&dst) => {
                return Some((Some(dst), drops, pc + 1));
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
            } if *object == opt && is_some_bind(pattern) => {
                if pc + 2 >= instrs.len() {
                    return None;
                }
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
                    then_pc: some_start,
                    ..
                } = instrs[pc + 2]
                else {
                    return None;
                };
                if m2 != *m || f2 != flag {
                    return None;
                }
                let (v_dst, mut inner_drops, body_pc) =
                    scan_some_bind_prefix(instrs, some_start, opt, *m)?;
                drops.append(&mut inner_drops);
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
                then_pc: some_start,
                ..
            } if *object == opt && is_some_wild(pattern) => {
                let (v_dst, mut inner_drops, body_pc) =
                    scan_some_branch_prefix(instrs, *some_start, opt)?;
                drops.append(&mut inner_drops);
                if v_dst.is_some_and(|d| drops.contains(&d)) {
                    return None;
                }
                return Some(ElseSomeArm {
                    dst: v_dst,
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

#[expect(
    clippy::too_many_lines,
    reason = "matches all Option consumer shapes following HashMap.get"
)]
fn match_hamt_get_consumer(
    instrs: &[Instr],
    call_pc: usize,
    op: &DirectCallOp,
    jump_targets: &BTreeSet<usize>,
    fallback_pcs: &[bool],
) -> Option<HamtGetPlan> {
    let opt = op.dsts[0];
    let key = op.args[0];
    let map = op.args[1];
    let hit_pc = op.hit_pc;
    if hit_pc <= call_pc || hit_pc >= instrs.len() || fallback_pcs[hit_pc] {
        return None;
    }

    let mut match_pc = hit_pc;
    while match_pc < instrs.len()
        && !fallback_pcs[match_pc]
        && (match_pc == hit_pc || !jump_targets.contains(&match_pc))
    {
        if is_commutable_prefix_instr(&instrs[match_pc], opt, key, map) {
            match_pc += 1;
        } else {
            break;
        }
    }
    if match_pc >= instrs.len()
        || fallback_pcs[match_pc]
        || (match_pc > hit_pc && jump_targets.contains(&match_pc))
    {
        return None;
    }

    let (dst, some_drops, some_body_pc, none_drops, none_body_pc, dead_slots): (
        Option<usize>,
        Vec<usize>,
        usize,
        Vec<usize>,
        usize,
        Vec<usize>,
    ) = match &instrs[match_pc] {
        // Shape 1: `MatchBranch(opt, Some(_), some_start, else_start)`
        Instr::MatchBranch {
            object,
            pattern,
            then_pc: some_start,
            else_pc: else_start,
        } if *object == opt && is_some_wild(pattern) => {
            let (v_dst, some_drops, some_body_pc) =
                scan_some_branch_prefix(instrs, *some_start, opt)?;
            let (none_drops, none_body_pc) = scan_else_none_arm(instrs, *else_start, opt, None)?;
            (
                v_dst,
                some_drops,
                some_body_pc,
                none_drops,
                none_body_pc,
                vec![opt],
            )
        }
        // Shape 2: `MatchBranch(opt, None, none_start, else_start)` (e.g. `Option.with_default`)
        Instr::MatchBranch {
            object,
            pattern,
            then_pc: none_start,
            else_pc: else_start,
        } if *object == opt && is_none_pat(pattern) => {
            let (none_drops, none_body_pc) = scan_drop_opt_prefix(instrs, *none_start, opt, None)?;
            let some_arm = scan_else_some_arm(instrs, *else_start, opt)?;
            let mut dead = vec![opt];
            for s in some_arm.extra_dead.into_iter().flatten() {
                dead.push(s);
            }
            (
                some_arm.dst,
                some_arm.drops,
                some_arm.body_pc,
                none_drops,
                none_body_pc,
                dead,
            )
        }
        // Shape 3: `Match(m, opt, Some(v)) + Project(flag, m, 0) + Branch(flag, some, else)`
        Instr::Match {
            dst: m,
            object,
            pattern,
        } if *object == opt && is_some_bind(pattern) => {
            if match_pc + 2 >= instrs.len()
                || jump_targets.contains(&(match_pc + 1))
                || jump_targets.contains(&(match_pc + 2))
            {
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
                vec![opt, *m, flag],
            )
        }
        _ => return None,
    };

    if let Some(d) = dst {
        if d == key || d == map || some_drops.contains(&d) {
            return None;
        }
        if (hit_pc..match_pc)
            .any(|p| instr_reads_slot(&instrs[p], d) || instr_writes_slot(&instrs[p], d))
        {
            return None;
        }
    }

    for &slot in &dead_slots {
        if slot == key
            || slot == map
            || dst == Some(slot)
            || some_drops.contains(&slot)
            || none_drops.contains(&slot)
        {
            return None;
        }
        if (hit_pc..match_pc)
            .any(|p| instr_reads_slot(&instrs[p], slot) || instr_writes_slot(&instrs[p], slot))
        {
            return None;
        }
        if !slot_dead_from_pcs(instrs, call_pc, &[some_body_pc, none_body_pc], slot) {
            return None;
        }
    }

    Some(HamtGetPlan {
        call_pc,
        hit_pc,
        match_pc,
        dst,
        key,
        map,
        some_drops,
        some_body_pc,
        none_drops,
        none_body_pc,
    })
}

fn emit_pad(
    out_instrs: &mut Vec<Instr>,
    out_spans: &mut Vec<Option<MemorySpan>>,
    func: &CompiledFunction,
    plan: &HamtGetPlan,
    drops: &[usize],
    body_pc: usize,
    old_to_new: &[usize],
) -> usize {
    if plan.hit_pc == plan.match_pc && drops.is_empty() {
        return old_to_new[body_pc];
    }
    let span = func.spans[plan.call_pc];
    let start = out_instrs.len();
    for p in plan.hit_pc..plan.match_pc {
        out_instrs.push(func.instructions[p].clone());
        out_spans.push(func.spans[p]);
    }
    for &src in drops {
        out_instrs.push(Instr::Drop { src });
        out_spans.push(span);
    }
    out_instrs.push(Instr::Jump {
        target: old_to_new[body_pc],
    });
    out_spans.push(span);
    start
}

fn fuse_hamt_get_in_function(
    prepared: &Prepared,
    func: &CompiledFunction,
    get_codes: &BTreeSet<usize>,
) -> Option<CompiledFunction> {
    let instrs = &func.instructions;
    let jump_targets = collect_jump_targets(instrs);
    let fallback_pcs = compute_fallback_pcs(instrs);

    let mut plans = Vec::new();
    let mut pc = 0usize;
    while pc < instrs.len() {
        if !fallback_pcs[pc]
            && let Instr::CallDirect(op) = &instrs[pc]
            && get_codes.contains(&op.code)
            && is_canonical_hamt_get_call(prepared, op)
            && let Some(plan) =
                match_hamt_get_consumer(instrs, pc, op, &jump_targets, &fallback_pcs)
        {
            pc = plan.match_pc + 1;
            plans.push(plan);
            continue;
        }
        pc += 1;
    }
    if plans.is_empty() {
        return None;
    }

    let old_len = instrs.len();
    let mut plan_by_pc: Vec<Option<usize>> = vec![None; old_len];
    for (idx, plan) in plans.iter().enumerate() {
        plan_by_pc[plan.call_pc] = Some(idx);
    }

    // Reserve one extra slot right before each fused `CallDirect` so every
    // existing jump into `call_pc` enters `HamtGetBranch`, while `fallback_pc`
    // lands on the untouched original `CallDirect` at `new_pc + 1`.
    let mut old_to_new = vec![0usize; old_len + 1];
    let mut out_len = 0usize;
    for old_pc in 0..old_len {
        old_to_new[old_pc] = out_len;
        out_len += 1 + usize::from(plan_by_pc[old_pc].is_some());
    }
    old_to_new[old_len] = out_len;

    let mut new_instrs = Vec::with_capacity(out_len + plans.len() * 6);
    let mut new_spans = Vec::with_capacity(out_len + plans.len() * 6);
    for old_pc in 0..old_len {
        if let Some(plan_idx) = plan_by_pc[old_pc] {
            let plan = &plans[plan_idx];
            new_instrs.push(Instr::HamtGetBranch {
                dst: plan.dst,
                key: plan.key,
                map: plan.map,
                some_pc: 0,
                none_pc: 0,
                fallback_pc: old_to_new[old_pc] + 1,
            });
            new_spans.push(func.spans[old_pc]);
        }
        let mut ins = instrs[old_pc].clone();
        ins.remap_pc_targets_in_place(|t| old_to_new[t]);
        new_instrs.push(ins);
        new_spans.push(func.spans[old_pc]);
    }

    for plan in &plans {
        let some_pc = emit_pad(
            &mut new_instrs,
            &mut new_spans,
            func,
            plan,
            &plan.some_drops,
            plan.some_body_pc,
            &old_to_new,
        );
        let none_pc = emit_pad(
            &mut new_instrs,
            &mut new_spans,
            func,
            plan,
            &plan.none_drops,
            plan.none_body_pc,
            &old_to_new,
        );
        let branch_pc = old_to_new[plan.call_pc];
        if let Instr::HamtGetBranch {
            some_pc: spc,
            none_pc: npc,
            ..
        } = &mut new_instrs[branch_pc]
        {
            *spc = some_pc;
            *npc = none_pc;
        }
    }

    let mut updated = func.clone();
    updated.instructions = new_instrs;
    updated.spans = new_spans;
    thread_jumps(&mut updated.instructions);
    compact_reachable(&mut updated);
    Some(updated)
}
