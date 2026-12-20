//! Scalarized multi-register return optimization (`Instr::ReturnMulti` +
//! multi-dst `Instr::CallDirect`) for `#1819`.
//!
//! Identifies direct entry points whose every `Return` constructs the same
//! small tuple, tagged constructor, or fixed-label record (plus optional
//! self-tail-calls), synthesizes a multi-return clone ending in `ReturnMulti`,
//! and rewrites callers that immediately unpack the returned aggregate to
//! receive its fields straight into registers with zero aggregate allocation.

use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::memory::{CodeId, MemorySpan};

use super::block_table::compute_block_lengths;
use super::opcode::{CompiledFunction, DirectCallOp, Immediate, Instr, Prepared};
use super::opt_direct_body::is_hoistable_arg_instr;
use super::opt_pc::{collect_jump_targets, compute_fallback_pcs, rewrite_with_pc_map};
use super::opt_scalarize_call::ParamPlan;
use super::opt_scalarize_match::{
    CalleeRetPlan, RetAggShape, analyze_callee_returns, match_caller_helper_con,
    match_caller_match_con,
};
use super::opt_scalarize_synth::{synthesize_scalar_arg_fn, synthesize_sret_fn};
use super::opt_slots::{instr_reads_slot, instr_writes_slot};
use super::opt_synth::{MAX_SCALARIZED_FUNCTIONS, can_synth, register_synth_function};

enum UnpackKind {
    Inline {
        death_pc: usize,
        field_dsts: Vec<Option<usize>>,
        intervening_pcs: Vec<usize>,
    },
    HelperCall {
        helper_pc: usize,
        helper_code: usize,
        param_idx: usize,
        is_tail: bool,
        tag_id: usize,
        arity: usize,
    },
}

struct CallerUnpackSite {
    call_pc: usize,
    kind: UnpackKind,
}

/// Runs multi-register return scalarization over `prepared`.
pub(super) fn optimize_scalarized_returns(
    prepared: &mut Prepared,
    session_mode: bool,
    next_ir: &mut CodeId,
    created: &mut usize,
) {
    // 1. Collect single-dst `CallDirect` targets and analyze which return a
    //    uniform small aggregate on every exit path.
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
    let mut ret_plans: BTreeMap<usize, CalleeRetPlan> = BTreeMap::new();
    for code in call_targets {
        if let Some(plan) = analyze_callee_returns(&prepared.functions[code], code) {
            ret_plans.insert(code, plan);
        }
    }
    if ret_plans.is_empty() {
        return;
    }

    // 2. Scan callers to find which `ret_plans` have >= 1 unpacking call site.
    let mut used_callees = BTreeSet::new();
    for func in &prepared.functions {
        let jump_targets = collect_jump_targets(&func.instructions);
        let fallback_pcs = compute_fallback_pcs(&func.instructions);
        for (pc, instr) in func.instructions.iter().enumerate() {
            if fallback_pcs[pc] {
                continue;
            }
            if let Instr::CallDirect(op) = instr
                && op.dsts.len() == 1
                && let Some(plan) = ret_plans.get(&op.code)
                && match_caller_unpack(
                    prepared,
                    func,
                    pc,
                    op,
                    &plan.shape,
                    &jump_targets,
                    &fallback_pcs,
                )
                .is_some()
            {
                used_callees.insert(op.code);
            }
        }
    }
    if used_callees.is_empty() {
        return;
    }

    // 3. Synthesize `f_sret` for each used callee.
    let mut sret_codes: BTreeMap<usize, (usize, RetAggShape)> = BTreeMap::new();
    for base_code in used_callees {
        if *created >= MAX_SCALARIZED_FUNCTIONS || !can_synth(prepared, 1) {
            break;
        }
        let plan = &ret_plans[&base_code];
        let sret_code = prepared.functions.len();
        let Some(sret_fn) = synthesize_sret_fn(&prepared.functions[base_code], plan, sret_code)
        else {
            continue;
        };
        let registered =
            register_synth_function(prepared, sret_fn, base_code, session_mode, next_ir);
        debug_assert_eq!(registered, sret_code);
        sret_codes.insert(base_code, (sret_code, plan.shape.clone()));
        *created += 1;
    }
    if sret_codes.is_empty() {
        return;
    }

    // 4. Rewrite unpacking `CallDirect` sites across all functions.
    let mut helper_sarg_cache: BTreeMap<(usize, usize, usize, usize), usize> = BTreeMap::new();
    for func_idx in 0..prepared.functions.len() {
        rewrite_ret_sites_in_function(
            prepared,
            func_idx,
            &sret_codes,
            &mut helper_sarg_cache,
            session_mode,
            next_ir,
            created,
        );
    }
}

/// Checks whether the instructions starting at `op.hit_pc` immediately unpack
/// `op.dsts[0]` (matching `shape`), kill `op.dsts[0]` at `death_pc`, and never
/// reference `op.dsts[0]` anywhere else in `func`.
#[expect(
    clippy::too_many_lines,
    reason = "single-pass caller unpack recognizer over inline MatchCon, helper call, and field projection forms"
)]
fn match_caller_unpack(
    prepared: &Prepared,
    func: &CompiledFunction,
    call_pc: usize,
    op: &DirectCallOp,
    shape: &RetAggShape,
    jump_targets: &BTreeSet<usize>,
    fallback_pcs: &[bool],
) -> Option<CallerUnpackSite> {
    let ret_slot = op.dsts[0];
    let start = op.hit_pc;
    let len = func.instructions.len();
    if start >= len || fallback_pcs[start] {
        return None;
    }

    // Check for `match call(...) with | Con u v -> ...` right at `op.hit_pc`.
    if let RetAggShape::Tagged { tag, arity } = shape
        && let Some((death_pc, field_dsts)) = match_caller_match_con(
            prepared,
            func,
            start,
            ret_slot,
            *tag,
            *arity,
            jump_targets,
            fallback_pcs,
        )
    {
        return Some(CallerUnpackSite {
            call_pc,
            kind: UnpackKind::Inline {
                death_pc,
                field_dsts,
                intervening_pcs: Vec::new(),
            },
        });
    }
    if let RetAggShape::Tagged { tag, arity } = shape
        && let Some((helper_code, param_idx, is_tail)) =
            match_caller_helper_con(prepared, func, start, ret_slot, *tag, *arity, fallback_pcs)
    {
        return Some(CallerUnpackSite {
            call_pc,
            kind: UnpackKind::HelperCall {
                helper_pc: start,
                helper_code,
                param_idx,
                is_tail,
                tag_id: *tag,
                arity: *arity,
            },
        });
    }

    let arity = shape.arity();
    let mut field_dsts: Vec<Option<usize>> = vec![None; arity];
    let mut seen_dsts = BTreeSet::new();
    let mut intervening_pcs = Vec::new();
    let mut death_pc = None;
    let mut pc = start;

    while pc < len {
        if pc > start && jump_targets.contains(&pc) {
            return None;
        }
        if fallback_pcs[pc] {
            return None;
        }
        let ins = &func.instructions[pc];
        if !instr_reads_slot(ins, ret_slot) && !instr_writes_slot(ins, ret_slot) {
            if !is_hoistable_arg_instr(ins) {
                return None;
            }
            // Intervening instructions moved to `after_pc` must not overwrite
            // any projected destination slot.
            if seen_dsts.iter().any(|&d| instr_writes_slot(ins, d)) {
                return None;
            }
            intervening_pcs.push(pc);
            pc += 1;
            continue;
        }
        match (ins, shape) {
            (Instr::Project { dst, object, field }, RetAggShape::Tagged { arity, .. })
                if *object == ret_slot && *dst != ret_slot && *field < *arity =>
            {
                if field_dsts[*field].is_some()
                    || !seen_dsts.insert(*dst)
                    || intervening_pcs.iter().any(|&ip| {
                        instr_reads_slot(&func.instructions[ip], *dst)
                            || instr_writes_slot(&func.instructions[ip], *dst)
                    })
                {
                    return None;
                }
                field_dsts[*field] = Some(*dst);
            }
            (Instr::ProjectOwned { dst, object, field }, RetAggShape::Tagged { arity, .. })
                if *object == ret_slot && *dst != ret_slot && *field < *arity =>
            {
                if field_dsts[*field].is_some()
                    || !seen_dsts.insert(*dst)
                    || intervening_pcs.iter().any(|&ip| {
                        instr_reads_slot(&func.instructions[ip], *dst)
                            || instr_writes_slot(&func.instructions[ip], *dst)
                    })
                {
                    return None;
                }
                field_dsts[*field] = Some(*dst);
                death_pc = Some(pc);
                break;
            }
            (
                Instr::Field {
                    dst, object, field, ..
                }
                | Instr::FieldSlot {
                    dst, object, field, ..
                },
                RetAggShape::Record { labels },
            ) if *object == ret_slot && *dst != ret_slot => {
                let idx = labels.iter().position(|k| k == field)?;
                if field_dsts[idx].is_some()
                    || !seen_dsts.insert(*dst)
                    || intervening_pcs.iter().any(|&ip| {
                        instr_reads_slot(&func.instructions[ip], *dst)
                            || instr_writes_slot(&func.instructions[ip], *dst)
                    })
                {
                    return None;
                }
                field_dsts[idx] = Some(*dst);
            }
            (Instr::Drop { src }, _) if *src == ret_slot => {
                death_pc = Some(pc);
                break;
            }
            _ => return None,
        }
        pc += 1;
    }

    let d_pc = death_pc?;
    if seen_dsts.is_empty() {
        return None;
    }
    if func.instructions[(d_pc + 1)..]
        .iter()
        .any(|ins| instr_reads_slot(ins, ret_slot) || instr_writes_slot(ins, ret_slot))
    {
        return None;
    }
    Some(CallerUnpackSite {
        call_pc,
        kind: UnpackKind::Inline {
            death_pc: d_pc,
            field_dsts,
            intervening_pcs,
        },
    })
}

#[expect(
    clippy::too_many_lines,
    reason = "rewrites both inline unpack and helper-call unpack ReturnMulti sites"
)]
fn rewrite_ret_sites_in_function(
    prepared: &mut Prepared,
    func_idx: usize,
    sret_codes: &BTreeMap<usize, (usize, RetAggShape)>,
    helper_sarg_cache: &mut BTreeMap<(usize, usize, usize, usize), usize>,
    session_mode: bool,
    next_ir: &mut CodeId,
    created: &mut usize,
) {
    let func_snapshot = prepared.functions[func_idx].clone();
    let func = &func_snapshot;
    let jump_targets = collect_jump_targets(&func.instructions);
    let fallback_pcs = compute_fallback_pcs(&func.instructions);

    let mut sites: Vec<(CallerUnpackSite, usize)> = Vec::new();
    for (pc, instr) in func.instructions.iter().enumerate() {
        if fallback_pcs[pc] {
            continue;
        }
        let Instr::CallDirect(op) = instr else {
            continue;
        };
        if op.dsts.len() != 1 {
            continue;
        }
        let Some((sret_code, shape)) = sret_codes.get(&op.code) else {
            continue;
        };
        if let Some(site) =
            match_caller_unpack(prepared, func, pc, op, shape, &jump_targets, &fallback_pcs)
        {
            sites.push((site, *sret_code));
        }
    }
    if sites.is_empty() {
        return;
    }

    let mut next_slot = func.slots;
    let mut repls: Vec<Vec<(Instr, Option<MemorySpan>)>> = func
        .instructions
        .iter()
        .zip(&func.spans)
        .map(|(ins, &sp)| vec![(ins.clone(), sp)])
        .collect();
    let mut hit_targets: Vec<(usize, usize, usize)> = Vec::new();
    let mut jump_after_helper: Vec<(usize, usize, usize)> = Vec::new();

    for (site, sret_code) in sites {
        let Instr::CallDirect(old_op) = &func.instructions[site.call_pc] else {
            continue;
        };
        match site.kind {
            UnpackKind::Inline {
                death_pc,
                field_dsts,
                intervening_pcs,
            } => {
                let mut dsts = Vec::with_capacity(field_dsts.len());
                let mut unused_slots = Vec::new();
                for slot_opt in &field_dsts {
                    if let Some(d) = slot_opt {
                        dsts.push(*d);
                    } else {
                        let s = next_slot;
                        next_slot += 1;
                        dsts.push(s);
                        unused_slots.push(s);
                    }
                }
                let new_op = Box::new(DirectCallOp {
                    dsts,
                    code: sret_code,
                    args: old_op.args.clone(),
                    guard_globals: old_op.guard_globals.clone(),
                    hit_pc: 0,
                });
                repls[site.call_pc] = vec![(Instr::CallDirect(new_op), func.spans[site.call_pc])];
                let mut death_chunk =
                    vec![(func.instructions[death_pc].clone(), func.spans[death_pc])];
                for &u_slot in &unused_slots {
                    death_chunk.push((
                        Instr::Literal {
                            dst: u_slot,
                            value: Immediate::Unit,
                        },
                        func.spans[death_pc],
                    ));
                }
                let hit_rel = death_chunk.len();
                for &u_slot in &unused_slots {
                    death_chunk.push((Instr::Drop { src: u_slot }, func.spans[death_pc]));
                }
                for &ip in &intervening_pcs {
                    death_chunk.push((func.instructions[ip].clone(), func.spans[ip]));
                    repls[ip].clear();
                }
                repls[death_pc] = death_chunk;
                hit_targets.push((site.call_pc, death_pc, hit_rel));
            }
            UnpackKind::HelperCall {
                helper_pc,
                helper_code,
                param_idx,
                is_tail,
                tag_id,
                arity,
            } => {
                let key = (helper_code, param_idx, tag_id, arity);
                let helper_sarg = if let Some(&cached) = helper_sarg_cache.get(&key) {
                    cached
                } else {
                    if *created >= MAX_SCALARIZED_FUNCTIONS || !can_synth(prepared, 1) {
                        continue;
                    }
                    let base_helper = &prepared.functions[helper_code];
                    let mut plan = vec![ParamPlan::Keep; base_helper.params.len()];
                    plan[param_idx] = ParamPlan::MatchCon { tag_id, arity };
                    let Some(sarg_fn) = synthesize_scalar_arg_fn(prepared, base_helper, &plan)
                    else {
                        continue;
                    };
                    let new_code = register_synth_function(
                        prepared,
                        sarg_fn,
                        helper_code,
                        session_mode,
                        next_ir,
                    );
                    *created += 1;
                    helper_sarg_cache.insert(key, new_code);
                    new_code
                };

                let mut field_dsts = Vec::with_capacity(arity);
                for _ in 0..arity {
                    field_dsts.push(next_slot);
                    next_slot += 1;
                }
                let new_op = Box::new(DirectCallOp {
                    dsts: field_dsts.clone(),
                    code: sret_code,
                    args: old_op.args.clone(),
                    guard_globals: old_op.guard_globals.clone(),
                    hit_pc: 0,
                });
                repls[site.call_pc] = vec![(Instr::CallDirect(new_op), func.spans[site.call_pc])];

                let (h_dst, old_args) = match &func.instructions[helper_pc] {
                    Instr::Call { dst, args, .. } | Instr::TailCall { dst, args, .. } => {
                        (*dst, args)
                    }
                    _ => continue,
                };
                let mut new_args = Vec::with_capacity(old_args.len() - 1 + arity);
                for (i, &a) in old_args.iter().enumerate() {
                    if i == param_idx {
                        new_args.extend_from_slice(&field_dsts);
                    } else {
                        new_args.push(a);
                    }
                }
                let fast_helper_call = if is_tail {
                    Instr::TailCall {
                        dst: h_dst,
                        code: helper_sarg,
                        args: new_args,
                    }
                } else {
                    Instr::Call {
                        dst: h_dst,
                        code: helper_sarg,
                        args: new_args,
                    }
                };
                // Fallback path runs original helper_call then jumps past `fast_helper_call`.
                let mut h_chunk = vec![
                    (func.instructions[helper_pc].clone(), func.spans[helper_pc]),
                    (Instr::Jump { target: 0 }, func.spans[helper_pc]),
                ];
                let hit_rel = h_chunk.len();
                h_chunk.push((fast_helper_call, func.spans[helper_pc]));
                repls[helper_pc] = h_chunk;
                hit_targets.push((site.call_pc, helper_pc, hit_rel));
                jump_after_helper.push((helper_pc, 1, helper_pc + 1));
            }
        }
    }

    let mut starts = vec![0usize; func.instructions.len() + 1];
    let mut acc = 0usize;
    for (i, chunk) in repls.iter().enumerate() {
        starts[i] = acc;
        acc += chunk.len();
    }
    starts[func.instructions.len()] = acc;

    let (mut new_instrs, new_spans) = rewrite_with_pc_map(repls, &[]);
    for (old_call_pc, old_anchor, hit_rel) in hit_targets {
        let new_call_pc = starts[old_call_pc];
        let target_pc = if hit_rel < (starts[old_anchor + 1] - starts[old_anchor]) {
            starts[old_anchor] + hit_rel
        } else {
            starts[old_anchor + 1]
        };
        if let Instr::CallDirect(op) = &mut new_instrs[new_call_pc] {
            op.hit_pc = target_pc;
        }
    }
    for (old_helper_pc, rel_jmp, old_after) in jump_after_helper {
        let jmp_pc = starts[old_helper_pc] + rel_jmp;
        let target = starts[old_after];
        if let Instr::Jump { target: t } = &mut new_instrs[jmp_pc] {
            *t = target;
        }
    }

    let block_len = compute_block_lengths(&new_instrs);
    let func_mut = &mut prepared.functions[func_idx];
    func_mut.slots = next_slot;
    func_mut.instructions = new_instrs;
    func_mut.spans = new_spans;
    func_mut.block_len = block_len;
}
