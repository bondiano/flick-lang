//! Intra-frame join-call splicing pass (`#1855`).
//!
//! Flick lowers non-tail `if`/`else`, `&&`/`||`, and `match` arm chains (such as
//! those mutating `mut` locals inside `while` loop bodies) into reserved
//! `Helper` functions invoked with [`Instr::Call`] / [`Instr::TailCall`]. This
//! pass splices eligible non-recursive helper bodies directly into the caller's
//! instruction stream using intra-frame jumps, removing the per-iteration frame
//! push/pop overhead.
//!
//! Unlike [`super::opt_short_apply`], join-call splicing targets static
//! [`Instr::Call`] / [`Instr::TailCall`] sites (never dynamic closures) and
//! emits no [`Instr::GuardInlined`], so zero-frame loop execution works even
//! under sandboxed stack-depth limits (`flick-vm-wasm`) and inside native
//! regions. The Engine maintains `current_evidence == frames.last().evidence`
//! across continuation resumes (`c_restore_evidence`) and fiber switches;
//! soundness of the join-call splice model (`Flick.Bytecode.joinCalls_sim`,
//! `Flick.Bytecode.optimizeAll_sim`) is proved in Lean in
//! `formal/Formal/Bytecode/Opt/JoinCalls.lean`.

use std::collections::BTreeSet;

use flick_core::ir::memory::MemorySpan;

use super::opcode::{CompiledFunction, DirectCallOp, Immediate, Instr, Prepared};
use super::opt_list_get_inline::takes_found_item;
use super::opt_pc::{
    Reachability, collect_jump_targets, compute_fallback_pcs, compute_live_ref_counts,
};
use super::opt_slots::instr_writes_slot;
use super::verify_bytecode_opt::function_return_arity;

const MAX_ROUNDS: usize = 32;
const MAX_JOIN_HELPER_INSTRS: usize = 256;
pub(super) const MAX_CALLER_INSTRS: usize = 2048;
pub(super) const MAX_CALLER_SLOTS: usize = 2048;

pub(super) struct SpliceSite {
    pub(super) pc: usize,
    pub(super) span_len: usize,
    pub(super) dst: usize,
    pub(super) is_tail: bool,
    pub(super) target_code: usize,
    pub(super) args: Vec<usize>,
    pub(super) span: Option<MemorySpan>,
    pub(super) direct_params: bool,
    pub(super) direct_ret: Option<usize>,
}

pub(super) enum ChunkPlan {
    Keep {
        old_pc: usize,
    },
    Splice {
        site: SpliceSite,
        base_slot: usize,
        callee_offsets: Vec<usize>,
        total_len: usize,
    },
}

/// Returns `true` when `instr` mutates or terminates per-frame resources or
/// handler boundaries that must remain scoped to a separate call frame.
pub(super) const fn is_frame_scoped_instr(instr: &Instr) -> bool {
    matches!(
        instr,
        Instr::VarMake { .. }
            | Instr::SeqOpen { .. }
            | Instr::Try { .. }
            | Instr::TryCall(_)
            | Instr::EffectCatchDefect { .. }
            | Instr::Handle { .. }
            | Instr::ReturnMulti { .. }
            | Instr::FunctionBoundary { .. }
    ) || matches!(instr, Instr::TailCallDirect(op) if op.dsts.len() != 1)
}

fn is_target_eligible(
    prepared: &Prepared,
    caller_code: usize,
    target_code: usize,
    args: &[usize],
    global_inits: &BTreeSet<usize>,
    reachable: &Reachability,
    live_ref_counts: &[usize],
) -> bool {
    if target_code == caller_code
        || target_code >= prepared.functions.len()
        || global_inits.contains(&target_code)
    {
        return false;
    }
    // Reject recursive/mutually-recursive targets unless `target_code` is a
    // unique single-caller helper arm of a live caller, which collapses the
    // match-arm chain cleanly into the cycle head without duplication.
    let acyclic = !reachable.is_recursive(target_code, caller_code);
    let unique_arm = live_ref_counts.get(caller_code).copied().unwrap_or(0) > 0
        && live_ref_counts.get(target_code).copied().unwrap_or(0) == 1;
    let target_fn = &prepared.functions[target_code];
    let len = target_fn.instructions.len();
    if !(acyclic
        || unique_arm
        || live_ref_counts.get(target_code) == Some(&2)
            && takes_found_item(prepared, caller_code, target_code, args)
            && !reachable.repeats_among_arms(target_code, live_ref_counts))
    {
        return false;
    }
    if !target_fn.debug.joins_caller
        || len > MAX_JOIN_HELPER_INSTRS
        || function_return_arity(target_fn) != 1
    {
        return false;
    }
    !target_fn.instructions.iter().any(is_frame_scoped_instr)
}

pub(super) fn has_distinct_elements(slots: &[usize]) -> bool {
    let mut seen = BTreeSet::new();
    slots.iter().all(|&s| seen.insert(s))
}

pub(super) fn can_bind_params_directly(
    target_fn: &CompiledFunction,
    args: &[usize],
    dst: usize,
    is_tail: bool,
) -> bool {
    (is_tail || !args.contains(&dst))
        && target_fn.params.iter().all(|&p| p < target_fn.slots)
        && has_distinct_elements(&target_fn.params)
        && !target_fn
            .instructions
            .iter()
            .any(|ins| target_fn.params.iter().any(|&p| instr_writes_slot(ins, p)))
}

fn callee_instr_emitted_len(
    instr: &Instr,
    is_last: bool,
    is_tail: bool,
    direct_ret: Option<usize>,
) -> usize {
    if is_tail {
        return 1;
    }
    match instr {
        Instr::Return { value } if direct_ret == Some(*value) => usize::from(!is_last),
        Instr::Return { .. }
        | Instr::ReturnUnit
        | Instr::TailCall { .. }
        | Instr::TailApply { .. } => {
            if is_last {
                1
            } else {
                2
            }
        }
        _ => 1,
    }
}

pub(super) fn compute_callee_offsets(
    callee: &CompiledFunction,
    is_tail: bool,
    direct_ret: Option<usize>,
) -> (Vec<usize>, usize) {
    let len = callee.instructions.len();
    let mut offsets = Vec::with_capacity(len + 1);
    let mut cur = 0usize;
    for (k, instr) in callee.instructions.iter().enumerate() {
        offsets.push(cur);
        cur += callee_instr_emitted_len(instr, k + 1 == len, is_tail, direct_ret);
    }
    offsets.push(cur);
    (offsets, cur)
}

fn plan_function_splices(
    prepared: &Prepared,
    caller_code: usize,
    global_inits: &BTreeSet<usize>,
    reachable: &Reachability,
    live_ref_counts: &[usize],
    session_mode: bool,
) -> Option<(Vec<ChunkPlan>, usize)> {
    let caller = &prepared.functions[caller_code];
    let old_len = caller.instructions.len();
    if old_len >= MAX_CALLER_INSTRS || caller.slots >= MAX_CALLER_SLOTS {
        return None;
    }
    let jump_targets = collect_jump_targets(&caller.instructions);
    let fallback_pcs = compute_fallback_pcs(&caller.instructions);

    let mut next_slots = caller.slots;
    let mut projected_len = 0usize;
    let mut plans = Vec::with_capacity(old_len);
    let mut any_spliced = false;

    let mut pc = 0usize;
    while pc < old_len {
        let candidate = if fallback_pcs[pc] {
            None
        } else {
            match &caller.instructions[pc] {
                Instr::Call { dst, code, args } if pc + 1 < old_len => {
                    Some((*dst, *code, args, 1usize, false))
                }
                Instr::TailCall { dst, code, args }
                    if !session_mode
                        && pc + 1 < old_len
                        && !jump_targets.contains(&(pc + 1))
                        && !fallback_pcs[pc + 1]
                        && matches!(caller.instructions[pc + 1], Instr::Return { value } if value == *dst) =>
                {
                    Some((*dst, *code, args, 2usize, true))
                }
                _ => None,
            }
        };

        if let Some((dst, code, args, span_len, is_tail)) = candidate
            && is_target_eligible(
                prepared,
                caller_code,
                code,
                args,
                global_inits,
                reachable,
                live_ref_counts,
            )
        {
            let target_fn = &prepared.functions[code];
            if target_fn.params.len() == args.len()
                && has_distinct_elements(args)
                && let Some(new_slot_count) = next_slots.checked_add(target_fn.slots)
                && new_slot_count <= MAX_CALLER_SLOTS
            {
                let direct_params = can_bind_params_directly(target_fn, args, dst, is_tail);
                let (callee_offsets, body_len) = compute_callee_offsets(target_fn, is_tail, None);
                let prefix_len = if direct_params { 0 } else { args.len() };
                let chunk_len = prefix_len + body_len;
                let remaining_old = old_len - pc - span_len;
                if projected_len + chunk_len + remaining_old <= MAX_CALLER_INSTRS {
                    let base_slot = next_slots;
                    next_slots = new_slot_count;
                    projected_len += chunk_len;
                    any_spliced = true;
                    plans.push(ChunkPlan::Splice {
                        site: SpliceSite {
                            pc,
                            span_len,
                            dst,
                            is_tail,
                            target_code: code,
                            args: args.clone(),
                            span: caller.spans[pc],
                            direct_params,
                            direct_ret: None,
                        },
                        base_slot,
                        callee_offsets,
                        total_len: chunk_len,
                    });
                    pc += span_len;
                    continue;
                }
            }
        }
        projected_len += 1;
        plans.push(ChunkPlan::Keep { old_pc: pc });
        pc += 1;
    }

    any_spliced.then_some((plans, next_slots))
}

pub(super) fn emit_splice_site(
    target_fn: &CompiledFunction,
    site: &SpliceSite,
    base_slot: usize,
    callee_offsets: &[usize],
    after_pc: usize,
    out_instrs: &mut Vec<Instr>,
    out_spans: &mut Vec<Option<MemorySpan>>,
) {
    let mut slot_map: Vec<usize> = (0..target_fn.slots).map(|s| base_slot + s).collect();
    if site.direct_params {
        for (&param_slot, &arg_slot) in target_fn.params.iter().zip(&site.args) {
            slot_map[param_slot] = arg_slot;
        }
    } else {
        for (&param_slot, &arg_slot) in target_fn.params.iter().zip(&site.args) {
            out_instrs.push(Instr::Move {
                dst: slot_map[param_slot],
                src: arg_slot,
            });
            out_spans.push(site.span);
        }
    }
    if let Some(ret_slot) = site.direct_ret {
        slot_map[ret_slot] = site.dst;
    }
    let map_slot = |s: usize| slot_map[s];

    let callee_base_pc = out_instrs.len();
    let map_pc = |k: usize| callee_base_pc + callee_offsets[k];
    let target_len = target_fn.instructions.len();

    for (k, orig_instr) in target_fn.instructions.iter().enumerate() {
        let span = target_fn.spans[k].or(site.span);
        let is_last = k + 1 == target_len;
        if site.is_tail {
            out_instrs.push(orig_instr.remap_slots_and_pcs(map_slot, map_pc));
            out_spans.push(span);
            continue;
        }
        match orig_instr {
            Instr::Return { value } => {
                let mapped = map_slot(*value);
                if mapped != site.dst {
                    out_instrs.push(Instr::Move {
                        dst: site.dst,
                        src: mapped,
                    });
                    out_spans.push(span);
                }
                if !is_last {
                    out_instrs.push(Instr::Jump { target: after_pc });
                    out_spans.push(None);
                }
            }
            Instr::ReturnUnit => {
                out_instrs.push(Instr::Literal {
                    dst: site.dst,
                    value: Immediate::Unit,
                });
                out_spans.push(span);
                if !is_last {
                    out_instrs.push(Instr::Jump { target: after_pc });
                    out_spans.push(None);
                }
            }
            Instr::TailCall { dst: _, code, args } => {
                out_instrs.push(Instr::Call {
                    dst: site.dst,
                    code: *code,
                    args: args.iter().map(|&s| map_slot(s)).collect(),
                });
                out_spans.push(span);
                if !is_last {
                    out_instrs.push(Instr::Jump { target: after_pc });
                    out_spans.push(None);
                }
            }
            Instr::TailApply {
                dst: _,
                function,
                argument,
            } => {
                out_instrs.push(Instr::Apply {
                    dst: site.dst,
                    function: map_slot(*function),
                    argument: map_slot(*argument),
                });
                out_spans.push(span);
                if !is_last {
                    out_instrs.push(Instr::Jump { target: after_pc });
                    out_spans.push(None);
                }
            }
            Instr::TailCallDirect(op) => {
                out_instrs.push(Instr::CallDirect(Box::new(DirectCallOp {
                    dsts: vec![site.dst],
                    code: op.code,
                    args: op.args.iter().map(|&s| map_slot(s)).collect(),
                    guard_globals: op.guard_globals.clone(),
                    hit_pc: after_pc,
                })));
                out_spans.push(span);
            }
            _ => {
                out_instrs.push(orig_instr.remap_slots_and_pcs(map_slot, map_pc));
                out_spans.push(span);
            }
        }
    }
}

/// Applies planned chunks to `caller_code`, returning the rewritten function
/// with threaded branch/jump targets.
pub(super) fn apply_chunk_plans(
    prepared: &Prepared,
    caller_code: usize,
    plans: Vec<ChunkPlan>,
    next_slots: usize,
) -> CompiledFunction {
    let caller = &prepared.functions[caller_code];
    let old_len = caller.instructions.len();

    let mut old_to_new_pc = Vec::with_capacity(old_len + 1);
    let mut cursor = 0usize;
    for plan in &plans {
        match plan {
            ChunkPlan::Keep { .. } => {
                old_to_new_pc.push(cursor);
                cursor += 1;
            }
            ChunkPlan::Splice {
                site, total_len, ..
            } => {
                for _ in 0..site.span_len {
                    old_to_new_pc.push(cursor);
                }
                cursor += *total_len;
            }
        }
    }
    old_to_new_pc.push(cursor);

    let mut out_instrs = Vec::with_capacity(cursor);
    let mut out_spans = Vec::with_capacity(cursor);

    for plan in plans {
        match plan {
            ChunkPlan::Keep { old_pc } => {
                let mut instr = caller.instructions[old_pc].clone();
                instr.remap_pc_targets_in_place(|t| old_to_new_pc[t]);
                out_instrs.push(instr);
                out_spans.push(caller.spans[old_pc]);
            }
            ChunkPlan::Splice {
                site,
                base_slot,
                callee_offsets,
                ..
            } => {
                let target_fn = &prepared.functions[site.target_code];
                let after_pc = old_to_new_pc[site.pc + site.span_len];
                emit_splice_site(
                    target_fn,
                    &site,
                    base_slot,
                    &callee_offsets,
                    after_pc,
                    &mut out_instrs,
                    &mut out_spans,
                );
            }
        }
    }

    thread_jumps(&mut out_instrs);

    let mut updated = caller.clone();
    updated.slots = next_slots;
    updated.instructions = out_instrs;
    updated.spans = out_spans;
    updated
}

/// Short-circuits branch and jump targets that point directly to unconditional
/// [`Instr::Jump`] instructions without touching guarded fast-path skip PCs.
pub(super) fn thread_jumps(instrs: &mut [Instr]) {
    let len = instrs.len();
    let jump_next: Vec<Option<usize>> = instrs
        .iter()
        .map(|ins| match ins {
            Instr::Jump { target } if *target < len => Some(*target),
            _ => None,
        })
        .collect();
    let resolve = |mut target: usize| -> usize {
        for _ in 0..len {
            if let Some(Some(next)) = jump_next.get(target)
                && *next != target
            {
                target = *next;
            } else {
                break;
            }
        }
        target
    };
    for (pc, instr) in instrs.iter_mut().enumerate() {
        match instr {
            Instr::Jump { target } => {
                let next = resolve(*target);
                if next != pc {
                    *target = next;
                }
            }
            Instr::Branch {
                then_pc, else_pc, ..
            }
            | Instr::CompareBranch {
                then_pc, else_pc, ..
            }
            | Instr::MatchBranch {
                then_pc, else_pc, ..
            }
            | Instr::ListGetBranch {
                some_pc: then_pc,
                none_pc: else_pc,
                ..
            }
            | Instr::StringCharCodeAtBranch {
                some_pc: then_pc,
                none_pc: else_pc,
                ..
            } => {
                *then_pc = resolve(*then_pc);
                *else_pc = resolve(*else_pc);
            }
            Instr::CompareOrdBranch {
                lt_pc,
                eq_pc,
                gt_pc,
                ..
            }
            | Instr::SeqNextBranch {
                some_pc: lt_pc,
                none_pc: eq_pc,
                fallback_pc: gt_pc,
                ..
            }
            | Instr::HamtGetBranch {
                some_pc: lt_pc,
                none_pc: eq_pc,
                fallback_pc: gt_pc,
                ..
            } => {
                *lt_pc = resolve(*lt_pc);
                *eq_pc = resolve(*eq_pc);
                *gt_pc = resolve(*gt_pc);
            }
            Instr::SwitchTag(op) => {
                for arm in &mut op.arms {
                    arm.target_pc = resolve(arm.target_pc);
                }
                op.default_pc = resolve(op.default_pc);
            }
            _ => {}
        }
    }
}

fn splice_function(
    prepared: &Prepared,
    caller_code: usize,
    global_inits: &BTreeSet<usize>,
    reachable: &Reachability,
    live_ref_counts: &[usize],
    session_mode: bool,
) -> Option<CompiledFunction> {
    let (plans, next_slots) = plan_function_splices(
        prepared,
        caller_code,
        global_inits,
        reachable,
        live_ref_counts,
        session_mode,
    )?;
    Some(apply_chunk_plans(prepared, caller_code, plans, next_slots))
}

/// Splices non-recursive join/branch/match helper calls directly into callers'
/// instruction streams using intra-frame jumps.
#[cfg_attr(target_arch = "wasm32", inline(never))]
pub(super) fn optimize_join_calls(prepared: &mut Prepared, session_mode: bool) {
    let global_inits: BTreeSet<usize> = prepared.globals.iter().copied().collect();
    for _ in 0..MAX_ROUNDS {
        let reachable = Reachability::new(prepared);
        let live_ref_counts = compute_live_ref_counts(prepared, &prepared.globals);
        let mut updates: Vec<(usize, CompiledFunction)> = Vec::new();
        for code in 0..prepared.functions.len() {
            if let Some(updated) = splice_function(
                prepared,
                code,
                &global_inits,
                &reachable,
                &live_ref_counts,
                session_mode,
            ) {
                updates.push((code, updated));
            }
        }
        if updates.is_empty() {
            break;
        }
        for (code, updated) in updates {
            prepared.functions[code] = updated;
        }
    }
}
