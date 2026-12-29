//! Direct-call wrapper splicing for `Option.with_default` and tiny
//! `List.get`-bearing helpers (`#1858`), split from `opt_list_get.rs` to stay
//! under the 20 KB file budget.

use std::collections::BTreeSet;

use flick_core::ir::Pat;
use flick_core::ir::memory::{Intrinsic, ListIntrinsic, StringIntrinsic};

use super::opcode::{CompiledFunction, Instr, Prepared};
use super::opt_join_calls::{
    ChunkPlan, MAX_CALLER_INSTRS, MAX_CALLER_SLOTS, SpliceSite, apply_chunk_plans,
    can_bind_params_directly, compute_callee_offsets, has_distinct_elements, is_frame_scoped_instr,
};
use super::opt_list_get::{is_none_pat, is_some_bind, is_some_wild};
use super::opt_pc::{Reachability, collect_jump_targets, compute_fallback_pcs};
use super::opt_slots::{instr_reads_slot, instr_writes_slot};
use super::verify_bytecode_opt::function_return_arity;

const MAX_SPLICED_CALLEE_INSTRS: usize = 48;

/// True when `func` may join its caller and its entry matches a
/// `Prelude.Option` constructor (`Some`/`None`), such as `Option.with_default`'s
/// match helper.
pub(super) fn is_option_match_helper(func: &CompiledFunction) -> bool {
    func.debug.joins_caller
        && matches!(
            func.instructions.first(),
            Some(Instr::Match { pattern, .. } | Instr::MatchBranch { pattern, .. })
                if matches!(
                    pattern.as_ref(),
                    Pat::Con(con, _)
                        if con.module == "Prelude" && con.ty == "Option"
                )
        )
}

/// True when `func` ends by tail-calling an `Option` match helper (such as
/// `Option.with_default`), so `opt_direct_call` lowers it directly for `#1858`
/// `List.get` fusion rather than leaving it for `opt_short_apply`.
pub(super) fn is_option_match_helper_stub(prepared: &Prepared, func: &CompiledFunction) -> bool {
    let len = func.instructions.len();
    len >= 2
        && matches!(
            (&func.instructions[len - 2], &func.instructions[len - 1]),
            (Instr::TailCall { dst, code, .. }, Instr::Return { value })
                if dst == value
                    && prepared.functions.get(*code).is_some_and(is_option_match_helper)
        )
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

fn callee_has_disallowed_ops(func: &CompiledFunction) -> bool {
    func.instructions.iter().any(|ins| {
        is_frame_scoped_instr(ins)
            || matches!(
                ins,
                Instr::CallDirect(_)
                    | Instr::TailCallDirect(_)
                    | Instr::GuardInlined { .. }
                    | Instr::LoadPool { .. }
                    | Instr::ClosureSpec(_)
                    | Instr::UnpackOwned { .. }
            )
    })
}

fn callee_matches_option_param(callee: &CompiledFunction, param_slot: usize) -> bool {
    matches!(
        callee.instructions.first(),
        Some(Instr::Match { object, pattern, .. }) if *object == param_slot && is_some_bind(pattern)
    ) || matches!(
        callee.instructions.first(),
        Some(Instr::MatchBranch { object, pattern, .. })
            if *object == param_slot && (is_none_pat(pattern) || is_some_wild(pattern))
    )
}

fn callee_produces_checked_read(callee: &CompiledFunction) -> Option<usize> {
    if callee.instructions.len() > 24 || callee.instructions.len() < 2 {
        return None;
    }
    let Instr::Return { value: ret_slot } = *callee.instructions.last()? else {
        return None;
    };
    let mut i = callee.instructions.len() - 1;
    while i > 0 {
        i -= 1;
        match &callee.instructions[i] {
            Instr::Drop { src } if *src != ret_slot => {}
            Instr::Primitive {
                dst,
                kind:
                    Intrinsic::List(ListIntrinsic::Get)
                    | Intrinsic::String(
                        StringIntrinsic::CharCodeAt
                        | StringIntrinsic::CodePointAt
                        | StringIntrinsic::CharAt
                        | StringIntrinsic::At,
                    ),
                ..
            } if *dst == ret_slot => {
                let straight_line = callee.instructions[..callee.instructions.len() - 1]
                    .iter()
                    .all(|ins| !ins.meta().control.ends_block());
                return straight_line.then_some(ret_slot);
            }
            _ => return None,
        }
    }
    None
}

fn checked_read_result_is_consumed(
    prepared: &Prepared,
    caller: &CompiledFunction,
    hit_pc: usize,
    dst: usize,
    jump_targets: &BTreeSet<usize>,
    fallback_pcs: &[bool],
) -> bool {
    let mut q = hit_pc;
    while q < caller.instructions.len()
        && !fallback_pcs[q]
        && (q == hit_pc || !jump_targets.contains(&q))
    {
        match &caller.instructions[q] {
            ins if matches!(
                ins,
                Instr::Dup { .. } | Instr::Move { .. } | Instr::Literal { .. } | Instr::Drop { .. }
            ) && !instr_reads_slot(ins, dst)
                && !instr_writes_slot(ins, dst) =>
            {
                q += 1;
            }
            Instr::Match {
                object, pattern, ..
            } if *object == dst && is_some_bind(pattern) => return true,
            Instr::MatchBranch {
                object, pattern, ..
            } if *object == dst && (is_none_pat(pattern) || is_some_wild(pattern)) => return true,
            Instr::CallDirect(op) | Instr::TailCallDirect(op) => {
                return op.args.iter().position(|a| *a == dst).is_some_and(|idx| {
                    prepared.functions.get(op.code).is_some_and(|f| {
                        f.params
                            .get(idx)
                            .is_some_and(|&p| callee_matches_option_param(f, p))
                            || is_option_match_helper_stub(prepared, f)
                    })
                });
            }
            _ => return false,
        }
    }
    false
}

fn find_direct_ret_slot(callee: &CompiledFunction, dst: usize, args: &[usize]) -> Option<usize> {
    if args.contains(&dst) {
        return None;
    }
    let mut candidate = None;
    for ins in &callee.instructions {
        if let Instr::ListGetBranch { dst: Some(d), .. }
        | Instr::StringCharCodeAtBranch { dst: Some(d), .. } = ins
        {
            if candidate.is_some() || callee.params.contains(d) {
                return None;
            }
            candidate = Some(*d);
        }
    }
    let ret_slot = candidate
        .or_else(|| callee_produces_checked_read(callee).filter(|d| !callee.params.contains(d)))?;
    let mut writes = 0usize;
    let mut ret_uses = 0usize;
    for ins in &callee.instructions {
        if instr_writes_slot(ins, ret_slot) {
            writes += 1;
        }
        if instr_reads_slot(ins, ret_slot) {
            if matches!(ins, Instr::Return { value } if *value == ret_slot) {
                ret_uses += 1;
            } else {
                return None;
            }
        }
    }
    (writes == 1 && ret_uses == 1).then_some(ret_slot)
}

pub(super) fn splice_direct_list_get_calls(prepared: &mut Prepared) -> bool {
    let reachable = Reachability::new(prepared);
    let global_inits: BTreeSet<usize> = prepared.globals.iter().copied().collect();
    let updates: Vec<(usize, CompiledFunction)> = (0..prepared.functions.len())
        .filter_map(|code| {
            plan_direct_splices(prepared, code, &global_inits, &reachable).map(|f| (code, f))
        })
        .collect();
    if updates.is_empty() {
        return false;
    }
    for (code, updated) in updates {
        prepared.functions[code] = updated;
    }
    true
}

fn hit_pc_is_private(instrs: &[Instr], pc: usize, hit_pc: usize) -> bool {
    !instrs.iter().enumerate().any(|(i, ins)| {
        if i >= pc && i < hit_pc {
            return false;
        }
        let mut hits = false;
        ins.for_each_pc_target(|t| hits |= t == hit_pc);
        hits
    })
}

#[expect(
    clippy::too_many_lines,
    reason = "single-pass direct call splice planner for List.get wrappers"
)]
fn plan_direct_splices(
    prepared: &Prepared,
    caller_code: usize,
    global_inits: &BTreeSet<usize>,
    reachable: &Reachability,
) -> Option<CompiledFunction> {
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
        let direct = if fallback_pcs[pc] {
            None
        } else {
            match &caller.instructions[pc] {
                Instr::CallDirect(op) if op.hit_pc > pc && op.hit_pc < old_len => Some((op, false)),
                Instr::TailCallDirect(op) if op.hit_pc > pc && op.hit_pc <= old_len => {
                    Some((op, true))
                }
                _ => None,
            }
        };
        if let Some((op, is_tail_direct)) = direct
            && op.dsts.len() == 1
            && !(pc + 1..op.hit_pc).any(|p| jump_targets.contains(&p))
            && op.code != caller_code
            && op.code < prepared.functions.len()
            && !global_inits.contains(&op.code)
            && !reachable.is_recursive(op.code, caller_code)
            && guard_globals_static_ok(prepared, &op.guard_globals)
        {
            let target_fn = &prepared.functions[op.code];
            let has_fused = target_fn.instructions.iter().any(|ins| {
                matches!(
                    ins,
                    Instr::ListGetBranch { .. } | Instr::StringCharCodeAtBranch { .. }
                )
            });
            let consumes_checked_read = !has_fused
                && pc > 0
                && !jump_targets.contains(&pc)
                && matches!(
                    &caller.instructions[pc - 1],
                    Instr::Primitive {
                        dst: opt,
                        kind: Intrinsic::List(ListIntrinsic::Get)
                            | Intrinsic::String(
                                StringIntrinsic::CharCodeAt
                                    | StringIntrinsic::CodePointAt
                                    | StringIntrinsic::CharAt
                                    | StringIntrinsic::At,
                            ),
                        ..
                    } if op.args.iter().position(|a| a == opt).is_some_and(|idx| {
                        target_fn
                            .params
                            .get(idx)
                            .is_some_and(|&p| callee_matches_option_param(target_fn, p))
                    })
                );

            let small_option_consumer = !has_fused
                && !consumes_checked_read
                && target_fn.instructions.len() <= 24
                && target_fn
                    .params
                    .iter()
                    .any(|&p| callee_matches_option_param(target_fn, p));

            let dst = op.dsts[0];
            let swallows_return = !is_tail_direct
                && !fallback_pcs[op.hit_pc]
                && hit_pc_is_private(&caller.instructions, pc, op.hit_pc)
                && matches!(caller.instructions[op.hit_pc], Instr::Return { value } if value == dst);
            let is_tail = is_tail_direct || swallows_return;

            let produces_checked_read = !has_fused
                && !consumes_checked_read
                && !small_option_consumer
                && callee_produces_checked_read(target_fn).is_some()
                && ((is_tail && old_len <= 24)
                    || (!is_tail
                        && checked_read_result_is_consumed(
                            prepared,
                            caller,
                            op.hit_pc,
                            dst,
                            &jump_targets,
                            &fallback_pcs,
                        )));

            if (has_fused
                || consumes_checked_read
                || small_option_consumer
                || produces_checked_read)
                && target_fn.instructions.len() <= MAX_SPLICED_CALLEE_INSTRS
                && function_return_arity(target_fn) == 1
                && !callee_has_disallowed_ops(target_fn)
                && target_fn.params.len() == op.args.len()
                && has_distinct_elements(&op.args)
                && let Some(new_slot_count) = next_slots.checked_add(target_fn.slots)
                && new_slot_count <= MAX_CALLER_SLOTS
            {
                let span_len = (op.hit_pc - pc) + usize::from(swallows_return);
                let direct_params = can_bind_params_directly(target_fn, &op.args, dst, is_tail);
                let direct_ret = if is_tail || !(has_fused || produces_checked_read) {
                    None
                } else {
                    find_direct_ret_slot(target_fn, dst, &op.args)
                };
                let (callee_offsets, body_len) =
                    compute_callee_offsets(target_fn, is_tail, direct_ret);
                let chunk_len = if direct_params { 0 } else { op.args.len() } + body_len;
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
                            target_code: op.code,
                            args: op.args.clone(),
                            span: caller.spans[pc],
                            direct_params,
                            direct_ret,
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

    any_spliced.then(|| apply_chunk_plans(prepared, caller_code, plans, next_slots))
}

/// The longest arm that both the closure of a recursive function and its direct code
/// get.
const MAX_COPIED_ARM_INSTRS: usize = 64;

/// Whether `target`, called with `args`, is a short arm that takes what `caller` found in
/// a list. Next to the search the item needs no `Option`.
pub(super) fn takes_found_item(
    prepared: &Prepared,
    caller: usize,
    target: usize,
    args: &[usize],
) -> bool {
    prepared.functions[target].instructions.len() <= MAX_COPIED_ARM_INSTRS
        && (prepared.functions[caller].instructions.iter()).any(|instr| {
            matches!(
                instr,
                Instr::Primitive {
                    dst,
                    kind: Intrinsic::List(ListIntrinsic::Get),
                    ..
                } if args.contains(dst)
            )
        })
}
