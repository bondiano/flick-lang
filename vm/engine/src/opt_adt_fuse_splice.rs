//! Standard `Option` combinator direct-call splicing and single-def callback
//! inlining for `#2115` (`opt_adt_fuse`), split from `opt_adt_fuse.rs` to stay
//! under the 20 KB file budget.

use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::{Pat, Rep};

use super::opcode::{CompiledFunction, DirectCallOp, Instr, Prepared};
use super::opt_join_calls::{
    ChunkPlan, MAX_CALLER_INSTRS, MAX_CALLER_SLOTS, SpliceSite, apply_chunk_plans,
    can_bind_params_directly, compute_callee_offsets, has_distinct_elements, is_frame_scoped_instr,
};
use super::opt_pc::{
    collect_jump_targets, collect_target_counts, compute_fallback_pcs, compute_reachability,
    is_self_contained_span,
};
use super::opt_scalar_pass::match_static_global_closure;
use super::opt_slots::{instr_reads_slot, instr_writes_slot};
use super::verify_bytecode_opt::function_return_arity;

const MAX_COMBINATOR_INSTRS: usize = 48;
const MAX_CALLBACK_INSTRS: usize = 32;
const MAX_CONSUMER_SCAN: usize = 12;

#[derive(Clone, Copy, PartialEq, Eq)]
enum AdtFamily {
    Option,
    Result,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum StdCombinator {
    Consumer(AdtFamily),
    Transformer(AdtFamily),
}

impl StdCombinator {
    fn family(self) -> AdtFamily {
        match self {
            Self::Consumer(f) | Self::Transformer(f) => f,
        }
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

fn std_adt_combinator(prepared: &Prepared, op: &DirectCallOp) -> Option<StdCombinator> {
    if op.guard_globals.len() != 1 || !guard_globals_static_ok(prepared, &op.guard_globals) {
        return None;
    }
    let g_idx = op.guard_globals[0].0;
    let name = prepared.global_names.get(g_idx)?;
    match (name.module.as_str(), name.name.as_str()) {
        ("Option", "with_default" | "is_some" | "is_none") => {
            Some(StdCombinator::Consumer(AdtFamily::Option))
        }
        ("Option", "map" | "map_pure" | "filter" | "filter_pure" | "bind" | "bind_pure") => {
            Some(StdCombinator::Transformer(AdtFamily::Option))
        }
        ("Result", "map" | "map_pure") => Some(StdCombinator::Transformer(AdtFamily::Result)),
        _ => None,
    }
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

fn is_family_or_wild_pat(pat: &Pat, family: AdtFamily) -> bool {
    let ty_name = match family {
        AdtFamily::Option => "Option",
        AdtFamily::Result => "Result",
    };
    matches!(pat, Pat::Wild)
        || matches!(
            pat,
            Pat::Con(con, _)
                if con.module == "Prelude"
                    && con.ty == ty_name
                    && matches!(con.rep, Rep::Tagged)
        )
}

fn instr_has_pc_target(ins: &Instr) -> bool {
    let mut has = false;
    ins.for_each_pc_target(|_| has = true);
    has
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

fn span_touches_slot(instrs: &[Instr], start: usize, end: usize, slot: usize) -> bool {
    instrs[start..end]
        .iter()
        .any(|ins| instr_reads_slot(ins, slot) || instr_writes_slot(ins, slot))
}

/// Returns `true` when `dst` produced at `hit_pc` flows directly (possibly across
/// straight-line eager-default prefix instructions for pipes) into a `Match` /
/// `MatchBranch` on `family` or another standard combinator call of `family`.
#[expect(
    clippy::too_many_arguments,
    reason = "flat straight-line consumer scan across optional pipe prefix"
)]
fn result_has_immediate_consumer(
    prepared: &Prepared,
    caller: &CompiledFunction,
    hit_pc: usize,
    dst: usize,
    family: AdtFamily,
    jump_targets: &BTreeSet<usize>,
    target_counts: &[usize],
    fallback_pcs: &[bool],
) -> bool {
    let instrs = &caller.instructions;
    let mut q = hit_pc;
    let mut steps = 0usize;
    let mut just_exited_span = false;
    while q < instrs.len()
        && steps < MAX_CONSUMER_SCAN
        && !fallback_pcs[q]
        && (q == hit_pc || just_exited_span || !jump_targets.contains(&q))
    {
        just_exited_span = false;
        match &instrs[q] {
            Instr::Match {
                object, pattern, ..
            }
            | Instr::MatchBranch {
                object, pattern, ..
            } if *object == dst && is_family_or_wild_pat(pattern, family) => return true,
            Instr::CallDirect(op) | Instr::TailCallDirect(op) if op.args.contains(&dst) => {
                return std_adt_combinator(prepared, op).is_some_and(|c| c.family() == family);
            }
            Instr::CallDirect(op)
                if op.hit_pc > q
                    && op.hit_pc <= instrs.len()
                    && is_self_contained_span(instrs, q, op.hit_pc, target_counts)
                    && !span_touches_slot(instrs, q, op.hit_pc, dst) =>
            {
                q = op.hit_pc;
                steps += 1;
                just_exited_span = true;
            }
            ins if !ins.meta().control.ends_block()
                && !instr_has_pc_target(ins)
                && !is_frame_scoped_instr(ins)
                && !instr_reads_slot(ins, dst)
                && !instr_writes_slot(ins, dst) =>
            {
                q += 1;
                steps += 1;
            }
            _ => return false,
        }
    }
    false
}

/// Splices direct calls to standard `Option` combinators (`map`, `filter`,
/// `bind`, `with_default`, `is_some`, `is_none`) when admitted by consumer
/// analysis. Records every modified caller in `touched`.
pub(super) fn splice_std_option_calls(
    prepared: &mut Prepared,
    touched: &mut BTreeSet<usize>,
) -> bool {
    let reachable = compute_reachability(prepared);
    let global_inits: BTreeSet<usize> = prepared.globals.iter().copied().collect();
    let updates: Vec<(usize, CompiledFunction)> = (0..prepared.functions.len())
        .filter_map(|code| {
            plan_combinator_splices(prepared, code, &global_inits, &reachable).map(|f| (code, f))
        })
        .collect();
    if updates.is_empty() {
        return false;
    }
    for (code, updated) in updates {
        prepared.functions[code] = updated;
        touched.insert(code);
    }
    true
}

#[expect(
    clippy::too_many_lines,
    reason = "single-pass direct-call splice planner for standard Option combinators"
)]
fn plan_combinator_splices(
    prepared: &Prepared,
    caller_code: usize,
    global_inits: &BTreeSet<usize>,
    reachable: &[Vec<bool>],
) -> Option<CompiledFunction> {
    let caller = &prepared.functions[caller_code];
    let old_len = caller.instructions.len();
    if old_len >= MAX_CALLER_INSTRS || caller.slots >= MAX_CALLER_SLOTS {
        return None;
    }
    let jump_targets = collect_jump_targets(&caller.instructions);
    let target_counts = collect_target_counts(&caller.instructions);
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
            && !reachable[op.code][op.code]
            && !reachable[op.code][caller_code]
            && let Some(kind) = std_adt_combinator(prepared, op)
        {
            let target_fn = &prepared.functions[op.code];
            let dst = op.dsts[0];
            let swallows_return = !is_tail_direct
                && !fallback_pcs[op.hit_pc]
                && hit_pc_is_private(&caller.instructions, pc, op.hit_pc)
                && matches!(caller.instructions[op.hit_pc], Instr::Return { value } if value == dst);
            let is_tail = is_tail_direct || swallows_return;

            let admitted = match kind {
                StdCombinator::Consumer(_) => true,
                StdCombinator::Transformer(family) => {
                    !is_tail
                        && result_has_immediate_consumer(
                            prepared,
                            caller,
                            op.hit_pc,
                            dst,
                            family,
                            &jump_targets,
                            &target_counts,
                            &fallback_pcs,
                        )
                }
            };

            if admitted
                && target_fn.instructions.len() <= MAX_COMBINATOR_INSTRS
                && function_return_arity(target_fn) == 1
                && !callee_has_disallowed_ops(target_fn)
                && target_fn.params.len() == op.args.len()
                && has_distinct_elements(&op.args)
                && let Some(new_slot_count) = next_slots.checked_add(target_fn.slots)
                && new_slot_count <= MAX_CALLER_SLOTS
            {
                let span_len = (op.hit_pc - pc) + usize::from(swallows_return);
                let direct_params = can_bind_params_directly(target_fn, &op.args, dst, is_tail);
                let (callee_offsets, body_len) = compute_callee_offsets(target_fn, is_tail, None);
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

    any_spliced.then(|| apply_chunk_plans(prepared, caller_code, plans, next_slots))
}

/// Collects single-definition closure slots `(slot -> callee_code)` in `func`,
/// covering local `Closure` instructions and (outside `session_mode`) static
/// pure closure `Global`s.
fn single_def_closures(
    prepared: &Prepared,
    func: &CompiledFunction,
    fallback_pcs: &[bool],
    session_mode: bool,
) -> BTreeMap<usize, usize> {
    let mut writes = vec![0usize; func.slots];
    for &p in &func.params {
        if p < func.slots {
            writes[p] += 1;
        }
    }
    for ins in &func.instructions {
        for (s, w) in writes.iter_mut().enumerate().take(func.slots) {
            if instr_writes_slot(ins, s) {
                *w += 1;
            }
        }
    }
    let mut defs = BTreeMap::new();
    for (pc, ins) in func.instructions.iter().enumerate() {
        if fallback_pcs[pc] {
            continue;
        }
        match ins {
            Instr::Closure { dst, code, .. } if *dst < func.slots && writes[*dst] == 1 => {
                defs.insert(*dst, *code);
            }
            Instr::Global { dst, global }
                if !session_mode && *dst < func.slots && writes[*dst] == 1 =>
            {
                if let Some((_, fn_code)) = match_static_global_closure(prepared, *global) {
                    defs.insert(*dst, fn_code);
                }
            }
            _ => {}
        }
    }
    defs
}

/// Inlines small, non-recursive known single-def callbacks (`Apply` / `TailApply`)
/// inside `touched` functions so spliced `Option.{map,filter,bind}` callbacks
/// (sections like `(+ 1)` / `(> 0)`, capturing lambdas, and small helpers like
/// `bump`) execute without frames or wrapper allocations.
pub(super) fn inline_known_callbacks(
    prepared: &mut Prepared,
    touched: &BTreeSet<usize>,
    session_mode: bool,
) -> bool {
    if touched.is_empty() {
        return false;
    }
    let reachable = compute_reachability(prepared);
    let global_inits: BTreeSet<usize> = prepared.globals.iter().copied().collect();
    let updates: Vec<(usize, CompiledFunction)> = touched
        .iter()
        .copied()
        .filter(|&code| code < prepared.functions.len())
        .filter_map(|code| {
            plan_callback_inlines(prepared, code, &global_inits, &reachable, session_mode)
                .map(|f| (code, f))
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

fn plan_callback_inlines(
    prepared: &Prepared,
    caller_code: usize,
    global_inits: &BTreeSet<usize>,
    reachable: &[Vec<bool>],
    session_mode: bool,
) -> Option<CompiledFunction> {
    let caller = &prepared.functions[caller_code];
    let old_len = caller.instructions.len();
    if old_len >= MAX_CALLER_INSTRS || caller.slots >= MAX_CALLER_SLOTS {
        return None;
    }
    let jump_targets = collect_jump_targets(&caller.instructions);
    let fallback_pcs = compute_fallback_pcs(&caller.instructions);
    let defs = single_def_closures(prepared, caller, &fallback_pcs, session_mode);
    if defs.is_empty() {
        return None;
    }

    let mut next_slots = caller.slots;
    let mut projected_len = 0usize;
    let mut plans = Vec::with_capacity(old_len);
    let mut any_spliced = false;

    let mut pc = 0usize;
    while pc < old_len {
        let apply_site = if fallback_pcs[pc] {
            None
        } else {
            match caller.instructions[pc] {
                Instr::Apply {
                    dst,
                    function,
                    argument,
                } if function != argument => Some((dst, function, argument, 1usize, false)),
                Instr::TailApply {
                    dst,
                    function,
                    argument,
                } if function != argument
                    && pc + 1 < old_len
                    && !jump_targets.contains(&(pc + 1))
                    && !fallback_pcs[pc + 1]
                    && matches!(caller.instructions[pc + 1], Instr::Return { value } if value == dst) =>
                {
                    Some((dst, function, argument, 2usize, true))
                }
                _ => None,
            }
        };

        if let Some((dst, function, argument, span_len, is_tail)) = apply_site
            && let Some(&target_code) = defs.get(&function)
            && target_code != caller_code
            && target_code < prepared.functions.len()
            && !global_inits.contains(&target_code)
            && !reachable[target_code][target_code]
            && !reachable[target_code][caller_code]
        {
            let target_fn = &prepared.functions[target_code];
            let args = vec![function, argument];
            if target_fn.params.len() == 2
                && target_fn.instructions.len() <= MAX_CALLBACK_INSTRS
                && function_return_arity(target_fn) == 1
                && !callee_has_disallowed_ops(target_fn)
                && let Some(new_slot_count) = next_slots.checked_add(target_fn.slots)
                && new_slot_count <= MAX_CALLER_SLOTS
            {
                let direct_params = can_bind_params_directly(target_fn, &args, dst, is_tail);
                let (callee_offsets, body_len) = compute_callee_offsets(target_fn, is_tail, None);
                let chunk_len = if direct_params { 0 } else { 2 } + body_len;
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
                            target_code,
                            args,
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

    any_spliced.then(|| apply_chunk_plans(prepared, caller_code, plans, next_slots))
}
