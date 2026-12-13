//! Fused calls under `try` (`Instr::TryCall`) and speculative scalar-integer
//! `try`-callee analysis (`#981` Commit 6, Part A).
//!
//! Soundness is proved in Lean in `formal/Formal/Bytecode/Opt/TryUnitArm.lean`
//! (`Flick.Bytecode.tryUnitArm_sim`, `Flick.Bytecode.tryUnitArm_translate_correct`)
//! and composed in `formal/Formal/Bytecode/Opt/Pipeline.lean`
//! (`Flick.Bytecode.optimizeAll_sim`, `Flick.Bytecode.optimizeAll_translate_correct`).

use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::memory::MemorySpan;

use super::machine_try_fuse::ScalarTryTemplate;
use super::opcode::{Instr, Prepared, TryCallOp};
use super::opt_pc::{collect_jump_targets, compute_fallback_pcs, rewrite_with_pc_map};
use super::opt_scalar_handlers::{ParamInit, analyze_scalar_body};
use super::opt_scalar_pass::{match_capture_forwarding_arm, match_static_global_closure};

struct MatchedTrySite {
    end_pc: usize,
    dst: usize,
    body_code: usize,
    body_caps: Vec<usize>,
    sel_code: usize,
    sel_caps: Vec<usize>,
}

struct ResolvedTryCallee {
    callee_code: usize,
    callee_captures: Option<usize>,
    args: Vec<usize>,
    guard_globals: Vec<(usize, usize)>,
}

pub(super) fn fuse_try_calls(prepared: &mut Prepared, session_mode: bool) {
    let mut needed_callees: BTreeSet<(usize, Option<usize>)> = BTreeSet::new();
    for func_idx in 0..prepared.functions.len() {
        fuse_try_in_function(prepared, func_idx, session_mode, &mut needed_callees);
    }
    let mut scalar_callees = BTreeMap::new();
    for (callee_code, callee_caps) in needed_callees {
        if let Some(tpl) =
            analyze_scalar_try_callee(prepared, callee_code, callee_caps, session_mode)
        {
            scalar_callees.insert(callee_code, tpl);
        }
    }
    prepared.scalar_try_callees = scalar_callees;
}

fn analyze_scalar_try_callee(
    prepared: &Prepared,
    callee_code: usize,
    callee_captures: Option<usize>,
    session_mode: bool,
) -> Option<ScalarTryTemplate> {
    let func = prepared.functions.get(callee_code)?;
    let (inits, num_captures) = if let Some(k) = callee_captures {
        if func.params.len() != 2 {
            return None;
        }
        (vec![ParamInit::SelfClos, ParamInit::ArgInt], k)
    } else {
        if func.params.is_empty() {
            return None;
        }
        (vec![ParamInit::ArgInt; func.params.len()], 0)
    };
    let (raw_tpl, arg_regs) = analyze_scalar_body(prepared, func, &inits, true, session_mode)?;
    if raw_tpl.used_captures.iter().any(|&idx| idx >= num_captures) {
        return None;
    }
    Some(ScalarTryTemplate {
        num_captures,
        arg_regs,
        guard_globals: raw_tpl.guard_globals,
        ops: raw_tpl.ops,
    })
}

fn fuse_try_in_function(
    prepared: &mut Prepared,
    func_idx: usize,
    session_mode: bool,
    needed_callees: &mut BTreeSet<(usize, Option<usize>)>,
) {
    let instrs = prepared.functions[func_idx].instructions.clone();
    let spans = prepared.functions[func_idx].spans.clone();
    let len = instrs.len();
    if len < 3 {
        return;
    }
    let jump_targets = collect_jump_targets(&instrs);
    let fallback_pcs = compute_fallback_pcs(&instrs);
    let mut replacements: Vec<Vec<(Instr, Option<MemorySpan>)>> = instrs
        .iter()
        .cloned()
        .zip(spans.iter().copied())
        .map(|x| vec![x])
        .collect();
    let mut extra_fixes: Vec<(usize, usize)> = Vec::new();
    let mut changed = false;

    let mut pc = 0usize;
    while pc + 2 < len {
        if !fallback_pcs[pc]
            && let Some(site) = match_try_site(&instrs, pc, &jump_targets)
            && let Some(resolved) =
                analyze_try_body(prepared, site.body_code, &site.body_caps, session_mode)
            && !resolved.args.iter().any(|s| site.sel_caps.contains(s))
        {
            needed_callees.insert((resolved.callee_code, resolved.callee_captures));
            replacements[pc] = vec![
                (
                    Instr::TryCall(Box::new(TryCallOp {
                        dst: site.dst,
                        body_code: site.body_code,
                        callee_code: resolved.callee_code,
                        callee_captures: resolved.callee_captures,
                        guard_globals: resolved.guard_globals,
                        args: resolved.args,
                        sel_code: site.sel_code,
                        sel_captures: site.sel_caps,
                        hit_pc: 0,
                    })),
                    spans[site.end_pc].or(spans[pc]),
                ),
                (instrs[pc].clone(), spans[pc]),
            ];
            extra_fixes.push((pc, site.end_pc + 1));
            changed = true;
            pc = site.end_pc + 1;
            continue;
        }
        pc += 1;
    }

    if !changed {
        return;
    }
    let mut cur_new = 0usize;
    let mut new_start = vec![0usize; len];
    for (old_p, ch) in replacements.iter().enumerate() {
        new_start[old_p] = cur_new;
        cur_new += ch.len();
    }
    let mapped_fixes: Vec<(usize, usize)> = extra_fixes
        .into_iter()
        .map(|(old_p, old_hit)| (new_start[old_p], old_hit))
        .collect();
    let (new_instrs, new_spans) = rewrite_with_pc_map(replacements, &mapped_fixes);
    prepared.functions[func_idx].instructions = new_instrs;
    prepared.functions[func_idx].spans = new_spans;
}

fn match_try_site(
    instrs: &[Instr],
    pc: usize,
    jump_targets: &BTreeSet<usize>,
) -> Option<MatchedTrySite> {
    let len = instrs.len();
    if pc + 2 < len
        && !jump_targets.contains(&(pc + 1))
        && !jump_targets.contains(&(pc + 2))
        && let Instr::Closure {
            dst: b_slot,
            code: body_code,
            captures: body_caps,
        } = &instrs[pc]
        && let Some((end_pc, dst, sel_code, sel_caps)) =
            match_sel_and_try(instrs, pc + 1, *b_slot, jump_targets)
    {
        return Some(MatchedTrySite {
            end_pc,
            dst,
            body_code: *body_code,
            body_caps: body_caps.clone(),
            sel_code,
            sel_caps,
        });
    }
    if pc + 3 < len
        && !jump_targets.contains(&(pc + 1))
        && let Instr::ClosureSpec(op) = &instrs[pc]
        && op.hoisted.is_empty()
        && op.hit_pc == pc + 2
        && let Instr::Closure {
            dst: b2,
            code: base2,
            ..
        } = &instrs[pc + 1]
        && *b2 == op.dst
        && *base2 == op.base_code
        && let Some((end_pc, dst, sel_code, sel_caps)) =
            match_sel_and_try(instrs, pc + 2, op.dst, jump_targets)
    {
        return Some(MatchedTrySite {
            end_pc,
            dst,
            body_code: op.base_code,
            body_caps: op.captures.clone(),
            sel_code,
            sel_caps,
        });
    }
    None
}

fn match_sel_and_try(
    instrs: &[Instr],
    sel_pc: usize,
    b_slot: usize,
    jump_targets: &BTreeSet<usize>,
) -> Option<(usize, usize, usize, Vec<usize>)> {
    let len = instrs.len();
    if sel_pc + 1 < len
        && !jump_targets.contains(&(sel_pc + 1))
        && let Instr::Closure {
            dst: s_slot,
            code: sel_code,
            captures: sel_caps,
        } = &instrs[sel_pc]
        && *s_slot != b_slot
        && !sel_caps.contains(&b_slot)
        && let Instr::Try {
            dst,
            body,
            selector,
        } = &instrs[sel_pc + 1]
        && *body == b_slot
        && selector == s_slot
    {
        let mut seen = BTreeSet::new();
        if sel_caps.iter().any(|&c| !seen.insert(c)) {
            return None;
        }
        return Some((sel_pc + 1, *dst, *sel_code, sel_caps.clone()));
    }
    None
}

#[derive(Clone)]
enum BodyVal {
    CallerSlot(usize),
    Closure { code: usize, caps: Vec<usize> },
}

#[expect(
    clippy::too_many_lines,
    reason = "single-pass symbolic trace of try-body wrapper forwarding"
)]
fn analyze_try_body(
    prepared: &Prepared,
    body_code: usize,
    caller_caps: &[usize],
    session_mode: bool,
) -> Option<ResolvedTryCallee> {
    let mut seen_caps = BTreeSet::new();
    if caller_caps.iter().any(|&s| !seen_caps.insert(s)) {
        return None;
    }
    let func = prepared.functions.get(body_code)?;
    if func.params.len() != 2 || func.instructions.is_empty() {
        return None;
    }
    let (self_slot, unit_slot) = (func.params[0], func.params[1]);
    let fallback_pcs = compute_fallback_pcs(&func.instructions);
    let mut vals: BTreeMap<usize, BodyVal> = BTreeMap::new();
    let mut guards = BTreeSet::new();
    let mut self_alive = true;
    let mut unit_alive = true;
    let len = func.instructions.len();
    let mut pc = 0usize;

    while pc < len {
        if fallback_pcs[pc] {
            pc += 1;
            continue;
        }
        match &func.instructions[pc] {
            Instr::Drop { src } if *src == unit_slot && unit_alive => {
                unit_alive = false;
            }
            Instr::Drop { src } if *src == self_slot && self_alive => {
                self_alive = false;
            }
            Instr::Drop { src } if vals.contains_key(src) => {
                vals.remove(src);
            }
            Instr::Project { dst, object, field }
                if *object == self_slot && self_alive && *dst != self_slot =>
            {
                vals.insert(*dst, BodyVal::CallerSlot(*caller_caps.get(*field)?));
            }
            Instr::ProjectOwned { dst, object, field }
                if *object == self_slot && self_alive && *dst != self_slot =>
            {
                self_alive = false;
                vals.insert(*dst, BodyVal::CallerSlot(*caller_caps.get(*field)?));
            }
            Instr::Dup { src, dst } | Instr::Move { dst, src } => {
                let v = vals.get(src)?.clone();
                if matches!(func.instructions[pc], Instr::Move { .. }) {
                    vals.remove(src);
                }
                vals.insert(*dst, v);
            }
            Instr::Global { dst, global } => {
                if session_mode {
                    return None;
                }
                let (init_code, fn_code) = match_static_global_closure(prepared, *global)?;
                guards.insert((*global, init_code));
                vals.insert(
                    *dst,
                    BodyVal::Closure {
                        code: fn_code,
                        caps: Vec::new(),
                    },
                );
            }
            Instr::GuardInlined {
                callee: Some((fn_slot, expected_code)),
                ..
            } => {
                let BodyVal::Closure { code, .. } = vals.get(fn_slot)? else {
                    return None;
                };
                if code != expected_code {
                    return None;
                }
            }
            Instr::Closure {
                dst,
                code,
                captures,
            } => {
                let mut mapped_caps = Vec::with_capacity(captures.len());
                for c in captures {
                    let BodyVal::CallerSlot(cs) = vals.remove(c)? else {
                        return None;
                    };
                    mapped_caps.push(cs);
                }
                vals.insert(
                    *dst,
                    BodyVal::Closure {
                        code: *code,
                        caps: mapped_caps,
                    },
                );
            }
            Instr::Jump { target } if *target > pc && *target < len => {
                pc = *target;
                continue;
            }
            Instr::TailCallDirect(op)
                if !self_alive
                    && !unit_alive
                    && op.dsts.len() == 1
                    && (!session_mode || op.guard_globals.is_empty())
                    && op.hit_pc + 1 == len
                    && matches!(func.instructions[op.hit_pc], Instr::Return { value } if value == op.dsts[0]) =>
            {
                let mut mapped_args = Vec::with_capacity(op.args.len());
                for a in &op.args {
                    let BodyVal::CallerSlot(cs) = vals.remove(a)? else {
                        return None;
                    };
                    mapped_args.push(cs);
                }
                let mut uniq = BTreeSet::new();
                if !vals.is_empty()
                    || mapped_args.len() != caller_caps.len()
                    || mapped_args.iter().any(|&s| !uniq.insert(s))
                {
                    return None;
                }
                guards.extend(op.guard_globals.iter().copied());
                return Some(ResolvedTryCallee {
                    callee_code: op.code,
                    callee_captures: None,
                    args: mapped_args,
                    guard_globals: guards.into_iter().collect(),
                });
            }
            Instr::TailCall { dst, code, args }
                if !self_alive
                    && !unit_alive
                    && pc + 2 == len
                    && matches!(func.instructions[pc + 1], Instr::Return { value } if value == *dst) =>
            {
                let mut mapped_args = Vec::with_capacity(args.len());
                for a in args {
                    let BodyVal::CallerSlot(cs) = vals.remove(a)? else {
                        return None;
                    };
                    mapped_args.push(cs);
                }
                let mut uniq = BTreeSet::new();
                if !vals.is_empty()
                    || mapped_args.len() != caller_caps.len()
                    || mapped_args.iter().any(|&s| !uniq.insert(s))
                {
                    return None;
                }
                return Some(ResolvedTryCallee {
                    callee_code: *code,
                    callee_captures: None,
                    args: mapped_args,
                    guard_globals: guards.into_iter().collect(),
                });
            }
            Instr::TailApply {
                dst,
                function,
                argument,
            } if !self_alive
                && !unit_alive
                && pc + 2 == len
                && matches!(func.instructions[pc + 1], Instr::Return { value } if value == *dst) =>
            {
                let BodyVal::Closure {
                    code: cur_code,
                    caps,
                } = vals.remove(function)?
                else {
                    return None;
                };
                let BodyVal::CallerSlot(last_slot) = vals.remove(argument)? else {
                    return None;
                };
                let cur_fn = prepared.functions.get(cur_code)?;
                if cur_fn.params.len() != 2 {
                    return None;
                }
                if let Some((impl_code, param_inits)) =
                    match_capture_forwarding_arm(cur_fn, cur_fn.params[0], cur_fn.params[1])
                {
                    let mut mapped_args = Vec::with_capacity(param_inits.len());
                    for p_init in param_inits {
                        match p_init {
                            ParamInit::ArgInt => mapped_args.push(last_slot),
                            ParamInit::Capture(idx) => mapped_args.push(*caps.get(idx)?),
                            ParamInit::SelfClos => return None,
                        }
                    }
                    let mut uniq = BTreeSet::new();
                    if !vals.is_empty()
                        || mapped_args.len() != caller_caps.len()
                        || mapped_args.iter().any(|&s| !uniq.insert(s))
                    {
                        return None;
                    }
                    return Some(ResolvedTryCallee {
                        callee_code: impl_code,
                        callee_captures: None,
                        args: mapped_args,
                        guard_globals: guards.into_iter().collect(),
                    });
                }
                let k = caps.len();
                let mut all_args = caps;
                all_args.push(last_slot);
                let mut uniq = BTreeSet::new();
                if !vals.is_empty()
                    || all_args.len() != caller_caps.len()
                    || all_args.iter().any(|&s| !uniq.insert(s))
                {
                    return None;
                }
                return Some(ResolvedTryCallee {
                    callee_code: cur_code,
                    callee_captures: Some(k),
                    args: all_args,
                    guard_globals: guards.into_iter().collect(),
                });
            }
            _ => return None,
        }
        pc += 1;
    }
    None
}
