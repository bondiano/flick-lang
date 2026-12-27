//! Bounded closure-family defunctionalization for Engine register bytecode (`#2560`).
//!
//! Specializes `Apply` / `TailApply` call sites whose callee register flows from
//! a bounded finite set of `2..=4` known closure producers (via intra-procedural
//! `Branch`/join blocks, closure-factory `Return` summaries, and `Loop`/`Call`
//! parameter propagation) into a compact guarded dispatch chain (`GuardInlined`
//! plus spliced short pure leaf body or direct `Call`/`TailCall`), ending with
//! the original generic `Apply`/`TailApply` fallback.
//!
//! Expresses the entire specialization using existing verified Engine opcodes
//! (`GuardInlined`, `Call`, `TailCall`, `Jump`, `Return`) so bytecode
//! verification, Wasm native regions, forced guard fallbacks, debugger hooks,
//! fuel accounting, exceptions, and effect suspension stay unconditionally sound.

mod analysis;
mod lattice;

use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::memory::MemorySpan;

use self::analysis::analyze_program_closures;
use self::lattice::{ClosureSet, MAX_VM_FAMILY_SIZE};
pub use self::lattice::{VmDefuncReport, VmDefuncSkipReason};
use super::opcode::{Instr, MAX_TAIL_ARGS, Prepared};
use super::opt_pc::{collect_jump_targets, compute_fallback_pcs, remap_instr_targets};
use super::opt_short_apply::is_ref_set_partial_wrapper;
use super::opt_short_body::{
    ShortPureTemplate, analyze_short_pure, build_spliced_chunk, compute_recursive_codes,
};
use super::verify_bytecode_opt::function_return_arity;

const MAX_DEFUNC_CALLER_INSTRS: usize = 512;
const MAX_DEFUNC_CALLER_SLOTS: usize = 1024;
const MAX_DEFUNC_PROGRAM_GROWTH: usize = 1024;

struct DispatchPlan {
    span_len: usize,
    items: Vec<(Instr, Option<MemorySpan>, bool)>,
    jump_after_rels: Vec<usize>,
    needed_slots: usize,
    spliced_arms: usize,
    direct_call_arms: usize,
}

/// Runs bounded closure-family defunctionalization across all prepared functions.
pub(super) fn optimize_defunc_closures(
    prepared: &mut Prepared,
    _session_mode: bool,
) -> VmDefuncReport {
    let mut report = VmDefuncReport::default();
    let facts = analyze_program_closures(prepared);
    let recursive = compute_recursive_codes(prepared);

    let templates: Vec<Option<ShortPureTemplate>> = prepared
        .functions
        .iter()
        .enumerate()
        .map(|(idx, f)| {
            if recursive.contains(&idx) || is_ref_set_partial_wrapper(prepared, f) {
                return None;
            }
            let tpl = analyze_short_pure(f)?;
            // Keep spliced family arms to pure leaf bodies without nested calls so
            // multi-arm dispatch stays compact and never duplicates call sites.
            if tpl.params.len() == 2 && !tpl.has_inner_call {
                Some(tpl)
            } else {
                None
            }
        })
        .collect();

    let mut program_growth = 0usize;
    for func_idx in 0..prepared.functions.len() {
        let Some(site_facts) = facts.apply_callees.get(func_idx) else {
            continue;
        };
        if site_facts.is_empty() {
            continue;
        }
        rewrite_function_applies(
            prepared,
            func_idx,
            site_facts,
            &templates,
            &mut program_growth,
            &mut report,
        );
    }

    report
}

fn rewrite_function_applies(
    prepared: &mut Prepared,
    func_idx: usize,
    site_facts: &BTreeMap<usize, ClosureSet>,
    templates: &[Option<ShortPureTemplate>],
    program_growth: &mut usize,
    report: &mut VmDefuncReport,
) {
    let old_instrs = prepared.functions[func_idx].instructions.clone();
    let old_spans = prepared.functions[func_idx].spans.clone();
    let old_len = old_instrs.len();
    let orig_slots = prepared.functions[func_idx].slots;
    if old_len > MAX_DEFUNC_CALLER_INSTRS {
        for cs in site_facts.values() {
            if matches!(cs, ClosureSet::Finite(v) if v.len() >= 2) {
                report.record_skip(VmDefuncSkipReason::BudgetExceeded);
            }
        }
        return;
    }

    let jump_targets: BTreeSet<usize> = collect_jump_targets(&old_instrs);
    let fallback_pcs = compute_fallback_pcs(&old_instrs);

    let mut pc_map = vec![0usize; old_len + 1];
    let mut out_instrs: Vec<Instr> = Vec::with_capacity(old_len);
    let mut out_spans: Vec<Option<MemorySpan>> = Vec::with_capacity(old_len);
    let mut needs_old_remap: Vec<bool> = Vec::with_capacity(old_len);
    let mut after_jumps: Vec<(usize, usize)> = Vec::new();
    let mut max_slots = orig_slots;
    let mut changed = false;

    let mut pc = 0usize;
    while pc < old_len {
        if !fallback_pcs[pc]
            && let Some(cs) = site_facts.get(&pc)
        {
            match try_plan_site(
                prepared,
                func_idx,
                &old_instrs,
                &old_spans,
                pc,
                orig_slots,
                out_instrs.len(),
                &jump_targets,
                cs,
                templates,
                *program_growth,
            ) {
                Ok(plan) => {
                    let base_new_pc = out_instrs.len();
                    let span_len = plan.span_len;
                    let added = plan.items.len().saturating_sub(span_len);
                    pc_map[pc..pc + span_len].fill(base_new_pc);
                    for (mut ins, sp, remap_old) in plan.items {
                        if !remap_old {
                            ins.remap_pc_targets_in_place(|rel| rel + base_new_pc);
                        }
                        out_instrs.push(ins);
                        out_spans.push(sp);
                        needs_old_remap.push(remap_old);
                    }
                    for j_rel in plan.jump_after_rels {
                        after_jumps.push((base_new_pc + j_rel, pc + span_len));
                    }
                    max_slots = max_slots.max(plan.needed_slots);
                    *program_growth = program_growth.saturating_add(added);
                    report.admitted_sites += 1;
                    report.spliced_arms += plan.spliced_arms;
                    report.direct_call_arms += plan.direct_call_arms;
                    report.growth_instrs = report.growth_instrs.saturating_add(added);
                    changed = true;
                    pc += span_len;
                    continue;
                }
                Err(reason) => {
                    report.record_skip(reason);
                }
            }
        }

        pc_map[pc] = out_instrs.len();
        out_instrs.push(old_instrs[pc].clone());
        out_spans.push(old_spans[pc]);
        needs_old_remap.push(true);
        pc += 1;
    }

    if !changed {
        return;
    }

    pc_map[old_len] = out_instrs.len();
    for (idx, instr) in out_instrs.iter_mut().enumerate() {
        if needs_old_remap[idx] {
            remap_instr_targets(instr, &pc_map);
        }
    }
    for (j_idx, old_after_pc) in after_jumps {
        let mapped = pc_map[old_after_pc];
        if let Instr::Jump { target } = &mut out_instrs[j_idx] {
            *target = mapped;
        }
    }

    let func = &mut prepared.functions[func_idx];
    func.instructions = out_instrs;
    func.spans = out_spans;
    func.slots = max_slots;
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "validates bounded closure family and emits chained GuardInlined arms plus fallback"
)]
fn try_plan_site(
    prepared: &Prepared,
    func_idx: usize,
    instrs: &[Instr],
    spans: &[Option<MemorySpan>],
    pc: usize,
    scratch_base: usize,
    cur_out_len: usize,
    jump_targets: &BTreeSet<usize>,
    callee_set: &ClosureSet,
    templates: &[Option<ShortPureTemplate>],
    program_growth: usize,
) -> Result<DispatchPlan, VmDefuncSkipReason> {
    let codes = match callee_set {
        ClosureSet::Bottom | ClosureSet::Top => return Err(VmDefuncSkipReason::OpaqueCallee),
        ClosureSet::TooLarge => return Err(VmDefuncSkipReason::FamilyTooLarge),
        ClosureSet::Finite(v) if v.len() <= 1 => {
            return Err(VmDefuncSkipReason::SingleCalleeDirect);
        }
        ClosureSet::Finite(v) if v.len() > MAX_VM_FAMILY_SIZE => {
            return Err(VmDefuncSkipReason::FamilyTooLarge);
        }
        ClosureSet::Finite(v) => v.as_slice(),
    };

    let (dst, function, argument, is_tail, span_len, fallback) = match &instrs[pc] {
        Instr::Apply {
            dst,
            function,
            argument,
        } => (
            *dst,
            *function,
            *argument,
            false,
            1usize,
            vec![(instrs[pc].clone(), spans[pc])],
        ),
        Instr::TailApply {
            dst,
            function,
            argument,
        } if pc + 1 < instrs.len()
            && !jump_targets.contains(&(pc + 1))
            && matches!(instrs[pc + 1], Instr::Return { value } if value == *dst) =>
        {
            (
                *dst,
                *function,
                *argument,
                true,
                2usize,
                vec![
                    (instrs[pc].clone(), spans[pc]),
                    (instrs[pc + 1].clone(), spans[pc + 1]),
                ],
            )
        }
        _ => return Err(VmDefuncSkipReason::UnsupportedCallee),
    };

    if function == argument {
        return Err(VmDefuncSkipReason::UnsupportedCallee);
    }

    for &code in codes {
        let Some(target) = prepared.functions.get(code) else {
            return Err(VmDefuncSkipReason::UnsupportedCallee);
        };
        if target.params.len() != 2 || function_return_arity(target) != 1 {
            return Err(VmDefuncSkipReason::UnsupportedCallee);
        }
        if is_tail && 2 > MAX_TAIL_ARGS {
            return Err(VmDefuncSkipReason::UnsupportedCallee);
        }
    }

    let site_span = spans[pc];
    let mut items: Vec<(Instr, Option<MemorySpan>, bool)> = Vec::new();
    let mut jump_after_rels: Vec<usize> = Vec::new();
    let mut needed_slots = scratch_base;
    let mut spliced_arms = 0usize;
    let mut direct_call_arms = 0usize;

    for &code in codes {
        let arm_start = items.len();
        let can_splice = code != func_idx
            && templates
                .get(code)
                .and_then(Option::as_ref)
                .is_some_and(|tpl| scratch_base + tpl.slots <= MAX_DEFUNC_CALLER_SLOTS);

        let spliced = if can_splice {
            let tpl = templates[code].as_ref().expect("checked");
            build_spliced_chunk(
                tpl,
                &[function, argument],
                dst,
                scratch_base,
                is_tail,
                Some((function, code)),
                Vec::new(),
                site_span,
            )
        } else {
            None
        };

        if let Some(emit) = spliced {
            needed_slots = needed_slots.max(emit.needed_slots);
            for (mut ins, sp, remap_old) in emit.items {
                if !remap_old {
                    ins.remap_pc_targets_in_place(|rel| rel + arm_start);
                }
                items.push((ins, sp, remap_old));
            }
            if let Some(j_rel) = emit.jump_after_rel {
                jump_after_rels.push(arm_start + j_rel);
            }
            spliced_arms += 1;
        } else {
            // Compact direct-call arm: `GuardInlined` + (`Call`+`Jump` or `TailCall`+`Return`).
            let miss_rel = arm_start + 3;
            items.push((
                Instr::GuardInlined {
                    callee: Some((function, code)),
                    miss_pc: miss_rel,
                },
                site_span,
                false,
            ));
            if is_tail {
                items.push((
                    Instr::TailCall {
                        dst,
                        code,
                        args: vec![function, argument],
                    },
                    site_span,
                    false,
                ));
                items.push((Instr::Return { value: dst }, spans[pc + 1], false));
            } else {
                items.push((
                    Instr::Call {
                        dst,
                        code,
                        args: vec![function, argument],
                    },
                    site_span,
                    false,
                ));
                let j_rel = items.len();
                items.push((Instr::Jump { target: 0 }, site_span, false));
                jump_after_rels.push(j_rel);
            }
            direct_call_arms += 1;
        }
    }

    for (fb_ins, fb_sp) in fallback {
        items.push((fb_ins, fb_sp, true));
    }

    let growth = items.len().saturating_sub(span_len);
    if cur_out_len + items.len() > MAX_DEFUNC_CALLER_INSTRS
        || program_growth + growth > MAX_DEFUNC_PROGRAM_GROWTH
    {
        return Err(VmDefuncSkipReason::BudgetExceeded);
    }

    Ok(DispatchPlan {
        span_len,
        items,
        jump_after_rels,
        needed_slots,
        spliced_arms,
        direct_call_arms,
    })
}
