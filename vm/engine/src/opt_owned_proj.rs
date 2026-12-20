//! Intra-procedural elimination of intermediate constructors consumed by known
//! projections (`#981` Commit 4, part 1).
//!
//! Soundness of guarded owned projection / unpacking is proved in Lean in
//! `formal/Formal/Bytecode/Opt/OwnedProj.lean` (`Flick.Bytecode.ownedProjection_sim`
//! and `Flick.Bytecode.ownedProjection_translate_correct`).

use std::collections::BTreeSet;

use flick_core::ir::memory::MemorySpan;
use flick_core::ir::{Pat, Rep};

use super::opcode::{Immediate, Instr, Prepared, ValueSource};
use super::opt_pc::{compute_fallback_pcs, remap_instr_targets};
use super::opt_retag::optimize_unpack_and_retag;
use super::opt_short_apply::optimize_short_applies;
use super::opt_slots::{instr_reads_slot, instr_writes_slot};

pub(super) fn optimize_owned_projections(prepared: &mut Prepared) {
    let mut elided_any = false;
    for func_idx in 0..prepared.functions.len() {
        while elide_once_in_function(prepared, func_idx) {
            elided_any = true;
        }
    }
    // Eliding an intermediate wrapper (`StateT`, `ReaderT`, etc.) directly
    // exposes `Move(step_out, step_clos)` to a following `Apply(step_out, arg)`.
    if elided_any {
        optimize_short_applies(prepared);
        for func_idx in 0..prepared.functions.len() {
            while elide_once_in_function(prepared, func_idx) {}
        }
    }
    optimize_unpack_and_retag(prepared);
}

struct ElidePlan {
    c_pc: usize,
    end_pc: usize,
    fast_items: Vec<(Instr, Option<MemorySpan>)>,
    needed_slots: usize,
}

fn elide_once_in_function(prepared: &mut Prepared, func_idx: usize) -> bool {
    let instrs = &prepared.functions[func_idx].instructions;
    let spans = &prepared.functions[func_idx].spans;
    let orig_slots = prepared.functions[func_idx].slots;
    let fallback_pcs = compute_fallback_pcs(instrs);
    let mut found: Option<ElidePlan> = None;

    for (c_pc, &is_fb) in fallback_pcs.iter().enumerate() {
        if is_fb {
            continue;
        }
        if let Some(plan) = try_plan_elide(prepared, instrs, spans, c_pc, orig_slots) {
            found = Some(plan);
            break;
        }
    }
    let Some(plan) = found else {
        return false;
    };

    let old_instrs = prepared.functions[func_idx].instructions.clone();
    let old_spans = prepared.functions[func_idx].spans.clone();
    let old_len = old_instrs.len();
    let mut pc_map = vec![0usize; old_len + 1];
    let mut out_instrs = Vec::with_capacity(old_len + plan.fast_items.len() + 3);
    let mut out_spans = Vec::with_capacity(old_len + plan.fast_items.len() + 3);
    let mut remap_old = Vec::with_capacity(old_len + plan.fast_items.len() + 3);

    for p in 0..plan.c_pc {
        pc_map[p] = out_instrs.len();
        out_instrs.push(old_instrs[p].clone());
        out_spans.push(old_spans[p]);
        remap_old.push(true);
    }

    let guard_idx = out_instrs.len();
    let c_span = old_spans[plan.c_pc];
    out_instrs.push(Instr::GuardInlined {
        callee: None,
        miss_pc: 0,
    });
    out_spans.push(c_span);
    remap_old.push(false);

    for (ins, sp) in plan.fast_items {
        out_instrs.push(ins);
        out_spans.push(sp);
        remap_old.push(false);
    }

    let jump_idx = out_instrs.len();
    out_instrs.push(Instr::Jump { target: 0 });
    out_spans.push(c_span);
    remap_old.push(false);

    let miss_new_pc = out_instrs.len();
    for p in plan.c_pc..=plan.end_pc {
        pc_map[p] = out_instrs.len();
        out_instrs.push(old_instrs[p].clone());
        out_spans.push(old_spans[p]);
        remap_old.push(true);
    }
    // Any external jump to `c_pc` enters the guarded fast path at `guard_idx`.
    pc_map[plan.c_pc] = guard_idx;

    let after_new_pc = out_instrs.len();
    for p in plan.end_pc + 1..old_len {
        pc_map[p] = out_instrs.len();
        out_instrs.push(old_instrs[p].clone());
        out_spans.push(old_spans[p]);
        remap_old.push(true);
    }
    pc_map[old_len] = out_instrs.len();

    for (idx, ins) in out_instrs.iter_mut().enumerate() {
        if remap_old[idx] {
            remap_instr_targets(ins, &pc_map);
        }
    }
    if let Instr::GuardInlined { miss_pc, .. } = &mut out_instrs[guard_idx] {
        *miss_pc = miss_new_pc;
    }
    if let Instr::Jump { target } = &mut out_instrs[jump_idx] {
        *target = after_new_pc;
    }

    let func = &mut prepared.functions[func_idx];
    func.instructions = out_instrs;
    func.spans = out_spans;
    func.slots = func.slots.max(plan.needed_slots);
    true
}

#[allow(clippy::too_many_lines)]
fn try_plan_elide(
    prepared: &Prepared,
    instrs: &[Instr],
    spans: &[Option<MemorySpan>],
    c_pc: usize,
    scratch_base: usize,
) -> Option<ElidePlan> {
    let Instr::Construct {
        dst: obj,
        tag,
        fields,
        dicts,
        ..
    } = &instrs[c_pc]
    else {
        return None;
    };
    if !dicts.is_empty() || fields.is_empty() || c_pc + 1 >= instrs.len() {
        return None;
    }
    let tag_str = prepared.tags.get(*tag)?.as_str();
    if tag_str.starts_with('$') && tag_str != "$tuple" {
        return None;
    }
    let mut field_slots_seen = BTreeSet::new();
    for &fs in fields {
        if !field_slots_seen.insert(fs) {
            return None;
        }
    }

    let len = instrs.len();
    let body_start = if let Instr::MatchBranch {
        object: m_obj,
        pattern,
        then_pc,
        else_pc,
    } = &instrs[c_pc + 1]
        && m_obj == obj
    {
        if *else_pc != c_pc + 2
            || *then_pc <= *else_pc
            || *then_pc >= len
            || !pattern_matches_known_tag(pattern, tag_str, fields.len())
            || !matches!(instrs[*then_pc - 1], Instr::MatchFail)
            || !instrs[c_pc + 2..*then_pc - 1]
                .iter()
                .all(|ins| matches!(ins, Instr::Drop { .. }))
        {
            return None;
        }
        *then_pc
    } else {
        c_pc + 1
    };

    let scan_limit = (body_start + 12).min(len);
    let mut end_pc_opt = None;
    let mut proj_counts = vec![0usize; fields.len()];
    for (p, ins) in instrs.iter().enumerate().take(scan_limit).skip(body_start) {
        match ins {
            Instr::Project {
                dst,
                object: o,
                field,
            } if o == obj => {
                if *dst == *obj || *field >= fields.len() {
                    return None;
                }
                proj_counts[*field] += 1;
            }
            Instr::ProjectOwned {
                object: o, field, ..
            } if o == obj => {
                if *field >= fields.len() {
                    return None;
                }
                proj_counts[*field] += 1;
                end_pc_opt = Some(p);
                break;
            }
            Instr::Drop { src } if src == obj => {
                end_pc_opt = Some(p);
                break;
            }
            Instr::MatchFlag {
                dst,
                object: o,
                pattern,
            } if o == obj => {
                if *dst == *obj || !is_flat_tag_pattern(pattern) {
                    return None;
                }
            }
            other => {
                if instr_reads_slot(other, *obj)
                    || instr_writes_slot(other, *obj)
                    || !is_safe_intervening(other)
                {
                    return None;
                }
            }
        }
    }
    let end_pc = end_pc_opt?;

    // Verify no instruction outside `c_pc ..= end_pc` (nor anything inside besides
    // the optional `c_pc + 1` `MatchBranch`) jumps into `c_pc + 1 ..= end_pc`.
    for (idx, other) in instrs.iter().enumerate() {
        if body_start > c_pc + 1 && idx == c_pc + 1 {
            continue;
        }
        if jumps_into_range(other, c_pc + 1, end_pc) {
            return None;
        }
    }

    let c_span = spans[c_pc];
    let mut fast_items: Vec<(Instr, Option<MemorySpan>)> = Vec::new();
    let mut rem = proj_counts.clone();
    for (i, &f_slot) in fields.iter().enumerate() {
        if rem[i] == 0 {
            fast_items.push((Instr::Drop { src: f_slot }, c_span));
        } else {
            fast_items.push((
                Instr::Move {
                    dst: scratch_base + i,
                    src: f_slot,
                },
                c_span,
            ));
        }
    }

    for p in body_start..=end_pc {
        let sp = spans[p];
        match &instrs[p] {
            Instr::Project {
                dst,
                object: o,
                field,
            } if o == obj => {
                rem[*field] -= 1;
                let s_slot = scratch_base + *field;
                if rem[*field] == 0 {
                    fast_items.push((
                        Instr::Move {
                            dst: *dst,
                            src: s_slot,
                        },
                        sp,
                    ));
                } else {
                    fast_items.push((
                        Instr::Dup {
                            src: s_slot,
                            dst: *dst,
                        },
                        sp,
                    ));
                }
            }
            Instr::ProjectOwned {
                dst,
                object: o,
                field,
            } if o == obj => {
                rem[*field] -= 1;
                fast_items.push((
                    Instr::Move {
                        dst: *dst,
                        src: scratch_base + *field,
                    },
                    sp,
                ));
            }
            Instr::Drop { src } if src == obj => {}
            Instr::MatchFlag {
                dst,
                object: o,
                pattern,
            } if o == obj => {
                let matched = pattern_matches_known_tag(pattern, tag_str, fields.len());
                fast_items.push((
                    Instr::Literal {
                        dst: *dst,
                        value: Immediate::Bool(matched),
                    },
                    sp,
                ));
            }
            other => fast_items.push((other.clone(), sp)),
        }
    }

    Some(ElidePlan {
        c_pc,
        end_pc,
        fast_items,
        needed_slots: scratch_base + fields.len(),
    })
}

pub(super) fn pattern_matches_known_tag(pattern: &Pat, tag_str: &str, arity: usize) -> bool {
    match pattern {
        Pat::Tuple(subs) => {
            tag_str == "$tuple"
                && subs.len() == arity
                && subs.iter().all(|p| matches!(p, Pat::Wild | Pat::Bind(_)))
        }
        Pat::Con(con, subs) => {
            matches!(con.rep, Rep::Tagged)
                && subs.len() == arity
                && subs.iter().all(|p| matches!(p, Pat::Wild | Pat::Bind(_)))
                && tag_eq_parts(tag_str, &con.module, &con.ty, &con.name)
        }
        _ => false,
    }
}

fn is_flat_tag_pattern(pattern: &Pat) -> bool {
    match pattern {
        Pat::Tuple(subs) => subs.iter().all(|p| matches!(p, Pat::Wild | Pat::Bind(_))),
        Pat::Con(con, subs) => {
            matches!(con.rep, Rep::Tagged)
                && subs.iter().all(|p| matches!(p, Pat::Wild | Pat::Bind(_)))
        }
        _ => false,
    }
}

pub(super) fn tag_eq_parts(tag: &str, module: &str, ty: &str, name: &str) -> bool {
    tag.strip_prefix(module)
        .and_then(|s| s.strip_prefix('.'))
        .and_then(|s| s.strip_prefix(ty))
        .and_then(|s| s.strip_prefix('.'))
        == Some(name)
}

pub(super) const fn is_safe_intervening(instr: &Instr) -> bool {
    match instr {
        Instr::Literal { .. }
        | Instr::String { .. }
        | Instr::BigInt { .. }
        | Instr::Label { .. }
        | Instr::ServiceTag { .. }
        | Instr::Dup { .. }
        | Instr::Move { .. }
        | Instr::Drop { .. }
        | Instr::Binary { .. }
        | Instr::Not { .. }
        | Instr::Neg { .. }
        | Instr::Construct { .. }
        | Instr::Record { .. }
        | Instr::Project { .. }
        | Instr::ProjectOwned { .. }
        | Instr::Field { .. }
        | Instr::FieldSlot { .. }
        | Instr::Closure { .. }
        | Instr::Dictionary { .. }
        | Instr::Method { .. } => true,
        Instr::Compute { left, right, .. } => {
            !matches!(left, ValueSource::Cell(_)) && !matches!(right, ValueSource::Cell(_))
        }
        Instr::IntBit { left, right, .. } => {
            !matches!(left, ValueSource::Cell(_)) && !matches!(right, Some(ValueSource::Cell(_)))
        }
        Instr::ClosureSpec(op) => op.hit_pc == 0,
        _ => false,
    }
}

fn jumps_into_range(instr: &Instr, lo: usize, hi: usize) -> bool {
    let in_r = |t: usize| t >= lo && t <= hi;
    match instr {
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
        } => in_r(*then_pc) || in_r(*else_pc),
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
        } => in_r(*lt_pc) || in_r(*eq_pc) || in_r(*gt_pc),
        Instr::SwitchTag(op) => {
            in_r(op.default_pc) || op.arms.iter().any(|arm| in_r(arm.target_pc))
        }
        Instr::LoadPool { hit_pc, .. } | Instr::UnpackOwned { hit_pc, .. } => in_r(*hit_pc),
        Instr::ClosureSpec(op) => op.hit_pc != 0 && in_r(op.hit_pc),
        Instr::TryCall(op) => in_r(op.hit_pc),
        Instr::CallDirect(op) | Instr::TailCallDirect(op) => in_r(op.hit_pc),
        Instr::Jump { target }
        | Instr::GuardInlined {
            miss_pc: target, ..
        } => in_r(*target),
        _ => false,
    }
}
