//! Single-constructor `Match(Pat::Con) + Project(flag) + Branch + unpack`
//! pattern analysis shared by `#1819` argument and return scalarization.

use std::collections::BTreeSet;

use flick_core::ir::{Pat, Rep};

use flick_vm_core::tag_eq_con_parts;

use super::opcode::{CompiledFunction, Instr, Prepared};
use super::opt_pc::{collect_jump_targets, compute_fallback_pcs};
use super::opt_scalarize_call::MAX_SCALAR_AGG_FIELDS;
use super::opt_slots::{instr_reads_slot, instr_writes_slot};

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum RetAggShape {
    Tagged { tag: usize, arity: usize },
    Record { labels: Vec<String> },
}

impl RetAggShape {
    pub(super) const fn arity(&self) -> usize {
        match self {
            Self::Tagged { arity, .. } => *arity,
            Self::Record { labels } => labels.len(),
        }
    }
}

pub(super) enum RetSite {
    Ctor {
        ctor_pc: usize,
        ret_pc: usize,
        field_slots: Vec<usize>,
    },
    SelfTail {
        call_pc: usize,
        ret_pc: usize,
        ret_slot: usize,
    },
}

pub(super) struct CalleeRetPlan {
    pub(super) shape: RetAggShape,
    pub(super) sites: Vec<RetSite>,
}

/// Returns `true` when `tok` produced by `DropReuse` is ONLY consumed by
/// `Reuse`, `ReuseRecord`, or `Drop(tok)` (never overwritten or escaping).
pub(super) fn reuse_token_is_eliminable(func: &CompiledFunction, tok: usize) -> bool {
    let mut def_count = 0usize;
    for ins in &func.instructions {
        if instr_writes_slot(ins, tok) {
            if matches!(ins, Instr::DropReuse { dst, .. } if *dst == tok) {
                def_count += 1;
                if def_count > 1 {
                    return false;
                }
            } else {
                return false;
            }
        }
        if instr_reads_slot(ins, tok) {
            let ok = match ins {
                Instr::Reuse {
                    object,
                    fields,
                    dicts,
                    ..
                } => *object == tok && !fields.contains(&tok) && !dicts.contains(&tok),
                Instr::ReuseRecord { object, fields, .. } => {
                    *object == tok && fields.iter().all(|(_, s)| *s != tok)
                }
                Instr::Drop { src } => *src == tok,
                _ => false,
            };
            if !ok {
                return false;
            }
        }
    }
    def_count == 1
}

/// Checks that every `Return` in `func` returns either a freshly constructed
/// aggregate of uniform `RetAggShape` (`2..=4` fields) or a self-`TailCallDirect`.
pub(super) fn analyze_callee_returns(
    func: &CompiledFunction,
    self_code: usize,
) -> Option<CalleeRetPlan> {
    let jump_targets = collect_jump_targets(&func.instructions);
    let fallback_pcs = compute_fallback_pcs(&func.instructions);

    let mut shape: Option<RetAggShape> = None;
    let mut sites: Vec<RetSite> = Vec::new();
    let mut ctor_count = 0usize;

    for (ret_pc, instr) in func.instructions.iter().enumerate() {
        match instr {
            Instr::ReturnUnit | Instr::ReturnMulti { .. } => return None,
            Instr::Return { value: ret_slot } => {
                if let Some(call_pc) =
                    find_self_tail_before_return(&func.instructions, ret_pc, *ret_slot, self_code)
                {
                    sites.push(RetSite::SelfTail {
                        call_pc,
                        ret_pc,
                        ret_slot: *ret_slot,
                    });
                    continue;
                }
                let (ctor_pc, this_shape, field_slots) = find_ret_agg_ctor(
                    &func.instructions,
                    ret_pc,
                    *ret_slot,
                    &jump_targets,
                    &fallback_pcs,
                )?;
                if let Some(prev) = &shape {
                    if prev != &this_shape {
                        return None;
                    }
                } else {
                    shape = Some(this_shape);
                }
                ctor_count += 1;
                sites.push(RetSite::Ctor {
                    ctor_pc,
                    ret_pc,
                    field_slots,
                });
            }
            _ => {}
        }
    }

    if ctor_count == 0 {
        return None;
    }
    Some(CalleeRetPlan {
        shape: shape?,
        sites,
    })
}

fn find_self_tail_before_return(
    instrs: &[Instr],
    ret_pc: usize,
    ret_slot: usize,
    self_code: usize,
) -> Option<usize> {
    let mut pc = ret_pc;
    while pc > 0 {
        pc -= 1;
        if let Instr::TailCallDirect(op) = &instrs[pc]
            && op.code == self_code
            && op.hit_pc == ret_pc
            && op.dsts.as_slice() == [ret_slot]
        {
            return Some(pc);
        }
    }
    None
}

fn find_ret_agg_ctor(
    instrs: &[Instr],
    ret_pc: usize,
    ret_slot: usize,
    jump_targets: &BTreeSet<usize>,
    fallback_pcs: &[bool],
) -> Option<(usize, RetAggShape, Vec<usize>)> {
    if fallback_pcs[ret_pc] {
        return None;
    }
    let mut pc = ret_pc;
    while pc > 0 {
        if jump_targets.contains(&pc) {
            return None;
        }
        pc -= 1;
        if fallback_pcs[pc] {
            return None;
        }
        match &instrs[pc] {
            Instr::Drop { src } if *src != ret_slot => {}
            Instr::Construct {
                dst,
                tag,
                fields,
                dicts,
                rep,
                ..
            } if *dst == ret_slot
                && rep.c_struct().is_none()
                && dicts.is_empty()
                && (2..=MAX_SCALAR_AGG_FIELDS).contains(&fields.len()) =>
            {
                let mut uniq = BTreeSet::new();
                if fields.iter().any(|&s| !uniq.insert(s)) {
                    return None;
                }
                for mid in &instrs[(pc + 1)..ret_pc] {
                    if fields
                        .iter()
                        .any(|&s| instr_reads_slot(mid, s) || instr_writes_slot(mid, s))
                    {
                        return None;
                    }
                }
                return Some((
                    pc,
                    RetAggShape::Tagged {
                        tag: *tag,
                        arity: fields.len(),
                    },
                    fields.clone(),
                ));
            }
            // the caller rebuilds a scalarized return as a cell, so a C struct keeps its own
            Instr::Record { dst, fields, rep }
                if *dst == ret_slot
                    && rep.is_cell()
                    && (2..=MAX_SCALAR_AGG_FIELDS).contains(&fields.len()) =>
            {
                let mut pairs: Vec<(String, usize)> = fields.clone();
                for i in 1..pairs.len() {
                    let mut j = i;
                    while j > 0 && pairs[j - 1].0 > pairs[j].0 {
                        pairs.swap(j - 1, j);
                        j -= 1;
                    }
                }
                let mut uniq = BTreeSet::new();
                let mut labels = Vec::with_capacity(pairs.len());
                let mut slots = Vec::with_capacity(pairs.len());
                for (k, s) in pairs {
                    if !uniq.insert(s) {
                        return None;
                    }
                    labels.push(k);
                    slots.push(s);
                }
                for mid in &instrs[(pc + 1)..ret_pc] {
                    if slots
                        .iter()
                        .any(|&s| instr_reads_slot(mid, s) || instr_writes_slot(mid, s))
                    {
                        return None;
                    }
                }
                return Some((pc, RetAggShape::Record { labels }, slots));
            }
            _ => return None,
        }
    }
    None
}

/// Matched single-constructor `Match + Project(flag) + Branch + unpack` sequence
/// starting at `start_pc` on `obj_slot`.
pub(super) struct MatchConUnpack {
    pub(super) tag_id: usize,
    pub(super) arity: usize,
    /// `pc` of `Match`, `Project(flag)`, `Branch` (always `start_pc..start_pc + 3`).
    pub(super) start_pc: usize,
    /// Last instruction in the unpack cluster (inclusive).
    pub(super) death_pc: usize,
    /// `else_pc` of the `Branch` (dead when tag matches statically).
    pub(super) else_pc: usize,
    /// `obj_slot` `Drop` or `DropReuse` pc inside `then` path.
    pub(super) obj_death_pc: usize,
    /// Optional reuse token produced by `DropReuse` on `obj_slot`.
    pub(super) reuse_tok: Option<usize>,
    /// Optional `Drop` pc for the match-result tuple `m` (if `m` didn't die on `ProjectOwned`).
    pub(super) match_drop_pc: Option<usize>,
    /// For each constructor field `0..arity`, the `(proj_pc, dst_slot)` uses on `m`.
    pub(super) field_uses: Vec<Vec<(usize, usize)>>,
}

/// Recognizes:
/// ```text
/// start_pc + 0: Match { dst: m, object: obj, pattern: Pat::Con(con, items) }
/// start_pc + 1: Project { dst: flag, object: m, field: 0 }
/// start_pc + 2: Branch { condition: flag, then_pc: start_pc + 3, else_pc }
/// start_pc + 3..=death_pc: Drop/DropReuse(obj) + Project/ProjectOwned/Drop(m)
/// ```
/// where `con` is a boxed dictionary-free constructor with `1..=4` Bind/Wild fields.
#[expect(
    clippy::too_many_lines,
    reason = "single-pass structural match over Match + Project + Branch + unpack cluster"
)]
pub(super) fn match_con_unpack(
    prepared: &Prepared,
    func: &CompiledFunction,
    start_pc: usize,
    obj_slot: usize,
    jump_targets: &BTreeSet<usize>,
    fallback_pcs: &[bool],
) -> Option<MatchConUnpack> {
    let instrs = &func.instructions;
    let len = instrs.len();
    if start_pc + 4 > len || fallback_pcs[start_pc] {
        return None;
    }
    let Instr::Match {
        dst: m_slot,
        object,
        pattern,
    } = &instrs[start_pc]
    else {
        return None;
    };
    let Pat::Con(con, items) = pattern.as_ref() else {
        return None;
    };
    if *object != obj_slot
        || *m_slot == obj_slot
        || con.dicts != 0
        || con.arity != items.len()
        || items.is_empty()
        || items.len() > MAX_SCALAR_AGG_FIELDS
        || matches!(con.rep, Rep::Literal(_) | Rep::Unboxed | Rep::Typeof(_))
    {
        return None;
    }
    let mut bind_to_field = Vec::new();
    for (f_idx, item) in items.iter().enumerate() {
        match item {
            Pat::Bind(_) => bind_to_field.push(f_idx),
            Pat::Wild => {}
            _ => return None,
        }
    }
    let tag_id = prepared
        .tags
        .iter()
        .position(|t| tag_eq_con_parts(t, &con.module, &con.ty, &con.name))?;
    if jump_targets.contains(&(start_pc + 1)) || jump_targets.contains(&(start_pc + 2)) {
        return None;
    }
    let Instr::Project {
        dst: flag_slot,
        object: flag_obj,
        field: 0,
    } = instrs[start_pc + 1]
    else {
        return None;
    };
    if flag_obj != *m_slot || flag_slot == *m_slot || flag_slot == obj_slot {
        return None;
    }
    let Instr::Branch {
        condition,
        then_pc,
        else_pc,
    } = instrs[start_pc + 2]
    else {
        return None;
    };
    if condition != flag_slot || then_pc != start_pc + 3 || else_pc <= then_pc || else_pc >= len {
        return None;
    }

    let mut obj_death_pc = None;
    let mut reuse_tok = None;
    let mut match_dead = false;
    let mut match_drop_pc = None;
    let mut field_uses: Vec<Vec<(usize, usize)>> = vec![Vec::new(); con.arity];
    let mut pc = then_pc;

    while pc < else_pc {
        if pc > then_pc && jump_targets.contains(&pc) {
            return None;
        }
        if fallback_pcs[pc] {
            return None;
        }
        match &instrs[pc] {
            Instr::Drop { src } if *src == obj_slot && obj_death_pc.is_none() => {
                obj_death_pc = Some(pc);
            }
            Instr::DropReuse { dst: tok, object }
                if *object == obj_slot
                    && obj_death_pc.is_none()
                    && *tok != obj_slot
                    && *tok != *m_slot
                    && reuse_token_is_eliminable(func, *tok) =>
            {
                obj_death_pc = Some(pc);
                reuse_tok = Some(*tok);
            }
            Instr::Project { dst, object, field }
                if *object == *m_slot && !match_dead && *field >= 1 && *dst != *m_slot =>
            {
                let f_idx = *bind_to_field.get(*field - 1)?;
                field_uses[f_idx].push((pc, *dst));
            }
            Instr::ProjectOwned { dst, object, field }
                if *object == *m_slot && !match_dead && *field >= 1 && *dst != *m_slot =>
            {
                let f_idx = *bind_to_field.get(*field - 1)?;
                field_uses[f_idx].push((pc, *dst));
                match_dead = true;
            }
            Instr::Drop { src } if *src == *m_slot && !match_dead => {
                match_dead = true;
                match_drop_pc = Some(pc);
            }
            _ => return None,
        }
        if obj_death_pc.is_some() && match_dead {
            break;
        }
        pc += 1;
    }

    let obj_d_pc = obj_death_pc?;
    if !match_dead {
        return None;
    }
    let death_pc = pc;
    if instrs[(death_pc + 1)..else_pc].iter().any(|ins| {
        instr_reads_slot(ins, obj_slot)
            || instr_writes_slot(ins, obj_slot)
            || instr_reads_slot(ins, *m_slot)
            || instr_writes_slot(ins, *m_slot)
    }) {
        return None;
    }
    let else_refs = instrs
        .iter()
        .enumerate()
        .filter(|&(i, ins)| {
            if i == start_pc + 2 {
                return false;
            }
            let mut hits = false;
            ins.for_each_pc_target(|t| {
                if t == else_pc {
                    hits = true;
                }
            });
            hits
        })
        .count();
    if else_refs > 0 {
        return None;
    }

    Some(MatchConUnpack {
        tag_id,
        arity: con.arity,
        start_pc,
        death_pc,
        else_pc,
        obj_death_pc: obj_d_pc,
        reuse_tok,
        match_drop_pc,
        field_uses,
    })
}

/// Checks if the `else_pc..` tail after a statically matched `MatchConUnpack`
/// is completely unreachable from `0..else_pc` once `start_pc + 2` is removed.
pub(super) fn else_tail_is_unreachable(func: &CompiledFunction, mu: &MatchConUnpack) -> bool {
    if mu.else_pc == 0
        || !func.instructions[mu.else_pc - 1]
            .meta()
            .control
            .ends_block()
    {
        return false;
    }
    func.instructions[..mu.else_pc]
        .iter()
        .enumerate()
        .all(|(i, ins)| {
            if i == mu.start_pc + 2 {
                return true;
            }
            let mut hits_tail = false;
            ins.for_each_pc_target(|t| {
                if t >= mu.else_pc {
                    hits_tail = true;
                }
            });
            !hits_tail
        })
}

/// Matches a caller-side `match call(...) with | Con u v -> ...` right at
/// `start_pc`, returning `(death_pc, field_dsts)`.
#[expect(
    clippy::too_many_arguments,
    reason = "shares precomputed jump_targets and fallback_pcs with match_caller_unpack"
)]
pub(super) fn match_caller_match_con(
    prepared: &Prepared,
    func: &CompiledFunction,
    start_pc: usize,
    ret_slot: usize,
    expected_tag: usize,
    expected_arity: usize,
    jump_targets: &BTreeSet<usize>,
    fallback_pcs: &[bool],
) -> Option<(usize, Vec<Option<usize>>)> {
    let mu = match_con_unpack(
        prepared,
        func,
        start_pc,
        ret_slot,
        jump_targets,
        fallback_pcs,
    )?;
    if mu.tag_id != expected_tag
        || mu.arity != expected_arity
        || mu.reuse_tok.is_some()
        || !mu.field_uses.iter().all(|u| u.len() <= 1)
    {
        return None;
    }
    let mut field_dsts = vec![None; expected_arity];
    let mut seen = BTreeSet::new();
    for (i, uses) in mu.field_uses.iter().enumerate() {
        if let &[(_, d)] = uses.as_slice() {
            if !seen.insert(d) {
                return None;
            }
            field_dsts[i] = Some(d);
        }
    }
    if seen.is_empty() {
        return None;
    }
    Some((mu.death_pc, field_dsts))
}

/// Checks if `func.instructions[start_pc]` is a `Call`/`TailCall` to a helper
/// whose parameter `p_idx` receives `ret_slot` and unpacks it at PC 0 via
/// `MatchConUnpack` matching `(expected_tag, expected_arity)`.
pub(super) fn match_caller_helper_con(
    prepared: &Prepared,
    func: &CompiledFunction,
    start_pc: usize,
    ret_slot: usize,
    expected_tag: usize,
    expected_arity: usize,
    fallback_pcs: &[bool],
) -> Option<(usize, usize, bool)> {
    if start_pc >= func.instructions.len() || fallback_pcs[start_pc] {
        return None;
    }
    let (is_tail, helper_code, args) = match &func.instructions[start_pc] {
        Instr::Call { code, args, .. } => (false, *code, args),
        Instr::TailCall { code, args, .. } => (true, *code, args),
        _ => return None,
    };
    let mut matched_idx = None;
    for (i, &s) in args.iter().enumerate() {
        if s == ret_slot {
            if matched_idx.is_some() {
                return None;
            }
            matched_idx = Some(i);
        }
    }
    let p_idx = matched_idx?;
    if args.len() - 1 + expected_arity > super::opcode::MAX_TAIL_ARGS {
        return None;
    }
    // `ret_slot` must not be touched after `start_pc`.
    if func.instructions[(start_pc + 1)..]
        .iter()
        .any(|ins| instr_reads_slot(ins, ret_slot) || instr_writes_slot(ins, ret_slot))
    {
        return None;
    }
    let helper = prepared.functions.get(helper_code)?;
    let p_slot = *helper.params.get(p_idx)?;
    let h_jumps = super::opt_pc::collect_jump_targets(&helper.instructions);
    let h_fb = super::opt_pc::compute_fallback_pcs(&helper.instructions);
    let mu = match_con_unpack(prepared, helper, 0, p_slot, &h_jumps, &h_fb)?;
    if mu.tag_id != expected_tag || mu.arity != expected_arity {
        return None;
    }
    Some((helper_code, p_idx, is_tail))
}
