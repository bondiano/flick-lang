//! Function-body synthesis helpers for `#1819` scalarized aggregate arguments
//! and multi-register returns (`ReturnMulti`).

use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::memory::{MemorySpan, ValueRep};

use super::block_table::compute_block_lengths;
use super::opcode::{CompiledFunction, DirectCallOp, Instr, MAX_TAIL_ARGS, Prepared};
use super::opt_pc::{collect_jump_targets, compute_fallback_pcs, rewrite_with_pc_map};
use super::opt_scalarize_call::ParamPlan;
use super::opt_scalarize_match::{
    CalleeRetPlan, RetAggShape, RetSite, else_tail_is_unreachable, match_con_unpack,
};
use super::opt_slots::{entry_block_end, instr_reads_slot, instr_writes_slot};

/// Synthesizes a function cloned from `base` with each scalarized parameter
/// flattened into direct field parameters and its entry-block projections
/// eliminated.
#[expect(
    clippy::too_many_lines,
    reason = "single-pass entry unpack rewrite across all scalarized parameters"
)]
pub(super) fn synthesize_scalar_arg_fn(
    prepared: &Prepared,
    base: &CompiledFunction,
    plan: &[ParamPlan],
) -> Option<CompiledFunction> {
    if plan.len() != base.params.len() {
        return None;
    }
    let entry_end = entry_block_end(&base.instructions);
    let mut next_slot = base.slots;
    let mut new_params = Vec::new();
    let mut chosen_slots: BTreeSet<usize> = BTreeSet::new();
    for (p_idx, &p_slot) in base.params.iter().enumerate() {
        if matches!(plan[p_idx], ParamPlan::Keep) {
            chosen_slots.insert(p_slot);
        }
    }

    let mut repls: Vec<Vec<(Instr, Option<MemorySpan>)>> = base
        .instructions
        .iter()
        .zip(&base.spans)
        .map(|(ins, &sp)| vec![(ins.clone(), sp)])
        .collect();

    let mut eliminated_reuse_toks = BTreeSet::new();
    for (p_idx, p_plan) in plan.iter().enumerate() {
        let p_slot = base.params[p_idx];
        match p_plan {
            ParamPlan::Keep => {
                new_params.push(p_slot);
            }
            ParamPlan::Tagged { arity } => {
                let mut death_pc = None;
                let mut uses: Vec<Vec<(usize, usize)>> = vec![Vec::new(); *arity];
                for pc in 0..entry_end {
                    match &base.instructions[pc] {
                        Instr::Project { dst, object, field } if *object == p_slot => {
                            uses.get_mut(*field)?.push((pc, *dst));
                        }
                        Instr::ProjectOwned { dst, object, field } if *object == p_slot => {
                            uses.get_mut(*field)?.push((pc, *dst));
                            death_pc = Some(pc);
                        }
                        Instr::Drop { src } if *src == p_slot => {
                            repls[pc].clear();
                            death_pc = Some(pc);
                        }
                        Instr::DropReuse { dst: tok, object } if *object == p_slot => {
                            eliminated_reuse_toks.insert(*tok);
                            repls[pc].clear();
                            death_pc = Some(pc);
                        }
                        _ => {}
                    }
                }
                let d_pc = death_pc?;
                bind_flattened_fields(
                    base,
                    &uses,
                    d_pc,
                    &mut next_slot,
                    &mut chosen_slots,
                    &mut new_params,
                    &mut repls,
                );
            }
            ParamPlan::Record { labels } => {
                let mut death_pc = None;
                let mut uses: Vec<Vec<(usize, usize)>> = vec![Vec::new(); labels.len()];
                for pc in 0..entry_end {
                    match &base.instructions[pc] {
                        Instr::Field {
                            dst, object, field, ..
                        }
                        | Instr::FieldSlot {
                            dst, object, field, ..
                        } if *object == p_slot => {
                            let f_idx = labels.iter().position(|k| k == field)?;
                            uses[f_idx].push((pc, *dst));
                        }
                        Instr::Drop { src } if *src == p_slot => {
                            repls[pc].clear();
                            death_pc = Some(pc);
                        }
                        Instr::DropReuse { dst: tok, object } if *object == p_slot => {
                            eliminated_reuse_toks.insert(*tok);
                            repls[pc].clear();
                            death_pc = Some(pc);
                        }
                        _ => {}
                    }
                }
                let d_pc = death_pc?;
                bind_flattened_fields(
                    base,
                    &uses,
                    d_pc,
                    &mut next_slot,
                    &mut chosen_slots,
                    &mut new_params,
                    &mut repls,
                );
            }
            ParamPlan::MatchCon { tag_id, .. } => {
                let jump_targets = collect_jump_targets(&base.instructions);
                let fallback_pcs = compute_fallback_pcs(&base.instructions);
                let mu = match_con_unpack(prepared, base, 0, p_slot, &jump_targets, &fallback_pcs)?;
                if mu.tag_id != *tag_id {
                    return None;
                }
                repls[mu.start_pc].clear();
                repls[mu.start_pc + 1].clear();
                repls[mu.start_pc + 2].clear();
                repls[mu.obj_death_pc].clear();
                if let Some(tok) = mu.reuse_tok {
                    eliminated_reuse_toks.insert(tok);
                }
                if let Some(md_pc) = mu.match_drop_pc {
                    repls[md_pc].clear();
                }
                if else_tail_is_unreachable(base, &mu) {
                    for slot in &mut repls[mu.else_pc..] {
                        slot.clear();
                    }
                }
                bind_flattened_fields(
                    base,
                    &mu.field_uses,
                    mu.death_pc,
                    &mut next_slot,
                    &mut chosen_slots,
                    &mut new_params,
                    &mut repls,
                );
            }
        }
    }

    if !eliminated_reuse_toks.is_empty() {
        for (pc, ins) in base.instructions.iter().enumerate() {
            match ins {
                Instr::Reuse {
                    dst,
                    object,
                    tag,
                    fields,
                    dicts,
                    layout,
                } if eliminated_reuse_toks.contains(object) => {
                    repls[pc] = vec![(
                        Instr::Construct {
                            dst: *dst,
                            tag: *tag,
                            fields: fields.clone(),
                            dicts: dicts.clone(),
                            rep: ValueRep::Cell,
                            layout: layout.clone(),
                        },
                        base.spans[pc],
                    )];
                }
                Instr::ReuseRecord {
                    dst,
                    object,
                    fields,
                } if eliminated_reuse_toks.contains(object) => {
                    repls[pc] = vec![(
                        Instr::Record {
                            dst: *dst,
                            fields: fields.clone(),
                            rep: ValueRep::Cell,
                        },
                        base.spans[pc],
                    )];
                }
                Instr::Drop { src } if eliminated_reuse_toks.contains(src) => {
                    repls[pc].clear();
                }
                _ => {}
            }
        }
    }

    if new_params.len() > MAX_TAIL_ARGS {
        return None;
    }
    let (instrs, spans) = rewrite_with_pc_map(repls, &[]);
    let block_len = compute_block_lengths(&instrs);
    Some(CompiledFunction {
        params: new_params,
        slots: next_slot,
        instructions: instrs,
        spans,
        debug: base.debug.clone(),
        reserve: None,
        block_len,
    })
}

fn bind_flattened_fields(
    base: &CompiledFunction,
    uses: &[Vec<(usize, usize)>],
    death_pc: usize,
    next_slot: &mut usize,
    chosen_slots: &mut BTreeSet<usize>,
    new_params: &mut Vec<usize>,
    repls: &mut [Vec<(Instr, Option<MemorySpan>)>],
) {
    let mut death_drops = Vec::new();
    for field_uses in uses {
        match field_uses.as_slice() {
            [] => {
                let s = *next_slot;
                *next_slot += 1;
                new_params.push(s);
                death_drops.push((Instr::Drop { src: s }, base.spans[death_pc]));
            }
            &[(proj_pc, dst)] => {
                let can_direct = !chosen_slots.contains(&dst)
                    && base.instructions[..proj_pc]
                        .iter()
                        .all(|ins| !instr_reads_slot(ins, dst) && !instr_writes_slot(ins, dst));
                if can_direct {
                    chosen_slots.insert(dst);
                    new_params.push(dst);
                    repls[proj_pc].clear();
                } else {
                    let s = *next_slot;
                    *next_slot += 1;
                    new_params.push(s);
                    repls[proj_pc] = vec![(Instr::Move { dst, src: s }, base.spans[proj_pc])];
                }
            }
            many => {
                let s = *next_slot;
                *next_slot += 1;
                new_params.push(s);
                let last_idx = many.len() - 1;
                for (i, &(proj_pc, dst)) in many.iter().enumerate() {
                    let ins = if i < last_idx {
                        Instr::Dup { src: s, dst }
                    } else {
                        Instr::Move { dst, src: s }
                    };
                    repls[proj_pc] = vec![(ins, base.spans[proj_pc])];
                }
            }
        }
    }
    if !death_drops.is_empty() {
        repls[death_pc].extend(death_drops);
    }
}

/// Synthesizes a multi-return clone of `base` ending in [`Instr::ReturnMulti`].
#[expect(
    clippy::too_many_lines,
    reason = "handles both direct constructor returns and self-tail-call pass-through"
)]
pub(super) fn synthesize_sret_fn(
    base: &CompiledFunction,
    plan: &CalleeRetPlan,
    sret_code: usize,
) -> Option<CompiledFunction> {
    let arity = plan.shape.arity();
    let mut next_slot = base.slots;
    let mut repls: Vec<Vec<(Instr, Option<MemorySpan>)>> = base
        .instructions
        .iter()
        .zip(&base.spans)
        .map(|(ins, &sp)| vec![(ins.clone(), sp)])
        .collect();
    let mut self_tail_patches: BTreeMap<usize, (usize, usize)> = BTreeMap::new();

    for site in &plan.sites {
        match site {
            RetSite::Ctor {
                ctor_pc,
                ret_pc,
                field_slots,
            } => {
                repls[*ctor_pc].clear();
                repls[*ret_pc] = vec![(
                    Instr::ReturnMulti {
                        values: field_slots.clone(),
                    },
                    base.spans[*ret_pc],
                )];
            }
            RetSite::SelfTail {
                call_pc,
                ret_pc,
                ret_slot,
            } => {
                let Instr::TailCallDirect(op) = &base.instructions[*call_pc] else {
                    return None;
                };
                let mut tmp_dsts = Vec::with_capacity(arity);
                for _ in 0..arity {
                    tmp_dsts.push(next_slot);
                    next_slot += 1;
                }
                let new_op = Box::new(DirectCallOp {
                    dsts: tmp_dsts.clone(),
                    code: sret_code,
                    args: op.args.clone(),
                    guard_globals: op.guard_globals.clone(),
                    hit_pc: 0,
                });
                repls[*call_pc] = vec![(Instr::TailCallDirect(new_op), base.spans[*call_pc])];

                let mut ret_chunk = Vec::with_capacity(arity + 2);
                match &plan.shape {
                    RetAggShape::Tagged { .. } => {
                        for (i, &d) in tmp_dsts.iter().enumerate() {
                            let ins = if i + 1 == arity {
                                Instr::ProjectOwned {
                                    dst: d,
                                    object: *ret_slot,
                                    field: i,
                                }
                            } else {
                                Instr::Project {
                                    dst: d,
                                    object: *ret_slot,
                                    field: i,
                                }
                            };
                            ret_chunk.push((ins, base.spans[*ret_pc]));
                        }
                    }
                    RetAggShape::Record { labels } => {
                        for (label, &d) in labels.iter().zip(&tmp_dsts) {
                            ret_chunk.push((
                                Instr::Field {
                                    dst: d,
                                    object: *ret_slot,
                                    field: label.clone(),
                                    site: 0,
                                },
                                base.spans[*ret_pc],
                            ));
                        }
                        ret_chunk.push((Instr::Drop { src: *ret_slot }, base.spans[*ret_pc]));
                    }
                }
                let ret_multi_rel = ret_chunk.len();
                ret_chunk.push((Instr::ReturnMulti { values: tmp_dsts }, base.spans[*ret_pc]));
                repls[*ret_pc] = ret_chunk;
                self_tail_patches.insert(*call_pc, (*ret_pc, ret_multi_rel));
            }
        }
    }

    if !self_tail_patches.is_empty() {
        let mut starts = vec![0usize; base.instructions.len() + 1];
        let mut acc = 0usize;
        for (i, chunk) in repls.iter().enumerate() {
            starts[i] = acc;
            acc += chunk.len();
        }
        starts[base.instructions.len()] = acc;
        let (mut new_instrs, new_spans) = rewrite_with_pc_map(repls, &[]);
        for (old_call_pc, (old_ret_pc, rel)) in self_tail_patches {
            let new_call_pc = starts[old_call_pc];
            let target_pc = starts[old_ret_pc] + rel;
            if let Instr::TailCallDirect(op) = &mut new_instrs[new_call_pc] {
                op.hit_pc = target_pc;
            }
        }
        let block_len = compute_block_lengths(&new_instrs);
        return Some(CompiledFunction {
            params: base.params.clone(),
            slots: next_slot,
            instructions: new_instrs,
            spans: new_spans,
            debug: base.debug.clone(),
            reserve: None,
            block_len,
        });
    }

    let (instrs, spans) = rewrite_with_pc_map(repls, &[]);
    let block_len = compute_block_lengths(&instrs);
    Some(CompiledFunction {
        params: base.params.clone(),
        slots: next_slot,
        instructions: instrs,
        spans,
        debug: base.debug.clone(),
        reserve: None,
        block_len,
    })
}
