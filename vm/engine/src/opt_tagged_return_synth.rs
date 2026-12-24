//! Callee analysis and multi-register synthesis for 2-tag sum returns (`#2117`).
//!
//! Identifies direct callees whose every `Return` constructs one of two
//! distinct dictionary-free boxed constructors (`Option`, `Result`, or any
//! 2-variant `0..=1`-field sum) plus optional self-tail-calls, and synthesizes
//! a 2-register `ReturnMulti([disc: Bool, payload: Val])` entry point.
//! For a 0-arity arm (such as `None`), `payload` carries `Immediate::Unit`
//! (a non-owning sentinel) so no inactive payload is ever projected or heap-dropped.

use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::Pat;
use flick_core::ir::memory::{MemorySpan, ValueRep};

use super::block_table::compute_block_lengths;
use super::opcode::{CompiledFunction, DirectCallOp, Immediate, Instr};
use super::opt_pc::{collect_jump_targets, compute_fallback_pcs, rewrite_with_pc_map};
use super::opt_slots::{instr_reads_slot, instr_writes_slot};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct SumRetShape {
    pub(super) true_tag: usize,
    pub(super) true_arity: usize,
    pub(super) false_tag: usize,
    pub(super) false_arity: usize,
}

pub(super) enum SumRetSite {
    Ctor {
        ctor_pc: usize,
        ret_pc: usize,
        is_true: bool,
        payload_slot: Option<usize>,
        reuse_tok: Option<usize>,
    },
    SelfTail {
        call_pc: usize,
        ret_pc: usize,
        ret_slot: usize,
    },
}

pub(super) struct SumRetPlan {
    pub(super) shape: SumRetShape,
    pub(super) sites: Vec<SumRetSite>,
}

struct RawCtorSite {
    ctor_pc: usize,
    ret_pc: usize,
    tag: usize,
    payload_slot: Option<usize>,
    reuse_tok: Option<usize>,
}

/// Analyzes `func` to see if every exit returns one of exactly two distinct
/// dictionary-free boxed constructors with `0..=1` fields (at least one with
/// arity 1), plus optional self-`TailCallDirect` returns.
pub(super) fn analyze_sum_callee(func: &CompiledFunction, self_code: usize) -> Option<SumRetPlan> {
    let jump_targets = collect_jump_targets(&func.instructions);
    let fallback_pcs = compute_fallback_pcs(&func.instructions);

    let mut raw_ctors: Vec<RawCtorSite> = Vec::new();
    let mut self_tails: Vec<(usize, usize, usize)> = Vec::new();
    let mut seen_tags: BTreeMap<usize, usize> = BTreeMap::new();

    for (ret_pc, instr) in func.instructions.iter().enumerate() {
        match instr {
            Instr::ReturnUnit | Instr::ReturnMulti { .. } => return None,
            Instr::Return { value: ret_slot } => {
                if let Some(call_pc) =
                    find_self_tail_before_return(&func.instructions, ret_pc, *ret_slot, self_code)
                {
                    self_tails.push((call_pc, ret_pc, *ret_slot));
                    continue;
                }
                let (ctor_pc, tag, payload_slot, reuse_tok) = find_ret_sum_ctor(
                    &func.instructions,
                    ret_pc,
                    *ret_slot,
                    &jump_targets,
                    &fallback_pcs,
                )?;
                let arity = usize::from(payload_slot.is_some());
                if let Some(&prev_arity) = seen_tags.get(&tag) {
                    if prev_arity != arity {
                        return None;
                    }
                } else {
                    if seen_tags.len() >= 2 {
                        return None;
                    }
                    seen_tags.insert(tag, arity);
                }
                raw_ctors.push(RawCtorSite {
                    ctor_pc,
                    ret_pc,
                    tag,
                    payload_slot,
                    reuse_tok,
                });
            }
            _ => {}
        }
    }

    if seen_tags.len() != 2 {
        return None;
    }
    let mut iter = seen_tags.into_iter();
    let (tag_a, arity_a) = iter.next()?;
    let (tag_b, arity_b) = iter.next()?;
    if arity_a + arity_b == 0 {
        return None;
    }
    let (true_tag, true_arity, false_tag, false_arity) =
        if arity_a > arity_b || (arity_a == arity_b && tag_a < tag_b) {
            (tag_a, arity_a, tag_b, arity_b)
        } else {
            (tag_b, arity_b, tag_a, arity_a)
        };

    let mut sites = Vec::with_capacity(raw_ctors.len() + self_tails.len());
    for raw in raw_ctors {
        sites.push(SumRetSite::Ctor {
            ctor_pc: raw.ctor_pc,
            ret_pc: raw.ret_pc,
            is_true: raw.tag == true_tag,
            payload_slot: raw.payload_slot,
            reuse_tok: raw.reuse_tok,
        });
    }
    for (call_pc, ret_pc, ret_slot) in self_tails {
        sites.push(SumRetSite::SelfTail {
            call_pc,
            ret_pc,
            ret_slot,
        });
    }

    Some(SumRetPlan {
        shape: SumRetShape {
            true_tag,
            true_arity,
            false_tag,
            false_arity,
        },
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

fn find_ret_sum_ctor(
    instrs: &[Instr],
    ret_pc: usize,
    ret_slot: usize,
    jump_targets: &BTreeSet<usize>,
    fallback_pcs: &[bool],
) -> Option<(usize, usize, Option<usize>, Option<usize>)> {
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
                && dicts.is_empty()
                && *rep == ValueRep::Cell
                && fields.len() <= 1 =>
            {
                let payload = fields.first().copied();
                if let Some(p) = payload
                    && (p == ret_slot
                        || instrs[(pc + 1)..ret_pc]
                            .iter()
                            .any(|mid| instr_reads_slot(mid, p) || instr_writes_slot(mid, p)))
                {
                    return None;
                }
                return Some((pc, *tag, payload, None));
            }
            Instr::Reuse {
                dst,
                object: tok,
                tag,
                fields,
                dicts,
                ..
            } if *dst == ret_slot
                && dicts.is_empty()
                && fields.len() <= 1
                && !fields.contains(tok) =>
            {
                let payload = fields.first().copied();
                if let Some(p) = payload
                    && (p == ret_slot
                        || instrs[(pc + 1)..ret_pc]
                            .iter()
                            .any(|mid| instr_reads_slot(mid, p) || instr_writes_slot(mid, p)))
                {
                    return None;
                }
                return Some((pc, *tag, payload, Some(*tok)));
            }
            _ => return None,
        }
    }
    None
}

struct SelfTailPatch {
    call_pc: usize,
    ret_pc: usize,
    branch_rel: usize,
    then_rel: usize,
    else_rel: usize,
    jump_rel: usize,
    ret_multi_rel: usize,
}

/// Synthesizes a 2-register `ReturnMulti([disc, payload])` clone of `base`.
///
/// When `plan` includes `SelfTail` sites, `true_con` supplies the exact
/// `Constructor` for the fallback `MatchBranch` unpacker if `guard_globals`
/// misses during live-session rebinding.
#[expect(
    clippy::too_many_lines,
    reason = "single-pass synthesis of constructor return rewrites and self-tail fallback unpack"
)]
pub(super) fn synthesize_sum_sret_fn(
    base: &CompiledFunction,
    plan: &SumRetPlan,
    sret_code: usize,
    true_pat: Option<&Pat>,
) -> Option<CompiledFunction> {
    let has_self_tail = plan
        .sites
        .iter()
        .any(|s| matches!(s, SumRetSite::SelfTail { .. }));
    if has_self_tail && true_pat.is_none() {
        return None;
    }

    let mut next_slot = base.slots;
    let disc_slot = next_slot;
    next_slot += 1;
    let needs_pad = plan.shape.true_arity == 0 || plan.shape.false_arity == 0;
    let pad_slot = if needs_pad {
        let s = next_slot;
        next_slot += 1;
        Some(s)
    } else {
        None
    };

    let mut repls: Vec<Vec<(Instr, Option<MemorySpan>)>> = base
        .instructions
        .iter()
        .zip(&base.spans)
        .map(|(ins, &sp)| vec![(ins.clone(), sp)])
        .collect();
    let mut self_tail_patches: Vec<SelfTailPatch> = Vec::new();

    for site in &plan.sites {
        match site {
            SumRetSite::Ctor {
                ctor_pc,
                ret_pc,
                is_true,
                payload_slot,
                reuse_tok,
            } => {
                if let Some(tok) = reuse_tok {
                    repls[*ctor_pc] = vec![(Instr::Drop { src: *tok }, base.spans[*ctor_pc])];
                } else {
                    repls[*ctor_pc].clear();
                }
                let sp = base.spans[*ret_pc];
                if let Some(p) = payload_slot {
                    repls[*ret_pc] = vec![
                        (
                            Instr::Literal {
                                dst: disc_slot,
                                value: Immediate::Bool(*is_true),
                            },
                            sp,
                        ),
                        (
                            Instr::ReturnMulti {
                                values: vec![disc_slot, *p],
                            },
                            sp,
                        ),
                    ];
                } else {
                    let pad = pad_slot.expect("pad slot reserved for 0-arity arm");
                    repls[*ret_pc] = vec![
                        (
                            Instr::Literal {
                                dst: disc_slot,
                                value: Immediate::Bool(*is_true),
                            },
                            sp,
                        ),
                        (
                            Instr::Literal {
                                dst: pad,
                                value: Immediate::Unit,
                            },
                            sp,
                        ),
                        (
                            Instr::ReturnMulti {
                                values: vec![disc_slot, pad],
                            },
                            sp,
                        ),
                    ];
                }
            }
            SumRetSite::SelfTail {
                call_pc,
                ret_pc,
                ret_slot,
            } => {
                let Instr::TailCallDirect(op) = &base.instructions[*call_pc] else {
                    return None;
                };
                let wild_pat = Box::new(true_pat?.clone());
                let tmp_disc = next_slot;
                let tmp_pay = next_slot + 1;
                next_slot += 2;
                let new_op = Box::new(DirectCallOp {
                    dsts: vec![tmp_disc, tmp_pay],
                    code: sret_code,
                    args: op.args.clone(),
                    guard_globals: op.guard_globals.clone(),
                    hit_pc: 0,
                });
                repls[*call_pc] = vec![(Instr::TailCallDirect(new_op), base.spans[*call_pc])];

                let sp = base.spans[*ret_pc];
                let mut chunk = Vec::with_capacity(9);
                let branch_rel = chunk.len();
                chunk.push((
                    Instr::MatchBranch {
                        object: *ret_slot,
                        pattern: wild_pat,
                        then_pc: 0,
                        else_pc: 0,
                    },
                    sp,
                ));
                let then_rel = chunk.len();
                if plan.shape.true_arity == 1 {
                    chunk.push((
                        Instr::ProjectOwned {
                            dst: tmp_pay,
                            object: *ret_slot,
                            field: 0,
                        },
                        sp,
                    ));
                } else {
                    chunk.push((Instr::Drop { src: *ret_slot }, sp));
                    chunk.push((
                        Instr::Literal {
                            dst: tmp_pay,
                            value: Immediate::Unit,
                        },
                        sp,
                    ));
                }
                chunk.push((
                    Instr::Literal {
                        dst: tmp_disc,
                        value: Immediate::Bool(true),
                    },
                    sp,
                ));
                let jump_rel = chunk.len();
                chunk.push((Instr::Jump { target: 0 }, sp));

                let else_rel = chunk.len();
                if plan.shape.false_arity == 1 {
                    chunk.push((
                        Instr::ProjectOwned {
                            dst: tmp_pay,
                            object: *ret_slot,
                            field: 0,
                        },
                        sp,
                    ));
                } else {
                    chunk.push((Instr::Drop { src: *ret_slot }, sp));
                    chunk.push((
                        Instr::Literal {
                            dst: tmp_pay,
                            value: Immediate::Unit,
                        },
                        sp,
                    ));
                }
                chunk.push((
                    Instr::Literal {
                        dst: tmp_disc,
                        value: Immediate::Bool(false),
                    },
                    sp,
                ));
                let ret_multi_rel = chunk.len();
                chunk.push((
                    Instr::ReturnMulti {
                        values: vec![tmp_disc, tmp_pay],
                    },
                    sp,
                ));
                repls[*ret_pc] = chunk;
                self_tail_patches.push(SelfTailPatch {
                    call_pc: *call_pc,
                    ret_pc: *ret_pc,
                    branch_rel,
                    then_rel,
                    else_rel,
                    jump_rel,
                    ret_multi_rel,
                });
            }
        }
    }

    let mut starts = vec![0usize; base.instructions.len() + 1];
    let mut acc = 0usize;
    for (i, chunk) in repls.iter().enumerate() {
        starts[i] = acc;
        acc += chunk.len();
    }
    starts[base.instructions.len()] = acc;

    let (mut new_instrs, new_spans) = rewrite_with_pc_map(repls, &[]);
    for p in self_tail_patches {
        let base_ret = starts[p.ret_pc];
        let ret_multi_pc = base_ret + p.ret_multi_rel;
        if let Instr::TailCallDirect(op) = &mut new_instrs[starts[p.call_pc]] {
            op.hit_pc = ret_multi_pc;
        }
        if let Instr::MatchBranch {
            then_pc, else_pc, ..
        } = &mut new_instrs[base_ret + p.branch_rel]
        {
            *then_pc = base_ret + p.then_rel;
            *else_pc = base_ret + p.else_rel;
        }
        if let Instr::Jump { target } = &mut new_instrs[base_ret + p.jump_rel] {
            *target = ret_multi_pc;
        }
    }

    let block_len = compute_block_lengths(&new_instrs);
    Some(CompiledFunction {
        params: base.params.clone(),
        slots: next_slot,
        instructions: new_instrs,
        spans: new_spans,
        debug: base.debug.clone(),
        reserve: None,
        block_len,
    })
}
