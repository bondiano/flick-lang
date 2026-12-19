//! Valhalla-style scalarized aggregate calling convention for `#1819`:
//! passes small statically known tuples, records, and constructors directly in
//! registers across known `CallDirect`/`TailCallDirect` boundaries without
//! allocating the intermediate heap aggregate, then delegates multi-register
//! return scalarization (`ReturnMulti`) to [`super::opt_scalarize_ret`].

use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::memory::{CodeId, MemorySpan};

use super::block_table::compute_block_lengths;
use super::opcode::{CompiledFunction, DirectCallOp, Instr, MAX_TAIL_ARGS, Prepared};
use super::opt_direct_body::is_hoistable_arg_instr;
use super::opt_pc::{collect_jump_targets, compute_fallback_pcs, rewrite_with_pc_map};
use super::opt_scalarize_match::{match_con_unpack, reuse_token_is_eliminable};
use super::opt_scalarize_ret::optimize_scalarized_returns;
use super::opt_scalarize_synth::synthesize_scalar_arg_fn;
use super::opt_slots::{entry_block_end, instr_reads_slot, instr_writes_slot};
use super::opt_synth::{MAX_SCALARIZED_FUNCTIONS, can_synth, register_synth_function};

/// Maximum fields in a scalarized aggregate parameter or return value.
pub(super) const MAX_SCALAR_AGG_FIELDS: usize = 4;
const DET_SCALAR_CODE_BASE: CodeId = 0xC000_0000;

/// Callee-side access profile for one parameter slot.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum ParamAccess {
    /// Only unpacked via `Project`/`ProjectOwned`/`Drop` in the entry block.
    Tagged { max_field: usize },
    /// Only unpacked via `Match(Pat::Con)` at PC 0 followed by `Project`/`ProjectOwned`.
    MatchCon { tag_id: usize, arity: usize },
    /// Only unpacked via `Field`/`FieldSlot`/`Drop` in the entry block.
    Record { labels: BTreeSet<String> },
}

/// Caller-requested scalarization layout for one parameter position.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum ParamPlan {
    Keep,
    Tagged { arity: usize },
    MatchCon { tag_id: usize, arity: usize },
    Record { labels: Vec<String> },
}

type PlanKey = (usize, Vec<ParamPlan>);

/// Runs argument scalarization followed by return scalarization on `prepared`.
pub(super) fn optimize_scalarized_calls(prepared: &mut Prepared, session_mode: bool) {
    let mut next_ir: CodeId = prepared
        .ir_codes
        .iter()
        .copied()
        .max()
        .unwrap_or(0)
        .saturating_add(1)
        .max(DET_SCALAR_CODE_BASE);
    let mut created = 0usize;

    optimize_scalarized_args(prepared, session_mode, &mut next_ir, &mut created);
    optimize_scalarized_returns(prepared, session_mode, &mut next_ir, &mut created);
}

fn optimize_scalarized_args(
    prepared: &mut Prepared,
    session_mode: bool,
    next_ir: &mut CodeId,
    created: &mut usize,
) {
    // 1. Collect direct-call targets and analyze which parameters each target
    //    destructures cleanly in its straight-line entry block.
    let mut direct_targets = BTreeSet::new();
    for func in &prepared.functions {
        for instr in &func.instructions {
            if let Instr::CallDirect(op) | Instr::TailCallDirect(op) = instr {
                direct_targets.insert(op.code);
            }
        }
    }
    let mut callee_access: BTreeMap<usize, BTreeMap<usize, ParamAccess>> = BTreeMap::new();
    for code in direct_targets {
        let access = analyze_callee_params(prepared, &prepared.functions[code]);
        if !access.is_empty() {
            callee_access.insert(code, access);
        }
    }
    if callee_access.is_empty() {
        return;
    }

    // 2. Discover concrete `(callee_code, Vec<ParamPlan>)` plans actually
    //    observed at call sites (ensuring zero dead synthesized functions).
    let mut used_plans: BTreeSet<PlanKey> = BTreeSet::new();
    for func in &prepared.functions {
        scan_arg_plans(func, &callee_access, &mut used_plans);
    }
    if used_plans.is_empty() {
        return;
    }

    // 3. Synthesize one scalarized-arg entry point per observed plan.
    let mut plan_codes: BTreeMap<PlanKey, usize> = BTreeMap::new();
    for key in used_plans {
        if *created >= MAX_SCALARIZED_FUNCTIONS || !can_synth(prepared, 1) {
            break;
        }
        let (base_code, ref plan) = key;
        let Some(synth_fn) =
            synthesize_scalar_arg_fn(prepared, &prepared.functions[base_code], plan)
        else {
            continue;
        };
        let new_code =
            register_synth_function(prepared, synth_fn, base_code, session_mode, next_ir);
        plan_codes.insert(key, new_code);
        *created += 1;
    }
    if plan_codes.is_empty() {
        return;
    }

    // 4. Rewrite matching `CallDirect`/`TailCallDirect` sites across ALL
    //    functions (including newly synthesized `f_sarg` functions so recursive
    //    tuple/record loops rewrite their own self-calls too!).
    for func_idx in 0..prepared.functions.len() {
        rewrite_arg_sites_in_function(prepared, func_idx, &callee_access, &plan_codes);
    }
}

/// Analyzes each parameter of `func` to see if it is unpacked exclusively via
/// tagged projections OR record field reads in the straight-line entry block
/// and dies before leaving the entry block.
fn analyze_callee_params(
    prepared: &Prepared,
    func: &CompiledFunction,
) -> BTreeMap<usize, ParamAccess> {
    let mut out = BTreeMap::new();
    let entry_end = entry_block_end(&func.instructions);
    let jump_targets = collect_jump_targets(&func.instructions);
    let fallback_pcs = compute_fallback_pcs(&func.instructions);
    for (p_idx, &p_slot) in func.params.iter().enumerate() {
        if let Some(access) = analyze_one_param(func, p_slot, entry_end) {
            out.insert(p_idx, access);
        } else if let Some(mu) =
            match_con_unpack(prepared, func, 0, p_slot, &jump_targets, &fallback_pcs)
        {
            out.insert(
                p_idx,
                ParamAccess::MatchCon {
                    tag_id: mu.tag_id,
                    arity: mu.arity,
                },
            );
        }
    }
    out
}

fn analyze_one_param(
    func: &CompiledFunction,
    p_slot: usize,
    entry_end: usize,
) -> Option<ParamAccess> {
    if func.instructions[entry_end..]
        .iter()
        .any(|ins| instr_reads_slot(ins, p_slot) || instr_writes_slot(ins, p_slot))
    {
        return None;
    }

    let mut is_tagged = false;
    let mut is_record = false;
    let mut max_field = 0usize;
    let mut labels = BTreeSet::new();
    let mut read_count = 0usize;
    let mut died = false;

    for ins in &func.instructions[..entry_end] {
        if !instr_reads_slot(ins, p_slot) && !instr_writes_slot(ins, p_slot) {
            continue;
        }
        if died {
            return None;
        }
        match ins {
            Instr::Project { dst, object, field }
                if *object == p_slot && *dst != p_slot && *field < MAX_SCALAR_AGG_FIELDS =>
            {
                is_tagged = true;
                max_field = max_field.max(*field);
                read_count += 1;
            }
            Instr::ProjectOwned { dst, object, field }
                if *object == p_slot && *dst != p_slot && *field < MAX_SCALAR_AGG_FIELDS =>
            {
                is_tagged = true;
                max_field = max_field.max(*field);
                read_count += 1;
                died = true;
            }
            Instr::Field {
                dst, object, field, ..
            }
            | Instr::FieldSlot {
                dst, object, field, ..
            } if *object == p_slot && *dst != p_slot => {
                is_record = true;
                labels.insert(field.clone());
                read_count += 1;
            }
            Instr::Drop { src } if *src == p_slot => {
                died = true;
            }
            Instr::DropReuse { dst: tok, object }
                if *object == p_slot && *tok != p_slot && reuse_token_is_eliminable(func, *tok) =>
            {
                died = true;
            }
            _ => return None,
        }
    }

    if !died || read_count == 0 || (is_tagged && is_record) {
        return None;
    }
    if is_tagged {
        Some(ParamAccess::Tagged { max_field })
    } else if is_record && labels.len() <= MAX_SCALAR_AGG_FIELDS {
        Some(ParamAccess::Record { labels })
    } else {
        None
    }
}

struct MatchedArgSite {
    call_pc: usize,
    ctor_pcs: Vec<usize>,
    plan: Vec<ParamPlan>,
    flat_args: Vec<usize>,
}

fn scan_arg_plans(
    func: &CompiledFunction,
    callee_access: &BTreeMap<usize, BTreeMap<usize, ParamAccess>>,
    used_plans: &mut BTreeSet<PlanKey>,
) {
    let jump_targets = collect_jump_targets(&func.instructions);
    let fallback_pcs = compute_fallback_pcs(&func.instructions);
    for (pc, instr) in func.instructions.iter().enumerate() {
        if fallback_pcs[pc] {
            continue;
        }
        let (Instr::CallDirect(op) | Instr::TailCallDirect(op)) = instr else {
            continue;
        };
        let Some(access) = callee_access.get(&op.code) else {
            continue;
        };
        if let Some(site) = match_arg_site(
            &func.instructions,
            pc,
            op,
            access,
            &jump_targets,
            &fallback_pcs,
        ) {
            used_plans.insert((op.code, site.plan));
        }
    }
}

/// Attempts to match aggregate constructor instructions (`Construct`/`Record`)
/// immediately preceding `call_pc` whose outputs feed scalarizable parameters
/// of `op`.
fn match_arg_site(
    instrs: &[Instr],
    call_pc: usize,
    op: &DirectCallOp,
    access: &BTreeMap<usize, ParamAccess>,
    jump_targets: &BTreeSet<usize>,
    fallback_pcs: &[bool],
) -> Option<MatchedArgSite> {
    let mut plan = Vec::with_capacity(op.args.len());
    let mut flat_args = Vec::new();
    let mut ctor_pcs = Vec::new();
    let mut used_slots = BTreeSet::new();
    let mut any_split = false;

    for (p_idx, &arg_slot) in op.args.iter().enumerate() {
        if let Some(param_acc) = access.get(&p_idx)
            && let Some((ctor_pc, sub_plan, fields)) = find_preceding_agg_ctor(
                instrs,
                call_pc,
                arg_slot,
                param_acc,
                &op.args,
                jump_targets,
                fallback_pcs,
            )
            && flat_args.len() + fields.len() + (op.args.len() - p_idx - 1) <= MAX_TAIL_ARGS
            && fields.iter().all(|s| !used_slots.contains(s))
        {
            let mut local_uniq = BTreeSet::new();
            if fields.iter().all(|&s| local_uniq.insert(s)) && !ctor_pcs.contains(&ctor_pc) {
                for &s in &fields {
                    used_slots.insert(s);
                }
                ctor_pcs.push(ctor_pc);
                plan.push(sub_plan);
                flat_args.extend(fields);
                any_split = true;
                continue;
            }
        }
        if !used_slots.insert(arg_slot) {
            return None;
        }
        plan.push(ParamPlan::Keep);
        flat_args.push(arg_slot);
    }

    if !any_split || flat_args.len() > MAX_TAIL_ARGS {
        return None;
    }

    // Preserve original relative order of moved constructors inside fallback,
    // and ensure no earlier moved constructor collides with a later one's fields.
    ctor_pcs.sort_unstable();
    let moved_set: BTreeSet<usize> = ctor_pcs.iter().copied().collect();
    for &c_pc in &ctor_pcs {
        for (mid_pc, mid_ins) in instrs.iter().enumerate().take(call_pc).skip(c_pc + 1) {
            if moved_set.contains(&mid_pc) {
                continue;
            }
            if !is_hoistable_arg_instr(mid_ins) {
                return None;
            }
        }
    }

    Some(MatchedArgSite {
        call_pc,
        ctor_pcs,
        plan,
        flat_args,
    })
}

/// Scans backwards from `call_pc` within the same straight-line block for a
/// `Construct` or `Record` producing `arg_slot` matching `param_acc`.
fn find_preceding_agg_ctor(
    instrs: &[Instr],
    call_pc: usize,
    arg_slot: usize,
    param_acc: &ParamAccess,
    all_call_args: &[usize],
    jump_targets: &BTreeSet<usize>,
    fallback_pcs: &[bool],
) -> Option<(usize, ParamPlan, Vec<usize>)> {
    let mut pc = call_pc;
    while pc > 0 {
        if jump_targets.contains(&pc) {
            return None;
        }
        pc -= 1;
        if fallback_pcs[pc] {
            return None;
        }
        let ins = &instrs[pc];
        let touches_arg = instr_reads_slot(ins, arg_slot) || instr_writes_slot(ins, arg_slot);
        if touches_arg {
            let (sub_plan, fields) = match (ins, param_acc) {
                (
                    Instr::Construct {
                        dst, fields, dicts, ..
                    },
                    ParamAccess::Tagged { max_field },
                ) if *dst == arg_slot
                    && dicts.is_empty()
                    && !fields.is_empty()
                    && fields.len() <= MAX_SCALAR_AGG_FIELDS
                    && *max_field < fields.len() =>
                {
                    (
                        ParamPlan::Tagged {
                            arity: fields.len(),
                        },
                        fields.clone(),
                    )
                }
                (
                    Instr::Construct {
                        dst,
                        tag,
                        fields,
                        dicts,
                        ..
                    },
                    ParamAccess::MatchCon { tag_id, arity },
                ) if *dst == arg_slot
                    && *tag == *tag_id
                    && dicts.is_empty()
                    && fields.len() == *arity =>
                {
                    (
                        ParamPlan::MatchCon {
                            tag_id: *tag_id,
                            arity: *arity,
                        },
                        fields.clone(),
                    )
                }
                (Instr::Record { dst, fields, .. }, ParamAccess::Record { labels })
                    if *dst == arg_slot
                        && !fields.is_empty()
                        && fields.len() <= MAX_SCALAR_AGG_FIELDS
                        && labels
                            .iter()
                            .all(|need| fields.iter().any(|(k, _)| k == need)) =>
                {
                    let mut rec_labels = Vec::with_capacity(fields.len());
                    let mut rec_slots = Vec::with_capacity(fields.len());
                    for (k, s) in fields {
                        rec_labels.push(k.clone());
                        rec_slots.push(*s);
                    }
                    (ParamPlan::Record { labels: rec_labels }, rec_slots)
                }
                _ => return None,
            };

            // Verify none of the field slots are touched between `pc` and `call_pc`
            // and none alias another argument of `call_pc`.
            for &f_slot in &fields {
                if all_call_args.contains(&f_slot) {
                    return None;
                }
                for mid in &instrs[(pc + 1)..call_pc] {
                    if instr_reads_slot(mid, f_slot) || instr_writes_slot(mid, f_slot) {
                        return None;
                    }
                }
            }
            return Some((pc, sub_plan, fields));
        }
        if !is_hoistable_arg_instr(ins) {
            return None;
        }
    }
    None
}

fn rewrite_arg_sites_in_function(
    prepared: &mut Prepared,
    func_idx: usize,
    callee_access: &BTreeMap<usize, BTreeMap<usize, ParamAccess>>,
    plan_codes: &BTreeMap<PlanKey, usize>,
) {
    let func = &prepared.functions[func_idx];
    let len = func.instructions.len();
    let jump_targets = collect_jump_targets(&func.instructions);
    let fallback_pcs = compute_fallback_pcs(&func.instructions);

    let mut sites: Vec<(MatchedArgSite, usize)> = Vec::new();
    let mut claimed_ctors = BTreeSet::new();
    for (pc, instr) in func.instructions.iter().enumerate() {
        if fallback_pcs[pc] {
            continue;
        }
        let (Instr::CallDirect(op) | Instr::TailCallDirect(op)) = instr else {
            continue;
        };
        let Some(access) = callee_access.get(&op.code) else {
            continue;
        };
        let Some(site) = match_arg_site(
            &func.instructions,
            pc,
            op,
            access,
            &jump_targets,
            &fallback_pcs,
        ) else {
            continue;
        };
        let Some(&new_code) = plan_codes.get(&(op.code, site.plan.clone())) else {
            continue;
        };
        if site.ctor_pcs.iter().any(|c| claimed_ctors.contains(c)) {
            continue;
        }
        claimed_ctors.extend(site.ctor_pcs.iter().copied());
        sites.push((site, new_code));
    }

    if sites.is_empty() {
        return;
    }

    let mut repls: Vec<Vec<(Instr, Option<MemorySpan>)>> = func
        .instructions
        .iter()
        .zip(&func.spans)
        .map(|(ins, &sp)| vec![(ins.clone(), sp)])
        .collect();

    for (site, new_code) in sites {
        let mut fb_ctors = Vec::with_capacity(site.ctor_pcs.len());
        for &c_pc in &site.ctor_pcs {
            fb_ctors.push((func.instructions[c_pc].clone(), func.spans[c_pc]));
            repls[c_pc].clear();
        }
        let (is_tail, old_op) = match &func.instructions[site.call_pc] {
            Instr::CallDirect(op) => (false, op.as_ref()),
            Instr::TailCallDirect(op) => (true, op.as_ref()),
            _ => unreachable!("matched direct call"),
        };
        let new_op = Box::new(DirectCallOp {
            dsts: old_op.dsts.clone(),
            code: new_code,
            args: site.flat_args,
            guard_globals: old_op.guard_globals.clone(),
            hit_pc: old_op.hit_pc,
        });
        let new_call = if is_tail {
            Instr::TailCallDirect(new_op)
        } else {
            Instr::CallDirect(new_op)
        };
        let mut chunk = Vec::with_capacity(1 + fb_ctors.len());
        chunk.push((new_call, func.spans[site.call_pc]));
        // Fallback: reconstruct the original aggregate(s) right before the
        // existing curried fallback instructions at `call_pc + 1 .. hit_pc`.
        chunk.extend(fb_ctors);
        repls[site.call_pc] = chunk;
    }

    let _ = len;
    let (new_instrs, new_spans) = rewrite_with_pc_map(repls, &[]);
    let block_len = compute_block_lengths(&new_instrs);
    let func_mut = &mut prepared.functions[func_idx];
    func_mut.instructions = new_instrs;
    func_mut.spans = new_spans;
    func_mut.block_len = block_len;
}
