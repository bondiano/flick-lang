//! Switchable closed pure scalar tail-resume elimination pass (`#2530`) over
//! [`TypedMemoryProgram`].

use std::collections::{BTreeMap, BTreeSet};
use std::mem;
#[cfg(not(target_arch = "wasm32"))]
use std::time::Instant;

use flick_ir::Lit;
use flick_ir::memory::{
    Block, CodeId, CodeIdentity, DebugFunctionKind, Exit, Function, Instruction, Local, MemorySpan,
    Name, Operation, TypedFunctionSig, TypedMemoryProgram, TypedParam, ValueRep,
};

use super::analyze::analyze;
use super::arm::{PureScalarArm, count_block_instructions};
use super::tail_resume_cleanup::{
    clear_code_site_metadata, collect_remaining_performs, count_program_instructions,
    extract_code_spans, max_local_in_func, next_free_code_id, prune_dead_dropped_closures,
    replace_code_spans,
};
use super::{RewriteMetrics, SuspensionReport, TailResumeCandidate, TailResumeConfig};

type SitePlan = BTreeMap<CodeId, BTreeMap<usize, (CodeId, bool)>>;
type HandlePlan = BTreeMap<(CodeId, usize), BTreeSet<(String, String)>>;

/// Runs conservative suspension analysis (`#2529`) and, when `config.enabled` is
/// `true`, rewrites proven closed pure scalar tail-resume sites (`#2530`) in place.
///
/// Always refreshes [`TypedMemoryProgram::suspension_sites`] so the returned IR
/// passes [`flick_ir::memory::validate_typed_memory_program`].
pub fn rewrite_tail_resumes(
    typed: &mut TypedMemoryProgram,
    config: &TailResumeConfig,
) -> (SuspensionReport, RewriteMetrics) {
    #[cfg(not(target_arch = "wasm32"))]
    let started = Instant::now();
    let original_instructions = count_program_instructions(&typed.program);
    let initial_report = analyze(typed, &config.analysis);

    if !config.enabled || initial_report.tail_resume_candidates.is_empty() {
        #[cfg(not(target_arch = "wasm32"))]
        let elapsed_micros = u64::try_from(started.elapsed().as_micros()).unwrap_or(u64::MAX);
        #[cfg(target_arch = "wasm32")]
        let elapsed_micros = 0;
        return (
            initial_report,
            RewriteMetrics {
                rewritten_performs: 0,
                eliminated_handles: 0,
                synthesized_helpers: 0,
                original_instructions,
                rewritten_instructions: original_instructions,
                elapsed_micros,
            },
        );
    }

    let growth_limit = original_instructions
        .saturating_mul(config.analysis.max_code_growth_ratio)
        .saturating_add(64);
    let (sites_by_code, touched_handles, synthesized_helpers) = synthesize_helpers(
        typed,
        &initial_report.tail_resume_candidates,
        original_instructions,
        growth_limit,
    );
    let rewritten_performs = apply_site_rewrites(typed, &sites_by_code);
    let eliminated_handles = simplify_covered_handles(typed, &touched_handles);

    let final_report = analyze(typed, &config.analysis);
    let rewritten_instructions = count_program_instructions(&typed.program);
    #[cfg(not(target_arch = "wasm32"))]
    let elapsed_micros = u64::try_from(started.elapsed().as_micros()).unwrap_or(u64::MAX);
    #[cfg(target_arch = "wasm32")]
    let elapsed_micros = 0;
    let metrics = RewriteMetrics {
        rewritten_performs,
        eliminated_handles,
        synthesized_helpers,
        original_instructions,
        rewritten_instructions,
        elapsed_micros,
    };
    (final_report, metrics)
}

fn synthesize_helpers(
    typed: &mut TypedMemoryProgram,
    candidates: &[TailResumeCandidate],
    original_instructions: usize,
    growth_limit: usize,
) -> (SitePlan, HandlePlan, usize) {
    let mut helper_by_arm: BTreeMap<(CodeId, usize, String, String), CodeId> = BTreeMap::new();
    let mut next_code = next_free_code_id(&typed.program);
    let mut current_instructions = original_instructions;
    let mut synthesized_helpers = 0usize;
    let mut sites_by_code: SitePlan = BTreeMap::new();
    let mut touched_handles: HandlePlan = BTreeMap::new();

    for cand in candidates {
        let arm_key = (
            cand.handle_code,
            cand.handle_site,
            cand.arm.effect.clone(),
            cand.arm.op.clone(),
        );
        let helper_code = if let Some(&existing) = helper_by_arm.get(&arm_key) {
            existing
        } else {
            let added = count_block_instructions(&cand.arm.body);
            if current_instructions.saturating_add(added) > growth_limit {
                continue;
            }
            let new_code = next_code;
            next_code = next_code.saturating_add(1);
            install_pure_helper(typed, new_code, cand);
            helper_by_arm.insert(arm_key, new_code);
            current_instructions = current_instructions.saturating_add(added);
            synthesized_helpers += 1;
            new_code
        };
        sites_by_code
            .entry(cand.site_code)
            .or_default()
            .insert(cand.site_index, (helper_code, cand.via_wrapper_apply));
        touched_handles
            .entry((cand.handle_code, cand.handle_site))
            .or_default()
            .insert((cand.arm.effect.clone(), cand.arm.op.clone()));
    }
    (sites_by_code, touched_handles, synthesized_helpers)
}

fn apply_site_rewrites(typed: &mut TypedMemoryProgram, sites_by_code: &SitePlan) -> usize {
    let mut rewritten_performs = 0usize;
    for (code, site_map) in sites_by_code {
        let old_spans = extract_code_spans(&typed.program.op_spans, *code);
        let Some(func) = typed.program.functions.get_mut(code) else {
            continue;
        };
        let mut cursor = 0usize;
        let mut new_spans = BTreeMap::new();
        let mut out_cursor = 0usize;
        rewritten_performs += rewrite_block_performs(
            &mut func.body,
            site_map,
            &old_spans,
            &mut cursor,
            &mut out_cursor,
            &mut new_spans,
        );
        prune_dead_dropped_closures(&mut func.body);
        replace_code_spans(&mut typed.program.op_spans, *code, new_spans);
        clear_code_site_metadata(&mut typed.ownership_evidence, *code);
        clear_code_site_metadata(&mut typed.program.op_evidence, *code);
    }
    rewritten_performs
}

fn simplify_covered_handles(typed: &mut TypedMemoryProgram, touched_handles: &HandlePlan) -> usize {
    let remaining_performs = collect_remaining_performs(&typed.program);
    let mut eliminated_handles = 0usize;
    for ((handle_code, handle_site), rewritten_ops) in touched_handles {
        let Some(func) = typed.program.functions.get_mut(handle_code) else {
            continue;
        };
        let mut next_local = max_local_in_func(func).saturating_add(1);
        let mut cursor = 0usize;
        if try_simplify_handle_block(
            &mut func.body,
            *handle_site,
            rewritten_ops,
            &remaining_performs,
            &mut next_local,
            &mut cursor,
        ) {
            eliminated_handles += 1;
            clear_code_site_metadata(&mut typed.ownership_evidence, *handle_code);
            clear_code_site_metadata(&mut typed.program.op_evidence, *handle_code);
            clear_code_site_metadata(&mut typed.program.op_spans, *handle_code);
        }
    }
    eliminated_handles
}

fn install_pure_helper(
    typed: &mut TypedMemoryProgram,
    new_code: CodeId,
    cand: &TailResumeCandidate,
) {
    let arm: &PureScalarArm = &cand.arm;
    let func = Function {
        params: arm.body_params.clone(),
        body: arm.body.clone(),
    };
    typed.program.functions.insert(new_code, func);

    let params = arm
        .body_params
        .iter()
        .enumerate()
        .map(|(i, &local)| TypedParam {
            local,
            name: Some(format!("arg{i}")),
            ty: None,
            rep: ValueRep::Cell,
        })
        .collect();
    typed.signatures.insert(
        new_code,
        TypedFunctionSig {
            params,
            result: None,
            result_rep: ValueRep::Cell,
        },
    );
    let owner = typed.code_identities.get(&cand.handle_code).map_or_else(
        || Name::new(&arm.effect, &arm.op),
        |id| {
            Name::new(
                &id.owner.module,
                &format!("{}.{}.tail_resume", id.owner.name, arm.op),
            )
        },
    );
    typed.code_identities.insert(
        new_code,
        CodeIdentity {
            owner,
            kind: DebugFunctionKind::Helper,
            ordinal: new_code,
            span: typed
                .program
                .op_spans
                .get(&(cand.site_code, cand.site_index))
                .copied(),
        },
    );
}

fn rewrite_block_performs(
    block: &mut Block,
    site_map: &BTreeMap<usize, (CodeId, bool)>,
    old_spans: &BTreeMap<usize, MemorySpan>,
    in_cursor: &mut usize,
    out_cursor: &mut usize,
    new_spans: &mut BTreeMap<usize, MemorySpan>,
) -> usize {
    let mut rewritten = 0usize;
    let old_instrs = mem::take(&mut block.instructions);
    let mut new_instrs = Vec::with_capacity(old_instrs.len() + 2);

    for instr in old_instrs {
        let orig_idx = *in_cursor;
        *in_cursor += 1;

        if let Some(&(helper_code, via_wrapper_apply)) = site_map.get(&orig_idx) {
            match instr {
                Instruction::Let {
                    binding,
                    value: Operation::Perform { args, .. },
                } if !via_wrapper_apply && args.len() == 1 => {
                    if let Some(&sp) = old_spans.get(&orig_idx) {
                        new_spans.insert(*out_cursor, sp);
                    }
                    new_instrs.push(Instruction::Let {
                        binding,
                        value: Operation::Call {
                            code: helper_code,
                            args,
                        },
                    });
                    *out_cursor += 1;
                    rewritten += 1;
                    continue;
                }
                Instruction::Let {
                    binding,
                    value: Operation::Apply { function, argument },
                } if via_wrapper_apply => {
                    new_instrs.push(Instruction::Drop(function));
                    *out_cursor += 1;
                    if let Some(&sp) = old_spans.get(&orig_idx) {
                        new_spans.insert(*out_cursor, sp);
                    }
                    new_instrs.push(Instruction::Let {
                        binding,
                        value: Operation::Call {
                            code: helper_code,
                            args: vec![argument],
                        },
                    });
                    *out_cursor += 1;
                    rewritten += 1;
                    continue;
                }
                other => {
                    if let Some(&sp) = old_spans.get(&orig_idx) {
                        new_spans.insert(*out_cursor, sp);
                    }
                    new_instrs.push(other);
                    *out_cursor += 1;
                    continue;
                }
            }
        }

        if let Some(&sp) = old_spans.get(&orig_idx) {
            new_spans.insert(*out_cursor, sp);
        }
        new_instrs.push(instr);
        *out_cursor += 1;
    }

    block.instructions = new_instrs;
    if let Exit::Branch { then_, else_, .. } = &mut block.exit {
        rewritten +=
            rewrite_block_performs(then_, site_map, old_spans, in_cursor, out_cursor, new_spans);
        rewritten +=
            rewrite_block_performs(else_, site_map, old_spans, in_cursor, out_cursor, new_spans);
    }
    rewritten
}

fn try_simplify_handle_block(
    block: &mut Block,
    target_site: usize,
    rewritten_ops: &BTreeSet<(String, String)>,
    remaining_performs: &BTreeSet<(String, String)>,
    next_local: &mut Local,
    cursor: &mut usize,
) -> bool {
    let old_instrs = mem::take(&mut block.instructions);
    let mut new_instrs = Vec::with_capacity(old_instrs.len() + 2);
    let mut simplified = false;

    for instr in old_instrs {
        let cur = *cursor;
        *cursor += 1;
        if cur == target_site
            && let Instruction::Let {
                binding,
                value:
                    Operation::Handle {
                        body,
                        effects,
                        ret: None,
                        errors: None,
                    },
            } = &instr
        {
            let all_covered_eliminated = effects.iter().all(|eff| {
                eff.operations.iter().all(|op| {
                    let key = (eff.effect.clone(), op.name.clone());
                    rewritten_ops.contains(&key) && !remaining_performs.contains(&key)
                })
            });
            if all_covered_eliminated {
                for eff in effects {
                    for op in &eff.operations {
                        new_instrs.push(Instruction::Drop(op.function));
                    }
                }
                let unit_local = *next_local;
                *next_local = next_local.saturating_add(1);
                new_instrs.push(Instruction::Let {
                    binding: unit_local,
                    value: Operation::Literal(Lit::Unit),
                });
                new_instrs.push(Instruction::Let {
                    binding: *binding,
                    value: Operation::Apply {
                        function: *body,
                        argument: unit_local,
                    },
                });
                simplified = true;
                continue;
            }
        }
        new_instrs.push(instr);
    }
    block.instructions = new_instrs;

    if let Exit::Branch { then_, else_, .. } = &mut block.exit {
        if try_simplify_handle_block(
            then_,
            target_site,
            rewritten_ops,
            remaining_performs,
            next_local,
            cursor,
        ) {
            simplified = true;
        }
        if try_simplify_handle_block(
            else_,
            target_site,
            rewritten_ops,
            remaining_performs,
            next_local,
            cursor,
        ) {
            simplified = true;
        }
    }
    simplified
}
