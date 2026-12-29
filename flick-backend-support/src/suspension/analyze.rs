//! Conservative fixed-point suspension analysis entrypoints (`#2529`) and
//! per-site classification over [`TypedMemoryProgram`].

use std::collections::{BTreeMap, BTreeSet, VecDeque};
#[cfg(not(target_arch = "wasm32"))]
use std::time::Instant;

use flick_ir::memory::{
    CodeId, Instruction, Intrinsic, Local, Operation, SuspensionClass, SuspensionFact,
    TypedMemoryProgram,
};

use super::graph::{
    ActiveArm, HandlerEnv, collect_cleanup_fns, init_summaries, iterate_summaries_fixed_point,
    propagate_handler_envs,
};
use super::liveness::{
    PerformWrapper, PreorderSite, collect_all_direct_callees, collect_known_closures,
    collect_preorder_sites, compute_preorder_liveness, detect_perform_wrappers,
    fingerprint_function,
};
use super::{
    DecisionReason, FunctionSummary, IncrementalCache, SiteDecision, SuspensionConfig,
    SuspensionReport, TailResumeCandidate,
};

/// Runs cold conservative suspension analysis over `typed`, updating
/// `typed.suspension_sites` and returning the full decision report.
pub fn analyze(typed: &mut TypedMemoryProgram, config: &SuspensionConfig) -> SuspensionReport {
    #[cfg(not(target_arch = "wasm32"))]
    let started = Instant::now();
    let report = run_analysis(typed, config, BTreeSet::new(), None);
    #[cfg(not(target_arch = "wasm32"))]
    let elapsed_micros = u64::try_from(started.elapsed().as_micros()).unwrap_or(u64::MAX);
    #[cfg(target_arch = "wasm32")]
    let elapsed_micros = 0;
    SuspensionReport {
        elapsed_micros,
        ..report
    }
}

/// Runs incremental suspension analysis, invalidating only functions whose
/// fingerprint changed plus their transitive reverse-call-graph dependents.
///
/// Produces the exact same summaries, site decisions, and `typed.suspension_sites`
/// as a cold [`analyze`] call while reporting the invalidated `CodeId` set.
pub fn analyze_incremental(
    typed: &mut TypedMemoryProgram,
    cache: &mut IncrementalCache,
    config: &SuspensionConfig,
) -> SuspensionReport {
    #[cfg(not(target_arch = "wasm32"))]
    let started = Instant::now();
    let new_hashes: BTreeMap<CodeId, u64> = typed
        .program
        .functions
        .iter()
        .map(|(&code, func)| (code, fingerprint_function(func)))
        .collect();

    let mut seeds = BTreeSet::new();
    for (&code, &hash) in &new_hashes {
        if cache.hashes.get(&code) != Some(&hash) {
            seeds.insert(code);
        }
    }
    for &old_code in cache.hashes.keys() {
        if !new_hashes.contains_key(&old_code) {
            seeds.insert(old_code);
        }
    }

    let new_callees = collect_all_direct_callees(&typed.program);
    let mut reverse_edges = cache.callers_of.clone();
    for (&caller, callees) in &new_callees {
        for &callee in callees {
            reverse_edges.entry(callee).or_default().insert(caller);
        }
    }
    let mut invalidated = BTreeSet::new();
    let mut queue: VecDeque<CodeId> = seeds.into_iter().collect();
    while let Some(code) = queue.pop_front() {
        if !invalidated.insert(code) {
            continue;
        }
        if let Some(callers) = reverse_edges.get(&code) {
            for &caller in callers {
                if !invalidated.contains(&caller) {
                    queue.push_back(caller);
                }
            }
        }
    }

    let mut report = run_analysis(typed, config, invalidated, Some(&new_hashes));

    let mut fresh_callers: BTreeMap<CodeId, BTreeSet<CodeId>> = BTreeMap::new();
    for (&caller, summary) in &report.summaries {
        for &callee in &summary.direct_callees {
            fresh_callers.entry(callee).or_default().insert(caller);
        }
    }
    cache.hashes = new_hashes;
    cache.callers_of = fresh_callers;
    cache.last_summaries = report.summaries.clone();
    #[cfg(not(target_arch = "wasm32"))]
    {
        report.elapsed_micros = u64::try_from(started.elapsed().as_micros()).unwrap_or(u64::MAX);
    }
    #[cfg(target_arch = "wasm32")]
    {
        report.elapsed_micros = 0;
    }
    report
}

fn run_analysis(
    typed: &mut TypedMemoryProgram,
    config: &SuspensionConfig,
    invalidated_codes: BTreeSet<CodeId>,
    hashes: Option<&BTreeMap<CodeId, u64>>,
) -> SuspensionReport {
    let program = &typed.program;
    let perform_wrappers = detect_perform_wrappers(program);
    let cleanup_fns = collect_cleanup_fns(program);
    let closures_by_fn: BTreeMap<CodeId, BTreeMap<Local, (CodeId, Vec<Local>)>> = program
        .functions
        .iter()
        .map(|(&code, func)| (code, collect_known_closures(&func.body)))
        .collect();
    let sites_by_fn: BTreeMap<CodeId, Vec<PreorderSite<'_>>> = program
        .functions
        .iter()
        .map(|(&code, func)| (code, collect_preorder_sites(&func.body)))
        .collect();
    let live_by_fn: BTreeMap<CodeId, Vec<Vec<Local>>> = program
        .functions
        .iter()
        .map(|(&code, func)| (code, compute_preorder_liveness(func)))
        .collect();

    let handler_envs = propagate_handler_envs(
        program,
        &closures_by_fn,
        &sites_by_fn,
        &perform_wrappers,
        &cleanup_fns,
        config,
    );
    let mut summaries = init_summaries(
        program,
        &closures_by_fn,
        &perform_wrappers,
        &handler_envs,
        &cleanup_fns,
        hashes,
    );
    iterate_summaries_fixed_point(program, &closures_by_fn, &perform_wrappers, &mut summaries);

    let mut decisions = BTreeMap::new();
    let mut candidates = Vec::new();
    typed.suspension_sites.clear();

    for (&code, sites) in &sites_by_fn {
        let closures = &closures_by_fn[&code];
        let live = &live_by_fn[&code];
        let env = handler_envs.get(&code);
        for site in sites {
            let Instruction::Let { value, .. } = site.instr else {
                continue;
            };
            let Some((class, reason, maybe_cand)) = classify_operation(
                code,
                site,
                value,
                closures,
                &perform_wrappers,
                env,
                &summaries,
            ) else {
                continue;
            };
            if let Some(cand) = maybe_cand
                && candidates.len() < config.max_specialization_sites
            {
                candidates.push(cand);
            }
            let needs_live = matches!(
                class,
                SuspensionClass::MaySuspend | SuspensionClass::Unknown
            );
            let live_locals = if needs_live {
                live.get(site.index).cloned().unwrap_or_default()
            } else {
                Vec::new()
            };
            let unwind_targets = site.unwind_targets.clone();
            typed.suspension_sites.insert(
                (code, site.index),
                SuspensionFact {
                    class: class.clone(),
                    live_locals: live_locals.clone(),
                    unwind_targets: unwind_targets.clone(),
                },
            );
            decisions.insert(
                (code, site.index),
                SiteDecision {
                    code,
                    site: site.index,
                    class,
                    reason,
                    live_locals,
                    unwind_targets,
                },
            );
        }
    }

    SuspensionReport {
        summaries,
        decisions,
        tail_resume_candidates: candidates,
        invalidated_codes,
        elapsed_micros: 0,
    }
}

fn classify_operation(
    code: CodeId,
    site: &PreorderSite<'_>,
    value: &Operation,
    closures: &BTreeMap<Local, (CodeId, Vec<Local>)>,
    perform_wrappers: &BTreeMap<CodeId, PerformWrapper>,
    env: Option<&HandlerEnv>,
    summaries: &BTreeMap<CodeId, FunctionSummary>,
) -> Option<(SuspensionClass, DecisionReason, Option<TailResumeCandidate>)> {
    match value {
        Operation::Perform {
            effect,
            op,
            dicts,
            args,
        } => Some(classify_perform_site(
            code,
            site,
            effect,
            op,
            dicts.is_empty() && args.len() == 1,
            false,
            env,
        )),
        Operation::Apply { function, .. } => {
            if let Some(&(callee, ref caps)) = closures.get(function) {
                if let Some(wrapper) = perform_wrappers.get(&callee)
                    && caps.is_empty()
                {
                    return Some(classify_perform_site(
                        code,
                        site,
                        &wrapper.effect,
                        &wrapper.op,
                        true,
                        true,
                        env,
                    ));
                }
                return Some(classify_direct_callee(callee, summaries));
            }
            Some((
                SuspensionClass::Unknown,
                DecisionReason::UnknownHigherOrderApply,
                None,
            ))
        }
        Operation::Call { code: callee, .. }
        | Operation::Loop { code: callee, .. }
        | Operation::FunctionBoundary { code: callee, .. }
        | Operation::Within { code: callee, .. }
        | Operation::WithOwnerEvidence { code: callee, .. }
        | Operation::GenerateStrict { code: callee, .. } => {
            Some(classify_direct_callee(*callee, summaries))
        }
        Operation::Await(_) | Operation::Yield(_) => Some((
            SuspensionClass::MaySuspend,
            DecisionReason::AsyncSuspensionPoint,
            None,
        )),
        Operation::ForeignCall { .. } => Some((
            SuspensionClass::Unknown,
            DecisionReason::UnknownHostCallback,
            None,
        )),
        Operation::Intrinsic { kind, .. } => match kind {
            Intrinsic::Async(_) => Some((
                SuspensionClass::MaySuspend,
                DecisionReason::AsyncSuspensionPoint,
                None,
            )),
            Intrinsic::Host(_) | Intrinsic::HostService(_) => Some((
                SuspensionClass::Unknown,
                DecisionReason::UnknownHostCallback,
                None,
            )),
            _ => None,
        },
        _ => None,
    }
}

fn classify_direct_callee(
    callee: CodeId,
    summaries: &BTreeMap<CodeId, FunctionSummary>,
) -> (SuspensionClass, DecisionReason, Option<TailResumeCandidate>) {
    let Some(summary) = summaries.get(&callee) else {
        return (
            SuspensionClass::Unknown,
            DecisionReason::UnknownHigherOrderApply,
            None,
        );
    };
    if summary.has_unknown_call && !summary.may_suspend {
        return (
            SuspensionClass::Unknown,
            DecisionReason::UnknownHigherOrderApply,
            None,
        );
    }
    if summary.may_suspend {
        return (
            SuspensionClass::MaySuspend,
            DecisionReason::TransitiveSuspension { callee },
            None,
        );
    }
    (
        SuspensionClass::Direct,
        DecisionReason::DirectPureCall { callee },
        None,
    )
}

fn classify_perform_site(
    code: CodeId,
    site: &PreorderSite<'_>,
    effect: &str,
    op: &str,
    unary_no_dicts: bool,
    via_wrapper_apply: bool,
    env: Option<&HandlerEnv>,
) -> (SuspensionClass, DecisionReason, Option<TailResumeCandidate>) {
    let key = (effect.to_owned(), op.to_owned());
    let Some(env) = env else {
        return (
            SuspensionClass::MaySuspend,
            DecisionReason::AmbiguousOrMissingHandler {
                effect: effect.to_owned(),
                op: op.to_owned(),
            },
            None,
        );
    };
    if env.has_unhandled_entry {
        return (
            SuspensionClass::MaySuspend,
            DecisionReason::AmbiguousOrMissingHandler {
                effect: effect.to_owned(),
                op: op.to_owned(),
            },
            None,
        );
    }
    if site.inside_cleanup || env.crossed_cleanup {
        return (
            SuspensionClass::MaySuspend,
            DecisionReason::CleanupBoundaryPresent,
            None,
        );
    }
    match env.arms.get(&key) {
        Some(ActiveArm::Eligible {
            handle_code,
            handle_site,
            arm,
        }) if unary_no_dicts => {
            let local_handler_site = if *handle_code == code {
                *handle_site
            } else {
                0
            };
            let cand = TailResumeCandidate {
                site_code: code,
                site_index: site.index,
                via_wrapper_apply,
                handle_code: *handle_code,
                handle_site: *handle_site,
                arm: (**arm).clone(),
            };
            (
                SuspensionClass::ClosedTailResume {
                    handler_site: local_handler_site,
                    arm_code: arm.arm_code,
                },
                DecisionReason::ClosedPureScalarTailResume {
                    handle_code: *handle_code,
                    handle_site: *handle_site,
                    arm_code: arm.arm_code,
                    effect: effect.to_owned(),
                    op: op.to_owned(),
                },
                Some(cand),
            )
        }
        Some(ActiveArm::Eligible { .. }) => (
            SuspensionClass::MaySuspend,
            DecisionReason::ArmEffectfulOrNonScalar,
            None,
        ),
        Some(ActiveArm::Ineligible(reason)) => (SuspensionClass::MaySuspend, reason.clone(), None),
        Some(ActiveArm::Ambiguous) => (
            SuspensionClass::MaySuspend,
            DecisionReason::AmbiguousOrMissingHandler {
                effect: effect.to_owned(),
                op: op.to_owned(),
            },
            None,
        ),
        None => {
            let reason = if env.enclosed_effects.contains(effect) {
                DecisionReason::ForwardedOperation {
                    effect: effect.to_owned(),
                    op: op.to_owned(),
                }
            } else {
                DecisionReason::DirectPerform {
                    effect: effect.to_owned(),
                    op: op.to_owned(),
                }
            };
            (SuspensionClass::MaySuspend, reason, None)
        }
    }
}
