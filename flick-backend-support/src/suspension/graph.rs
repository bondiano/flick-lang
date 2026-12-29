//! Call-graph handler environment propagation and monotone fixed-point summary
//! computation for conservative suspension analysis (`#2529`).

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::rc::Rc;

use flick_ir::memory::{
    Block, CodeId, Exit, HandlerEffect, Instruction, Intrinsic, Local, Operation, Program,
};

use crate::fast_hash::FastSet;

use super::arm::{PureScalarArm, recognize_pure_scalar_arm};
use super::liveness::{PerformWrapper, PreorderSite, collect_root_codes, function_has_cleanup};
use super::{DecisionReason, FunctionSummary, SuspensionConfig};

/// Resolution status of one `(effect, op)` inside a propagated handler environment.
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum ActiveArm {
    Eligible {
        handle_code: CodeId,
        handle_site: usize,
        arm: Rc<PureScalarArm>,
    },
    Ineligible(DecisionReason),
    Ambiguous,
}

/// Propagated lexical/dynamic handler environment reaching a function entry.
#[derive(Debug, Clone, PartialEq)]
pub(crate) struct HandlerEnv {
    pub arms: BTreeMap<(String, String), ActiveArm>,
    pub enclosed_effects: BTreeSet<String>,
    pub crossed_cleanup: bool,
    pub has_unhandled_entry: bool,
}

impl HandlerEnv {
    fn empty_root() -> Self {
        Self {
            arms: BTreeMap::new(),
            enclosed_effects: BTreeSet::new(),
            crossed_cleanup: false,
            has_unhandled_entry: true,
        }
    }

    fn join(&mut self, other: &Self, extra_cleanup: bool) -> bool {
        let mut changed = false;
        if other.has_unhandled_entry && !self.has_unhandled_entry {
            self.has_unhandled_entry = true;
            changed = true;
        }
        if (other.crossed_cleanup || extra_cleanup) && !self.crossed_cleanup {
            self.crossed_cleanup = true;
            changed = true;
        }
        for (key, val) in &mut self.arms {
            if *val == ActiveArm::Ambiguous {
                continue;
            }
            if other.arms.get(key) != Some(val) {
                *val = ActiveArm::Ambiguous;
                changed = true;
            }
        }
        for key in other.arms.keys() {
            if !self.arms.contains_key(key) {
                self.arms.insert(key.clone(), ActiveArm::Ambiguous);
                changed = true;
            }
        }
        for eff in &other.enclosed_effects {
            if !self.enclosed_effects.contains(eff) {
                self.enclosed_effects.insert(eff.clone());
                changed = true;
            }
        }
        changed
    }
}

pub(crate) fn propagate_handler_envs(
    program: &Program,
    closures_by_fn: &BTreeMap<CodeId, BTreeMap<Local, (CodeId, Vec<Local>)>>,
    sites_by_fn: &BTreeMap<CodeId, Vec<PreorderSite<'_>>>,
    perform_wrappers: &BTreeMap<CodeId, PerformWrapper>,
    cleanup_fns: &FastSet<CodeId>,
    config: &SuspensionConfig,
) -> BTreeMap<CodeId, HandlerEnv> {
    let mut envs: BTreeMap<CodeId, HandlerEnv> = BTreeMap::new();
    let mut worklist: VecDeque<CodeId> = VecDeque::new();
    let mut in_worklist: FastSet<CodeId> = FastSet::default();

    for root in collect_root_codes(program, closures_by_fn) {
        envs.insert(root, HandlerEnv::empty_root());
        if in_worklist.insert(root) {
            worklist.push_back(root);
        }
    }

    while let Some(code) = worklist.pop_front() {
        in_worklist.remove(&code);
        let Some(cur_env) = envs.get(&code).cloned() else {
            continue;
        };
        let Some(sites) = sites_by_fn.get(&code) else {
            continue;
        };
        let closures = &closures_by_fn[&code];
        let fn_has_cleanup = cleanup_fns.contains(&code);

        for site in sites {
            let Instruction::Let { value, .. } = site.instr else {
                continue;
            };
            propagate_site_env(
                program,
                code,
                site,
                value,
                closures,
                perform_wrappers,
                &cur_env,
                fn_has_cleanup,
                config,
                &mut envs,
                &mut worklist,
                &mut in_worklist,
            );
        }
    }
    envs
}

#[allow(clippy::too_many_arguments)]
fn propagate_site_env(
    program: &Program,
    code: CodeId,
    site: &PreorderSite<'_>,
    value: &Operation,
    closures: &BTreeMap<Local, (CodeId, Vec<Local>)>,
    perform_wrappers: &BTreeMap<CodeId, PerformWrapper>,
    cur_env: &HandlerEnv,
    fn_has_cleanup: bool,
    config: &SuspensionConfig,
    envs: &mut BTreeMap<CodeId, HandlerEnv>,
    worklist: &mut VecDeque<CodeId>,
    in_worklist: &mut FastSet<CodeId>,
) {
    match value {
        Operation::Handle {
            body,
            effects,
            ret,
            errors,
        } => {
            if let Some(&(body_code, _)) = closures.get(body) {
                let child_env = build_handle_child_env(
                    program,
                    code,
                    site.index,
                    effects,
                    ret.is_some(),
                    errors.is_some(),
                    closures,
                    cur_env,
                    config,
                );
                join_env(envs, worklist, in_worklist, body_code, &child_env, false);
            }
        }
        Operation::Call { code: callee, .. }
        | Operation::Loop { code: callee, .. }
        | Operation::FunctionBoundary { code: callee, .. }
        | Operation::WithOwnerEvidence { code: callee, .. }
        | Operation::GenerateStrict { code: callee, .. } => {
            join_env(
                envs,
                worklist,
                in_worklist,
                *callee,
                cur_env,
                site.inside_cleanup || fn_has_cleanup,
            );
        }
        Operation::Within { code: callee, .. } => {
            join_env(envs, worklist, in_worklist, *callee, cur_env, true);
        }
        Operation::Apply { function, .. } => {
            if let Some(&(callee, ref caps)) = closures.get(function)
                && !(perform_wrappers.contains_key(&callee) && caps.is_empty())
            {
                join_env(
                    envs,
                    worklist,
                    in_worklist,
                    callee,
                    cur_env,
                    site.inside_cleanup || fn_has_cleanup,
                );
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn build_handle_child_env(
    program: &Program,
    handle_code: CodeId,
    handle_site: usize,
    effects: &[HandlerEffect],
    has_ret: bool,
    has_errors: bool,
    closures: &BTreeMap<Local, (CodeId, Vec<Local>)>,
    cur_env: &HandlerEnv,
    config: &SuspensionConfig,
) -> HandlerEnv {
    let mut child_env = HandlerEnv {
        arms: cur_env.arms.clone(),
        enclosed_effects: cur_env.enclosed_effects.clone(),
        crossed_cleanup: false,
        has_unhandled_entry: false,
    };
    for eff in effects {
        child_env.enclosed_effects.insert(eff.effect.clone());
        for op in &eff.operations {
            let key = (eff.effect.clone(), op.name.clone());
            let arm_state = if has_ret {
                ActiveArm::Ineligible(DecisionReason::HandlerHasReturnClause)
            } else if has_errors {
                ActiveArm::Ineligible(DecisionReason::HandlerHasErrorClause)
            } else if let Some(&(outer_code, ref caps)) = closures.get(&op.function) {
                match recognize_pure_scalar_arm(program, &eff.effect, op, outer_code, caps, config)
                {
                    Ok(arm) => ActiveArm::Eligible {
                        handle_code,
                        handle_site,
                        arm: Rc::new(arm),
                    },
                    Err(reason) => {
                        if cur_env.arms.contains_key(&key) {
                            ActiveArm::Ineligible(DecisionReason::ShadowedOperation {
                                effect: eff.effect.clone(),
                                op: op.name.clone(),
                            })
                        } else {
                            ActiveArm::Ineligible(reason)
                        }
                    }
                }
            } else {
                ActiveArm::Ineligible(DecisionReason::ArmEffectfulOrNonScalar)
            };
            child_env.arms.insert(key, arm_state);
        }
    }
    child_env
}

fn join_env(
    envs: &mut BTreeMap<CodeId, HandlerEnv>,
    worklist: &mut VecDeque<CodeId>,
    in_worklist: &mut FastSet<CodeId>,
    target: CodeId,
    incoming: &HandlerEnv,
    extra_cleanup: bool,
) {
    if let Some(existing) = envs.get_mut(&target) {
        if existing.join(incoming, extra_cleanup) && in_worklist.insert(target) {
            worklist.push_back(target);
        }
    } else {
        let mut cloned = incoming.clone();
        if extra_cleanup {
            cloned.crossed_cleanup = true;
        }
        envs.insert(target, cloned);
        if in_worklist.insert(target) {
            worklist.push_back(target);
        }
    }
}

pub(crate) fn init_summaries(
    program: &Program,
    closures_by_fn: &BTreeMap<CodeId, BTreeMap<Local, (CodeId, Vec<Local>)>>,
    perform_wrappers: &BTreeMap<CodeId, PerformWrapper>,
    handler_envs: &BTreeMap<CodeId, HandlerEnv>,
    cleanup_fns: &FastSet<CodeId>,
    hashes: Option<&BTreeMap<CodeId, u64>>,
) -> BTreeMap<CodeId, FunctionSummary> {
    let mut summaries = BTreeMap::new();
    for (&code, func) in &program.functions {
        let mut summary = FunctionSummary {
            code,
            may_suspend: false,
            unhandled_effects: BTreeSet::new(),
            has_unknown_call: false,
            has_cleanup_boundary: cleanup_fns.contains(&code),
            direct_callees: BTreeSet::new(),
            content_hash: hashes.and_then(|h| h.get(&code).copied()).unwrap_or(0),
        };
        let closures = &closures_by_fn[&code];
        let env = handler_envs.get(&code);
        scan_block_initial(&func.body, closures, perform_wrappers, env, &mut summary);
        summaries.insert(code, summary);
    }
    summaries
}

pub(crate) fn collect_cleanup_fns(program: &Program) -> FastSet<CodeId> {
    program
        .functions
        .iter()
        .filter_map(|(&code, func)| function_has_cleanup(&func.body).then_some(code))
        .collect()
}

fn scan_block_initial(
    block: &Block,
    closures: &BTreeMap<Local, (CodeId, Vec<Local>)>,
    perform_wrappers: &BTreeMap<CodeId, PerformWrapper>,
    env: Option<&HandlerEnv>,
    summary: &mut FunctionSummary,
) {
    for instr in &block.instructions {
        let Instruction::Let { value, .. } = instr else {
            continue;
        };
        match value {
            Operation::Perform {
                effect,
                op,
                dicts,
                args,
            } => {
                let key = (effect.clone(), op.clone());
                let closed_pure = is_closed_pure_in_env(
                    env,
                    &key,
                    dicts.is_empty() && args.len() == 1,
                    summary.has_cleanup_boundary,
                );
                if !closed_pure {
                    summary.may_suspend = true;
                    summary.unhandled_effects.insert(key);
                }
            }
            Operation::Call { code, .. }
            | Operation::Loop { code, .. }
            | Operation::Within { code, .. }
            | Operation::WithOwnerEvidence { code, .. }
            | Operation::FunctionBoundary { code, .. }
            | Operation::GenerateStrict { code, .. } => {
                summary.direct_callees.insert(*code);
            }
            Operation::Handle { body, effects, .. } => {
                if let Some(&(body_code, _)) = closures.get(body) {
                    summary.direct_callees.insert(body_code);
                }
                for eff in effects {
                    for op in &eff.operations {
                        if let Some(&(arm_code, _)) = closures.get(&op.function) {
                            summary.direct_callees.insert(arm_code);
                        }
                    }
                }
            }
            Operation::Apply { function, .. } => {
                if let Some(&(callee, ref caps)) = closures.get(function) {
                    if let Some(wrapper) = perform_wrappers.get(&callee)
                        && caps.is_empty()
                    {
                        let key = (wrapper.effect.clone(), wrapper.op.clone());
                        if !is_closed_pure_in_env(env, &key, true, summary.has_cleanup_boundary) {
                            summary.may_suspend = true;
                            summary.unhandled_effects.insert(key);
                        }
                    } else {
                        summary.direct_callees.insert(callee);
                    }
                } else {
                    summary.has_unknown_call = true;
                    summary.may_suspend = true;
                }
            }
            Operation::Await(_) | Operation::Yield(_) => summary.may_suspend = true,
            Operation::ForeignCall { .. } => {
                summary.has_unknown_call = true;
                summary.may_suspend = true;
            }
            Operation::Intrinsic { kind, .. } => match kind {
                Intrinsic::Async(_) => summary.may_suspend = true,
                Intrinsic::Host(_) | Intrinsic::HostService(_) => {
                    summary.has_unknown_call = true;
                    summary.may_suspend = true;
                }
                _ => {}
            },
            _ => {}
        }
    }
    if let Exit::Branch { then_, else_, .. } = &block.exit {
        scan_block_initial(then_, closures, perform_wrappers, env, summary);
        scan_block_initial(else_, closures, perform_wrappers, env, summary);
    }
}

fn is_closed_pure_in_env(
    env: Option<&HandlerEnv>,
    key: &(String, String),
    unary_no_dicts: bool,
    fn_has_cleanup: bool,
) -> bool {
    if !unary_no_dicts || fn_has_cleanup {
        return false;
    }
    let Some(env) = env else {
        return false;
    };
    !env.has_unhandled_entry
        && !env.crossed_cleanup
        && matches!(env.arms.get(key), Some(ActiveArm::Eligible { .. }))
}

pub(crate) fn iterate_summaries_fixed_point(
    program: &Program,
    closures_by_fn: &BTreeMap<CodeId, BTreeMap<Local, (CodeId, Vec<Local>)>>,
    perform_wrappers: &BTreeMap<CodeId, PerformWrapper>,
    summaries: &mut BTreeMap<CodeId, FunctionSummary>,
) {
    let mut callers_of: BTreeMap<CodeId, Vec<CodeId>> = BTreeMap::new();
    let mut edges_by_fn: BTreeMap<CodeId, SummaryEdges> = BTreeMap::new();
    for (&caller, func) in &program.functions {
        let mut edges = SummaryEdges::default();
        collect_summary_edges(
            &func.body,
            &closures_by_fn[&caller],
            perform_wrappers,
            &mut edges,
        );
        for &callee in &edges.direct {
            if callee != caller {
                callers_of.entry(callee).or_default().push(caller);
            }
        }
        for (body_code, _) in &edges.handled {
            if *body_code != caller {
                callers_of.entry(*body_code).or_default().push(caller);
            }
        }
        edges_by_fn.insert(caller, edges);
    }
    let mut worklist: VecDeque<CodeId> = program.functions.keys().copied().collect();
    let mut in_worklist: FastSet<CodeId> = program.functions.keys().copied().collect();

    while let Some(code) = worklist.pop_front() {
        in_worklist.remove(&code);
        let Some(edges) = edges_by_fn.get(&code) else {
            continue;
        };
        let Some(mut cur) = summaries.remove(&code) else {
            continue;
        };
        let mut changed = false;
        for &callee in &edges.direct {
            if let Some(cs) = summaries.get(&callee) {
                if cs.may_suspend && !cur.may_suspend {
                    cur.may_suspend = true;
                    changed = true;
                }
                if cs.has_unknown_call && !cur.has_unknown_call {
                    cur.has_unknown_call = true;
                    changed = true;
                }
                for eff in &cs.unhandled_effects {
                    if !cur.unhandled_effects.contains(eff) {
                        cur.unhandled_effects.insert(eff.clone());
                        changed = true;
                    }
                }
            }
        }
        for (body_code, handled_ops) in &edges.handled {
            if let Some(bs) = summaries.get(body_code) {
                if bs.may_suspend && !cur.may_suspend {
                    cur.may_suspend = true;
                    changed = true;
                }
                if bs.has_unknown_call && !cur.has_unknown_call {
                    cur.has_unknown_call = true;
                    changed = true;
                }
                for eff in &bs.unhandled_effects {
                    if !handled_ops.contains(eff) && !cur.unhandled_effects.contains(eff) {
                        cur.unhandled_effects.insert(eff.clone());
                        changed = true;
                    }
                }
            }
        }
        summaries.insert(code, cur);
        if changed && let Some(callers) = callers_of.get(&code) {
            for &caller in callers {
                if in_worklist.insert(caller) {
                    worklist.push_back(caller);
                }
            }
        }
    }
}

#[derive(Default)]
struct SummaryEdges {
    direct: BTreeSet<CodeId>,
    handled: Vec<(CodeId, BTreeSet<(String, String)>)>,
}

fn collect_summary_edges(
    block: &Block,
    closures: &BTreeMap<Local, (CodeId, Vec<Local>)>,
    perform_wrappers: &BTreeMap<CodeId, PerformWrapper>,
    edges: &mut SummaryEdges,
) {
    for instr in &block.instructions {
        let Instruction::Let { value, .. } = instr else {
            continue;
        };
        match value {
            Operation::Handle { body, effects, .. } => {
                if let Some(&(body_code, _)) = closures.get(body) {
                    let mut handled_ops = BTreeSet::new();
                    for eff in effects {
                        for op in &eff.operations {
                            handled_ops.insert((eff.effect.clone(), op.name.clone()));
                        }
                    }
                    edges.handled.push((body_code, handled_ops));
                }
            }
            Operation::Call { code, .. }
            | Operation::Loop { code, .. }
            | Operation::Within { code, .. }
            | Operation::WithOwnerEvidence { code, .. }
            | Operation::FunctionBoundary { code, .. }
            | Operation::GenerateStrict { code, .. } => {
                edges.direct.insert(*code);
            }
            Operation::Apply { function, .. } => {
                if let Some(&(callee, ref caps)) = closures.get(function)
                    && !(perform_wrappers.contains_key(&callee) && caps.is_empty())
                {
                    edges.direct.insert(callee);
                }
            }
            _ => {}
        }
    }
    if let Exit::Branch { then_, else_, .. } = &block.exit {
        collect_summary_edges(then_, closures, perform_wrappers, edges);
        collect_summary_edges(else_, closures, perform_wrappers, edges);
    }
}
