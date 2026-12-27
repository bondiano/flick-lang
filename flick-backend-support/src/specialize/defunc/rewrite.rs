//! Definition walker, budget selection, and helper lifting for [`super`].

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{Span, TypeRef};

use super::analyze::{AnalyzedFamily, FamilyMatchArm, FamilyTree, analyze_family_binding};
use super::emit_hoist::emit_dispatch_once_tree;
use super::emit_tag::{collect_branch_local_slots, emit_tag_switch_block};
use super::lift::{lift_family_members, snapshot_outer_captures};
use super::summary::{ProgramSummaries, stmt_is_function_binding};
use super::uses::{UseSummary, analyze_block_uses};
use super::walk::{
    LocalEnv, collect_free_locals, collect_param_env, collect_pat_binders, rep_type, stmt_val,
    visit_children_mut_unshadowed,
};
use super::worker::specialize_workers;
use super::{DefuncConfig, DefuncReport, DefuncSkipReason, DispatchStrategy};
use crate::specialize::ir_walk::{ExprCounts, count_expr};
use crate::specialize::{
    SpecExpr, SpecExprKind, SpecPat, SpecStmt, SpecializedDef, SymbolId, ValueRep,
};

pub(super) struct RewriteCtx<'a> {
    pub(super) enclosing: &'a SymbolId,
    pub(super) source_module: &'a str,
    pub(super) source_name: &'a str,
    pub(super) summaries: &'a ProgramSummaries,
    pub(super) config: &'a DefuncConfig,
    pub(super) existing_syms: &'a mut BTreeSet<SymbolId>,
    pub(super) new_defs: &'a mut BTreeMap<SymbolId, SpecializedDef>,
    pub(super) next_site_id: &'a mut usize,
    pub(super) report: &'a mut DefuncReport,
}

impl RewriteCtx<'_> {
    pub(super) fn remaining_budget(&self) -> u32 {
        self.config
            .max_program_growth_nodes
            .saturating_sub(self.report.code_growth_nodes)
    }

    pub(super) fn alloc_symbol(&mut self, suffix: &str) -> SymbolId {
        let mut candidate = SymbolId(format!("{}$defunc_{suffix}", self.enclosing));
        let mut salt = 0usize;
        while !self.existing_syms.insert(candidate.clone()) {
            salt += 1;
            candidate = SymbolId(format!("{}$defunc_{suffix}_{salt}", self.enclosing));
        }
        candidate
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal pass driver carrying symbol allocation and report state"
)]
pub(super) fn rewrite_definition_body(
    enclosing: &SymbolId,
    source_module: &str,
    source_name: &str,
    body: &mut SpecExpr,
    env: &LocalEnv,
    summaries: &ProgramSummaries,
    config: &DefuncConfig,
    existing_syms: &mut BTreeSet<SymbolId>,
    new_defs: &mut BTreeMap<SymbolId, SpecializedDef>,
    next_site_id: &mut usize,
    report: &mut DefuncReport,
) -> bool {
    let mut ctx = RewriteCtx {
        enclosing,
        source_module,
        source_name,
        summaries,
        config,
        existing_syms,
        new_defs,
        next_site_id,
        report,
    };
    rewrite_expr(body, env, &mut ctx)
}

fn rewrite_expr(expr: &mut SpecExpr, env: &LocalEnv, ctx: &mut RewriteCtx<'_>) -> bool {
    match &mut expr.kind {
        SpecExprKind::Lambda { params, body } => {
            let mut inner = env.clone();
            collect_param_env(params, expr.ty.as_ref(), &mut inner);
            rewrite_expr(body, &inner, ctx)
        }
        SpecExprKind::Block(..) => rewrite_block_expr(expr, env, ctx),
        SpecExprKind::Match(s, arms) => {
            let mut changed = rewrite_expr(s, env, ctx);
            for arm in arms {
                let mut inner = env.clone();
                for (b, rep) in &arm.binder_reps {
                    inner.insert(b.clone(), rep_type(rep), rep.clone());
                }
                if let Some(g) = &mut arm.guard {
                    changed |= rewrite_expr(g, &inner, ctx);
                }
                changed |= rewrite_expr(&mut arm.body, &inner, ctx);
            }
            changed
        }
        SpecExprKind::Each {
            stop,
            binder_types,
            source,
            body,
            ..
        } => {
            let mut changed = false;
            if let Some(s) = stop {
                changed |= rewrite_expr(s, env, ctx);
            }
            changed |= rewrite_expr(source, env, ctx);
            let mut inner = env.clone();
            for (b, rep) in binder_types {
                inner.insert(b.clone(), rep_type(rep), rep.clone());
            }
            changed | rewrite_expr(body, &inner, ctx)
        }
        SpecExprKind::Handle(h) => {
            let mut changed = rewrite_expr(&mut h.body, env, ctx);
            if let Some(r) = &mut h.ret {
                changed |= rewrite_expr(r, env, ctx);
            }
            for ef in &mut h.effects {
                for op in &mut ef.operations {
                    changed |= rewrite_expr(&mut op.function, env, ctx);
                }
            }
            for arm in &mut h.errors {
                let mut inner = env.clone();
                for (b, rep) in &arm.binder_reps {
                    inner.insert(b.clone(), rep_type(rep), rep.clone());
                }
                if let Some(g) = &mut arm.guard {
                    changed |= rewrite_expr(g, &inner, ctx);
                }
                changed |= rewrite_expr(&mut arm.body, &inner, ctx);
            }
            changed
        }
        _ => {
            let mut changed = false;
            visit_children_mut_unshadowed(expr, None, &mut |child| {
                changed |= rewrite_expr(child, env, ctx);
            });
            changed
        }
    }
}

fn rewrite_block_expr(expr: &mut SpecExpr, env: &LocalEnv, ctx: &mut RewriteCtx<'_>) -> bool {
    let SpecExprKind::Block(stmts, tail) = &mut expr.kind else {
        return false;
    };
    let mut inner_env = env.clone();
    let mut changed = false;
    let mut idx = 0usize;

    while idx < stmts.len() {
        if let Some((name_ref, value_ref)) = stmt_is_function_binding(&stmts[idx]) {
            let name = name_ref.to_owned();
            let value = value_ref.clone();
            let stmt_clone = stmts[idx].clone();
            match analyze_family_binding(
                &name,
                &stmt_clone,
                &value,
                &inner_env,
                ctx.summaries,
                ctx.config,
            ) {
                Err((fam_sz, reason)) => {
                    ctx.report.record_skip(ctx.enclosing, &name, fam_sz, reason);
                }
                Ok(family) => {
                    let rest = &stmts[idx + 1..];
                    match analyze_block_uses(&name, family.arity, rest, tail, ctx.summaries) {
                        Err(reason) => {
                            ctx.report.record_skip(
                                ctx.enclosing,
                                &name,
                                family.members.len(),
                                reason,
                            );
                        }
                        Ok(uses) if uses.direct_call_sites == 0 && uses.worker_calls.is_empty() => {
                        }
                        Ok(uses) => {
                            let span = expr.span;
                            let res_ty = expr.ty.clone();
                            let res_rep = expr.rep.clone();
                            if let Some(rewritten) = try_rewrite_site(
                                &name, &family, &uses, rest, tail, span, res_ty, res_rep, ctx,
                            ) {
                                stmts.truncate(idx);
                                if stmts.is_empty() {
                                    *expr = rewritten;
                                    rewrite_expr(expr, &inner_env, ctx);
                                    return true;
                                }
                                **tail = rewritten;
                                rewrite_expr(tail, &inner_env, ctx);
                                return true;
                            }
                        }
                    }
                }
            }
        }

        match &mut stmts[idx] {
            SpecStmt::Let {
                pat,
                binder_reps,
                value,
            } => {
                changed |= rewrite_expr(value, &inner_env, ctx);
                for (b, rep) in &*binder_reps {
                    let ty = if binder_reps.len() == 1 {
                        value.ty.clone().or_else(|| rep_type(rep))
                    } else {
                        rep_type(rep)
                    };
                    inner_env.insert(b.clone(), ty, rep.clone());
                }
                if binder_reps.is_empty()
                    && let SpecPat::Bind(b) = pat
                {
                    inner_env.insert(b.clone(), value.ty.clone(), value.rep.clone());
                }
            }
            SpecStmt::Var { value, .. } | SpecStmt::Assign(_, value) | SpecStmt::Expr(value) => {
                changed |= rewrite_expr(value, &inner_env, ctx);
            }
            SpecStmt::Fun {
                name, rep, value, ..
            } => {
                changed |= rewrite_expr(value, &inner_env, ctx);
                inner_env.insert(
                    name.clone(),
                    value.ty.clone().or_else(|| rep_type(rep)),
                    rep.clone(),
                );
            }
        }
        idx += 1;
    }

    changed |= rewrite_expr(tail, &inner_env, ctx);
    changed
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "selects dispatch-once vs tag-switch against shared budget and materializes rewrite"
)]
fn try_rewrite_site(
    name: &str,
    family: &AnalyzedFamily,
    uses: &UseSummary,
    rest_stmts: &[SpecStmt],
    tail: &SpecExpr,
    block_span: Span,
    block_ty: Option<TypeRef>,
    block_rep: ValueRep,
    ctx: &mut RewriteCtx<'_>,
) -> Option<SpecExpr> {
    let k = family.members.len();
    let rest_nodes = count_continuation_nodes(rest_stmts, tail);
    let worker_nodes: usize = uses
        .worker_calls
        .iter()
        .filter_map(|w| ctx.summaries.defs.get(w)?.worker_def.as_ref())
        .map(|w| w.body_nodes)
        .sum();

    let dispatch_once_growth =
        u32::try_from((k - 1).saturating_mul(rest_nodes) + k.saturating_mul(worker_nodes))
            .unwrap_or(u32::MAX);
    let total_caps: usize = family.members.iter().map(|m| m.captures.len()).sum();
    let tag_switch_growth = u32::try_from(
        uses.direct_call_sites
            .saturating_mul(2 * k + total_caps)
            .saturating_add(k + 1),
    )
    .unwrap_or(u32::MAX);

    let can_dispatch_once = !tree_collides_with_rest(&family.tree, rest_stmts, tail)
        && dispatch_once_growth <= ctx.config.max_site_growth_nodes
        && dispatch_once_growth <= ctx.remaining_budget();

    let packed_slots = collect_branch_local_slots(&family.members, &ctx.config.lang_types);
    let can_tag_switch = uses.worker_calls.is_empty()
        && packed_slots
            .as_ref()
            .is_some_and(|slots| slots.len() <= ctx.config.max_captures)
        && tag_switch_growth <= ctx.config.max_site_growth_nodes
        && tag_switch_growth <= ctx.remaining_budget();

    let chosen = match ctx.config.strategy {
        DispatchStrategy::DispatchOutsideLoop => can_dispatch_once
            .then_some((DispatchStrategy::DispatchOutsideLoop, dispatch_once_growth)),
        DispatchStrategy::TagSwitch => {
            can_tag_switch.then_some((DispatchStrategy::TagSwitch, tag_switch_growth))
        }
        DispatchStrategy::Auto => {
            if (uses.has_loop_call || !uses.worker_calls.is_empty() || packed_slots.is_none())
                && can_dispatch_once
            {
                Some((DispatchStrategy::DispatchOutsideLoop, dispatch_once_growth))
            } else if can_tag_switch {
                Some((DispatchStrategy::TagSwitch, tag_switch_growth))
            } else if can_dispatch_once {
                Some((DispatchStrategy::DispatchOutsideLoop, dispatch_once_growth))
            } else {
                None
            }
        }
    };

    let Some((strategy, growth_nodes)) = chosen else {
        ctx.report
            .record_skip(ctx.enclosing, name, k, DefuncSkipReason::BudgetExceeded);
        return None;
    };

    let site_id = *ctx.next_site_id;
    *ctx.next_site_id += 1;

    let (outer_snap_stmts, outer_map) =
        snapshot_outer_captures(site_id, &family.members, block_span);
    let (lifted, lifted_count) = lift_family_members(site_id, &family.members, ctx);

    let mut prefix = family.factory_prefix.clone();
    prefix.extend(outer_snap_stmts);

    let body_expr = match strategy {
        DispatchStrategy::DispatchOutsideLoop => {
            let mut extra_lifted = 0usize;
            let worker_specs =
                specialize_workers(site_id, &uses.worker_calls, &lifted, ctx, &mut extra_lifted);
            let sunk = emit_dispatch_once_tree(
                &family.tree,
                name,
                family.arity,
                site_id,
                &lifted,
                &outer_map,
                &worker_specs,
                rest_stmts,
                tail,
                block_ty.clone(),
                block_rep.clone(),
            );
            let calls_rewritten = uses.direct_call_sites + uses.worker_calls.len();
            ctx.report.record_admit(
                ctx.enclosing,
                name,
                k,
                strategy,
                calls_rewritten,
                lifted_count + extra_lifted,
                growth_nodes,
            );
            sunk
        }
        DispatchStrategy::TagSwitch | DispatchStrategy::Auto => {
            let slots = packed_slots.expect("validated packed slots for TagSwitch");
            let switched = emit_tag_switch_block(
                name,
                family,
                site_id,
                &lifted,
                &outer_map,
                &slots,
                rest_stmts,
                tail,
                block_span,
                block_ty.clone(),
                block_rep.clone(),
                &ctx.config.lang_types,
            );
            ctx.report.record_admit(
                ctx.enclosing,
                name,
                k,
                DispatchStrategy::TagSwitch,
                uses.direct_call_sites,
                lifted_count,
                growth_nodes,
            );
            switched
        }
    };

    if prefix.is_empty() {
        Some(body_expr)
    } else {
        Some(SpecExpr {
            kind: SpecExprKind::Block(prefix, Box::new(body_expr)),
            span: block_span,
            ty: block_ty,
            rep: block_rep,
        })
    }
}

fn tree_collides_with_rest(tree: &FamilyTree, rest_stmts: &[SpecStmt], tail: &SpecExpr) -> bool {
    let mut branch_binders = BTreeSet::new();
    collect_tree_binders(tree, &mut branch_binders);
    if branch_binders.is_empty() {
        return false;
    }
    let mut rest_free = BTreeSet::new();
    let mut bound = BTreeSet::new();
    for s in rest_stmts {
        match s {
            SpecStmt::Let { pat, value, .. } => {
                collect_free_locals(value, &bound, &mut rest_free);
                collect_pat_binders(pat, &mut bound);
            }
            SpecStmt::Var { name, value, .. } | SpecStmt::Fun { name, value, .. } => {
                collect_free_locals(value, &bound, &mut rest_free);
                bound.insert(name.clone());
            }
            SpecStmt::Assign(_, value) | SpecStmt::Expr(value) => {
                collect_free_locals(value, &bound, &mut rest_free);
            }
        }
    }
    collect_free_locals(tail, &bound, &mut rest_free);
    branch_binders.iter().any(|b| rest_free.contains(b))
}

fn collect_tree_binders(tree: &FamilyTree, out: &mut BTreeSet<String>) {
    match tree {
        FamilyTree::BranchIf {
            then_br, else_br, ..
        } => {
            collect_tree_binders(then_br, out);
            collect_tree_binders(else_br, out);
        }
        FamilyTree::BranchMatch { arms, .. } => {
            for FamilyMatchArm { pat, body, .. } in arms {
                collect_pat_binders(pat, out);
                collect_tree_binders(body, out);
            }
        }
        FamilyTree::SetupBlock { stmts, inner, .. } => {
            for s in stmts {
                match s {
                    SpecStmt::Let { pat, .. } => collect_pat_binders(pat, out),
                    SpecStmt::Var { name, .. } | SpecStmt::Fun { name, .. } => {
                        out.insert(name.clone());
                    }
                    SpecStmt::Assign(..) | SpecStmt::Expr(_) => {}
                }
            }
            collect_tree_binders(inner, out);
        }
        FamilyTree::Leaf(_) => {}
    }
}

fn count_continuation_nodes(rest_stmts: &[SpecStmt], tail: &SpecExpr) -> usize {
    let mut counts = ExprCounts::default();
    for s in rest_stmts {
        count_expr(stmt_val(s), &mut counts);
    }
    count_expr(tail, &mut counts);
    counts.node_count
}
