//! Whole-program summaries, escape/use checking, and higher-order worker detection.

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{IrType, TypeRef};

use super::walk::{
    collect_pat_binders, expr_mentions_local, for_each_child, fun_arity, rep_type,
    scan_def_effects, split_fun_ty, unwrap_app,
};
use super::{DefuncConfig, strip_lift};
use crate::specialize::ir_walk::{ExprCounts, count_expr};
use crate::specialize::{
    DefMode, SpecExpr, SpecExprKind, SpecPat, SpecStmt, SpecializedDef, SpecializedProgram,
    SymbolId, ValueRep,
};

#[derive(Debug, Clone)]
pub(super) struct DefSummary {
    pub(super) arity: usize,
    pub(super) param_tys: Vec<Option<TypeRef>>,
    pub(super) ret_ty: Option<TypeRef>,
    pub(super) may_suspend_or_effect: bool,
    pub(super) is_factory: bool,
    pub(super) factory_def: Option<SpecializedDef>,
    pub(super) worker_def: Option<WorkerSummary>,
}

#[derive(Debug, Clone)]
pub(super) struct WorkerSummary {
    pub(super) fn_param_idx: usize,
    pub(super) fn_param_name: String,
    pub(super) fn_arity: usize,
    pub(super) body_nodes: usize,
    pub(super) def: SpecializedDef,
}

#[derive(Debug, Default)]
pub(super) struct ProgramSummaries {
    pub(super) defs: BTreeMap<SymbolId, DefSummary>,
    pub(super) factory_cycles: BTreeSet<SymbolId>,
}

impl ProgramSummaries {
    pub(super) fn build(program: &SpecializedProgram, config: &DefuncConfig) -> Self {
        let mut direct_effects: BTreeMap<SymbolId, bool> = BTreeMap::new();
        let mut call_edges: BTreeMap<SymbolId, BTreeSet<SymbolId>> = BTreeMap::new();

        for (sym, def) in &program.definitions {
            let mut has_eff = def.mode != DefMode::Specialized || !def.runtime_dicts.is_empty();
            let mut edges = BTreeSet::new();
            scan_def_effects(&def.body, &mut has_eff, &mut edges);
            direct_effects.insert(sym.clone(), has_eff);
            call_edges.insert(sym.clone(), edges);
        }

        let mut rev_callers: BTreeMap<&SymbolId, Vec<&SymbolId>> = BTreeMap::new();
        let mut worklist: Vec<&SymbolId> = Vec::new();
        for (sym, edges) in &call_edges {
            if direct_effects.get(sym).copied().unwrap_or(true) {
                worklist.push(sym);
            }
            for callee in edges {
                rev_callers.entry(callee).or_default().push(sym);
                if !direct_effects.contains_key(callee)
                    && !direct_effects.get(sym).copied().unwrap_or(true)
                {
                    direct_effects.insert(sym.clone(), true);
                    worklist.push(sym);
                }
            }
        }
        while let Some(eff_callee) = worklist.pop() {
            if let Some(callers) = rev_callers.get(eff_callee) {
                for &caller in callers {
                    if !direct_effects.get(caller).copied().unwrap_or(true) {
                        direct_effects.insert(caller.clone(), true);
                        worklist.push(caller);
                    }
                }
            }
        }

        let mut factory_cycles = BTreeSet::new();
        let mut defs = BTreeMap::new();
        for (sym, def) in &program.definitions {
            let (arity, param_tys, ret_ty) = extract_def_signature(def);
            let may_suspend_or_effect = direct_effects.get(sym).copied().unwrap_or(true);
            let candidate_factory = !may_suspend_or_effect
                && def.mode == DefMode::Specialized
                && def.runtime_dicts.is_empty()
                && looks_like_closure_factory(&def.body);
            let is_factory = if candidate_factory {
                if reaches_target(sym, sym, &call_edges) {
                    factory_cycles.insert(sym.clone());
                    false
                } else {
                    true
                }
            } else {
                false
            };
            let worker_def = if !may_suspend_or_effect
                && def.mode == DefMode::Specialized
                && def.runtime_dicts.is_empty()
            {
                detect_worker_summary(sym, def, config)
            } else {
                None
            };
            defs.insert(
                sym.clone(),
                DefSummary {
                    arity,
                    param_tys,
                    ret_ty,
                    may_suspend_or_effect,
                    is_factory,
                    factory_def: is_factory.then(|| def.clone()),
                    worker_def,
                },
            );
        }

        Self {
            defs,
            factory_cycles,
        }
    }
}

pub(super) fn is_local_family_candidate(expr: &SpecExpr) -> bool {
    if matches!(expr.kind, SpecExprKind::Block(..)) {
        return true;
    }
    let mut found = false;
    for_each_child(expr, &mut |child| {
        if !found && is_local_family_candidate(child) {
            found = true;
        }
    });
    found
}

pub(super) fn stmt_is_function_binding(stmt: &SpecStmt) -> Option<(&str, &SpecExpr)> {
    match stmt {
        SpecStmt::Let {
            pat: SpecPat::Bind(name),
            binder_reps,
            value,
        } => {
            let fn_typed = is_fun_expr(value)
                || binder_reps
                    .iter()
                    .any(|(b, rep)| b == name && rep_is_fun(rep));
            fn_typed.then_some((name.as_str(), value))
        }
        SpecStmt::Fun { name, value, .. } => Some((name.as_str(), value)),
        _ => None,
    }
}

fn rep_is_fun(rep: &ValueRep) -> bool {
    matches!(rep, ValueRep::Unboxed(t) if matches!(&**t, IrType::Fun { .. }))
}

pub(super) fn is_fun_expr(expr: &SpecExpr) -> bool {
    let e = strip_lift(expr);
    if e.ty
        .as_ref()
        .is_some_and(|t| matches!(&**t, IrType::Fun { .. }))
        || rep_is_fun(&e.rep)
    {
        return true;
    }
    match &e.kind {
        SpecExprKind::Lambda { .. } => true,
        SpecExprKind::If(_, t, el) => is_fun_expr(t) || is_fun_expr(el),
        SpecExprKind::Block(_, tail) => is_fun_expr(tail),
        SpecExprKind::Match(_, arms) => arms.iter().any(|a| is_fun_expr(&a.body)),
        _ => false,
    }
}

pub(super) fn expr_has_effect_or_suspend(expr: &SpecExpr, summaries: &ProgramSummaries) -> bool {
    let mut has_eff = false;
    let mut edges = BTreeSet::new();
    scan_def_effects(expr, &mut has_eff, &mut edges);
    has_eff
        || edges.iter().any(|sym| {
            summaries
                .defs
                .get(sym)
                .is_none_or(|s| s.may_suspend_or_effect)
        })
}

fn detect_worker_summary(
    sym: &SymbolId,
    def: &SpecializedDef,
    config: &DefuncConfig,
) -> Option<WorkerSummary> {
    let SpecExprKind::Lambda { params, body } = &def.body.kind else {
        return None;
    };
    let mut counts = ExprCounts::default();
    count_expr(body, &mut counts);
    if u32::try_from(counts.node_count).unwrap_or(u32::MAX) > config.max_site_growth_nodes {
        return None;
    }
    let (param_tys, _) = def
        .ty
        .as_ref()
        .map_or((Vec::new(), None), |t| split_fun_ty(t, params.len()));
    for (idx, param) in params.iter().enumerate() {
        let SpecPat::Bind(pname) = &param.pat else {
            continue;
        };
        let pty = rep_type(&param.rep).or_else(|| param_tys.get(idx).cloned());
        let Some(IrType::Fun { .. }) = pty.as_deref() else {
            continue;
        };
        let fn_arity = fun_arity(pty.as_ref()?);
        if fn_arity == 0 {
            continue;
        }
        let mut calls = 0usize;
        if worker_param_is_safe(body, sym, idx, pname, fn_arity, &mut calls) && calls > 0 {
            return Some(WorkerSummary {
                fn_param_idx: idx,
                fn_param_name: pname.clone(),
                fn_arity,
                body_nodes: counts.node_count,
                def: def.clone(),
            });
        }
    }
    None
}

fn worker_param_is_safe(
    expr: &SpecExpr,
    self_sym: &SymbolId,
    param_idx: usize,
    pname: &str,
    fn_arity: usize,
    calls: &mut usize,
) -> bool {
    match &expr.kind {
        SpecExprKind::Local(n) | SpecExprKind::Var(n) => n != pname,
        SpecExprKind::App { .. } => {
            let (head, args) = unwrap_app(expr);
            if matches!(&strip_lift(head).kind, SpecExprKind::Local(n) if n == pname) {
                if args.len() != fn_arity {
                    return false;
                }
                *calls += 1;
                return args
                    .iter()
                    .all(|a| worker_param_is_safe(a, self_sym, param_idx, pname, fn_arity, calls));
            }
            if matches!(
                &strip_lift(head).kind,
                SpecExprKind::CallDirect { target, dicts } if target == self_sym && dicts.is_empty()
            ) && args.get(param_idx).is_some_and(
                |a| matches!(&strip_lift(a).kind, SpecExprKind::Local(n) if n == pname),
            ) {
                return args.iter().enumerate().all(|(i, a)| {
                    i == param_idx
                        || worker_param_is_safe(a, self_sym, param_idx, pname, fn_arity, calls)
                });
            }
            worker_param_is_safe(head, self_sym, param_idx, pname, fn_arity, calls)
                && args
                    .iter()
                    .all(|a| worker_param_is_safe(a, self_sym, param_idx, pname, fn_arity, calls))
        }
        SpecExprKind::Block(stmts, tail) => {
            for s in stmts {
                match s {
                    SpecStmt::Let { pat, value, .. } => {
                        if !worker_param_is_safe(value, self_sym, param_idx, pname, fn_arity, calls)
                        {
                            return false;
                        }
                        let mut b = BTreeSet::new();
                        collect_pat_binders(pat, &mut b);
                        if b.contains(pname) {
                            return true;
                        }
                    }
                    SpecStmt::Var { name, value, .. } => {
                        if !worker_param_is_safe(value, self_sym, param_idx, pname, fn_arity, calls)
                        {
                            return false;
                        }
                        if name == pname {
                            return true;
                        }
                    }
                    SpecStmt::Assign(t, value) => {
                        if t == pname
                            || !worker_param_is_safe(
                                value, self_sym, param_idx, pname, fn_arity, calls,
                            )
                        {
                            return false;
                        }
                    }
                    SpecStmt::Expr(v) => {
                        if !worker_param_is_safe(v, self_sym, param_idx, pname, fn_arity, calls) {
                            return false;
                        }
                    }
                    SpecStmt::Fun { .. } => return false,
                }
            }
            worker_param_is_safe(tail, self_sym, param_idx, pname, fn_arity, calls)
        }
        SpecExprKind::Match(s, arms) => {
            worker_param_is_safe(s, self_sym, param_idx, pname, fn_arity, calls)
                && arms.iter().all(|a| {
                    let mut b = BTreeSet::new();
                    collect_pat_binders(&a.pat, &mut b);
                    b.contains(pname)
                        || (a.guard.as_ref().is_none_or(|g| {
                            worker_param_is_safe(g, self_sym, param_idx, pname, fn_arity, calls)
                        }) && worker_param_is_safe(
                            &a.body, self_sym, param_idx, pname, fn_arity, calls,
                        ))
                })
        }
        SpecExprKind::Lambda { .. } | SpecExprKind::Handle(_) => !expr_mentions_local(expr, pname),
        _ => {
            let mut ok = true;
            for_each_child(expr, &mut |child| {
                if ok && !worker_param_is_safe(child, self_sym, param_idx, pname, fn_arity, calls) {
                    ok = false;
                }
            });
            ok
        }
    }
}

fn reaches_target(
    start: &SymbolId,
    target: &SymbolId,
    edges: &BTreeMap<SymbolId, BTreeSet<SymbolId>>,
) -> bool {
    let mut visited = BTreeSet::new();
    let mut stack: Vec<&SymbolId> = edges.get(start).map_or_default(|s| s.iter().collect());
    while let Some(cur) = stack.pop() {
        if cur == target {
            return true;
        }
        if visited.insert(cur)
            && let Some(nexts) = edges.get(cur)
        {
            stack.extend(nexts.iter());
        }
    }
    false
}

fn extract_def_signature(def: &SpecializedDef) -> (usize, Vec<Option<TypeRef>>, Option<TypeRef>) {
    if let SpecExprKind::Lambda { params, body } = &def.body.kind {
        let (ftys, fret) = def
            .ty
            .as_ref()
            .map_or((Vec::new(), None), |t| split_fun_ty(t, params.len()));
        let ptys = params
            .iter()
            .enumerate()
            .map(|(i, p)| rep_type(&p.rep).or_else(|| ftys.get(i).cloned()))
            .collect();
        (params.len(), ptys, body.ty.clone().or(fret))
    } else {
        (0, Vec::new(), def.ty.clone())
    }
}

fn looks_like_closure_factory(expr: &SpecExpr) -> bool {
    let SpecExprKind::Lambda { body, .. } = &strip_lift(expr).kind else {
        return false;
    };
    let inner = strip_lift(body);
    matches!(&inner.kind, SpecExprKind::If(..) | SpecExprKind::Match(..)) && is_fun_expr(inner)
}
