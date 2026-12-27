//! Target-neutral IR materialization of approved dead-version transient
//! collection sessions (`#2563`).
//!
//! Rewrites approved `List.fold_left` / `List.fold_right`, `let mut` loops,
//! `let` chains, nested update pipelines, and self-tail-recursive loops into
//! explicit `$transient.<coll>_{begin,insert,remove,modify,add,freeze}` calls
//! while preserving exact Flick operand evaluation order and unwind safety.

use std::collections::{BTreeMap, HashMap};

use crate::Known;
use crate::ir::{
    Exports, Expr, ExprKind, Initialization, Item, ItemKind, Lit, Module, Pat, Span, Stage, Stmt,
    TypeRef,
};
use crate::tail::{Callee, Target, target as tail_target};

use super::session::{SessionMarker, TRANSIENT_MODULE};
use super::{
    CollectionKind, TransientCaps, TransientPlan, TransientStats, analyze_module, expr_key,
};

/// Result of materializing approved transient sessions in an expression or module.
#[derive(Debug, Clone)]
pub struct MaterializeResult {
    pub changed: bool,
    pub stats: TransientStats,
}

#[derive(Clone)]
pub(super) struct ActiveMut {
    pub(super) sess_name: String,
    pub(super) collection: CollectionKind,
    pub(super) var_ty: Option<TypeRef>,
    pub(super) end_stmt_idx: Option<usize>,
}

pub(super) struct Rewriter<'a> {
    pub(super) module_name: &'a str,
    pub(super) builtins: &'a [&'a Module],
    pub(super) lang: &'a Known<'a>,
    pub(super) plan: &'a TransientPlan,
    pub(super) fresh: &'a mut usize,
    pub(super) changed: bool,
    pub(super) active_muts: HashMap<String, ActiveMut>,
}

/// Materializes all approved transient sessions inside a single top-level value
/// expression (`owner_module`, optional `owner_name` for self-tail loops).
#[must_use]
pub fn materialize_expr(
    expr: &Expr,
    owner_module: &str,
    owner_name: Option<&str>,
    builtins: &[&Module],
    lang: &Known<'_>,
    caps: TransientCaps,
    fresh: &mut usize,
) -> Option<(Expr, TransientStats)> {
    if caps.is_empty() {
        return None;
    }
    let stub = Module {
        name: owner_module.to_owned(),
        items: vec![Item {
            kind: ItemKind::Value {
                name: owner_name.unwrap_or("$anon").to_owned(),
                type_params: Vec::new(),
                dicts: Vec::new(),
                dict_constraints: Vec::new(),
                ty: expr.ty.clone(),
                inline: None,
                optimize: None,
                body: expr.clone(),
            },
            span: expr.span,
        }],
        types: Vec::new(),
        preambles: Vec::new(),
        labels: BTreeMap::new(),
        initialization: Initialization::default(),
        records: BTreeMap::new(),
        package: None,
        exports: Exports::default(),
        builtin: false,
    };
    let plan = analyze_module(&stub, builtins, lang, caps);
    if plan.stats.total_sessions() == 0 {
        return None;
    }
    let ItemKind::Value { body, .. } = &stub.items[0].kind else {
        unreachable!();
    };
    let mut rw = Rewriter {
        module_name: owner_module,
        builtins,
        lang,
        plan: &plan,
        fresh,
        changed: false,
        active_muts: HashMap::new(),
    };
    let out = if let Some(name) = owner_name
        && let ExprKind::Lambda { params, body: lam } = &body.kind
        && let Some(tplan) = plan.tail_loops.get(&expr_key(lam)).cloned()
    {
        let target = tail_target(owner_module, name);
        let rewritten_body = rw.emit_tail_session(lam, target, params, &tplan);
        Expr::with_ty(
            ExprKind::Lambda {
                params: params.clone(),
                body: Box::new(rewritten_body),
            },
            body.span,
            body.ty.clone(),
        )
    } else {
        rw.rewrite_expr(body)
    };
    rw.changed.then_some((out, plan.stats))
}

/// Materializes all approved transient sessions across every optimizable item
/// in `module` in place.
pub fn materialize_module(
    module: &mut Module,
    builtins: &[&Module],
    lang: &Known<'_>,
    caps: TransientCaps,
    fresh: &mut usize,
) -> MaterializeResult {
    if caps.is_empty() {
        return MaterializeResult {
            changed: false,
            stats: TransientStats::default(),
        };
    }
    let plan = analyze_module(module, builtins, lang, caps);
    if plan.stats.total_sessions() == 0 {
        return MaterializeResult {
            changed: false,
            stats: plan.stats,
        };
    }
    let module_name = module.name.clone();
    let mut rw = Rewriter {
        module_name: &module_name,
        builtins,
        lang,
        plan: &plan,
        fresh,
        changed: false,
        active_muts: HashMap::new(),
    };
    let mut new_bodies: Vec<(usize, Expr)> = Vec::new();
    let mut new_methods: Vec<(usize, usize, Expr)> = Vec::new();
    for (idx, item) in module.items.iter().enumerate() {
        if !item.allows_optimization() {
            continue;
        }
        match &item.kind {
            ItemKind::Value {
                name, dicts, body, ..
            } => {
                let rewritten = if dicts.is_empty()
                    && let ExprKind::Lambda { params, body: lam } = &body.kind
                    && let Some(tplan) = plan.tail_loops.get(&expr_key(lam)).cloned()
                {
                    let target = tail_target(&module_name, name);
                    let next_lam = rw.emit_tail_session(lam, target, params, &tplan);
                    Expr::with_ty(
                        ExprKind::Lambda {
                            params: params.clone(),
                            body: Box::new(next_lam),
                        },
                        body.span,
                        body.ty.clone(),
                    )
                } else {
                    rw.rewrite_expr(body)
                };
                new_bodies.push((idx, rewritten));
            }
            ItemKind::Destructure { body, .. } => {
                new_bodies.push((idx, rw.rewrite_expr(body)));
            }
            ItemKind::Instance { methods, .. } => {
                for (midx, (_, m)) in methods.iter().enumerate() {
                    new_methods.push((idx, midx, rw.rewrite_expr(m)));
                }
            }
            ItemKind::Foreign(_) | ItemKind::Constructor(_) | ItemKind::Service { .. } => {}
        }
    }
    let changed = rw.changed;
    for (idx, expr) in new_bodies {
        match &mut module.items[idx].kind {
            ItemKind::Value { body, .. } | ItemKind::Destructure { body, .. } => *body = expr,
            _ => {}
        }
    }
    for (idx, midx, expr) in new_methods {
        if let ItemKind::Instance { methods, .. } = &mut module.items[idx].kind {
            methods[midx].1 = expr;
        }
    }
    MaterializeResult {
        changed,
        stats: plan.stats,
    }
}

impl Rewriter<'_> {
    pub(super) fn next_name(&mut self, prefix: &str) -> String {
        let id = *self.fresh;
        *self.fresh += 1;
        format!("$ts_{prefix}_{id}")
    }

    pub(super) fn rewrite_stmt(&mut self, stmt: &Stmt) -> Stmt {
        match stmt {
            Stmt::Let {
                pat,
                value,
                binder_types,
            } => Stmt::Let {
                pat: pat.clone(),
                value: self.rewrite_expr(value),
                binder_types: binder_types.clone(),
            },
            Stmt::Var { name, ty, value } => Stmt::Var {
                name: name.clone(),
                ty: ty.clone(),
                value: self.rewrite_expr(value),
            },
            Stmt::Assign(lhs, rhs) => Stmt::Assign(lhs.clone(), self.rewrite_expr(rhs)),
            Stmt::Expr(e) => Stmt::Expr(self.rewrite_expr(e)),
            Stmt::Fun {
                name,
                rec,
                type_params,
                dicts,
                dict_constraints,
                ty,
                value,
            } => {
                let next_val = if *rec
                    && dicts.is_empty()
                    && let ExprKind::Lambda { params, body } = &value.kind
                    && let Some(tplan) = self.plan.tail_loops.get(&expr_key(body)).cloned()
                {
                    let target = Target {
                        callee: Callee::Local(name.clone()),
                        dicts: Vec::new(),
                    };
                    let rewritten_body = self.emit_tail_session(body, target, params, &tplan);
                    Expr::with_ty(
                        ExprKind::Lambda {
                            params: params.clone(),
                            body: Box::new(rewritten_body),
                        },
                        value.span,
                        value.ty.clone(),
                    )
                } else {
                    self.rewrite_expr(value)
                };
                Stmt::Fun {
                    name: name.clone(),
                    rec: *rec,
                    type_params: type_params.clone(),
                    dicts: dicts.clone(),
                    dict_constraints: dict_constraints.clone(),
                    ty: ty.clone(),
                    value: next_val,
                }
            }
        }
    }

    pub(super) fn rewrite_block(&mut self, block_expr: &Expr, stmts: &[Stmt], res: &Expr) -> Expr {
        let block_key = expr_key(block_expr);
        let mut out_stmts: Vec<Stmt> = Vec::with_capacity(stmts.len());
        let mut block_active: Vec<(String, ActiveMut)> = Vec::new();
        let mut pending_result_chain: Option<(String, CollectionKind, String)> = None;
        let mut idx = 0usize;

        while idx < stmts.len() {
            self.finish_ended_muts(idx, block_expr.span, &mut block_active, &mut out_stmts);

            if let Some(cplan) = self.plan.let_chains.get(&(block_key, idx)).cloned() {
                let (next_idx, tail_sess) =
                    self.emit_let_chain(stmts, &cplan, &mut out_stmts, block_expr.span);
                pending_result_chain = tail_sess;
                idx = next_idx;
                continue;
            }

            if let Stmt::Var { name, ty, value } = &stmts[idx]
                && let Some(mplan) = self.plan.let_muts.get(&(block_key, name.clone())).cloned()
                && mplan.var_idx == idx
            {
                let sess_name = self.next_name("sess");
                let init_val = self.rewrite_expr(value);
                let begin_call = marker_call(
                    SessionMarker::begin(mplan.collection),
                    vec![init_val],
                    value.span,
                    None,
                );
                out_stmts.push(let_bind(&sess_name, begin_call));
                let active = ActiveMut {
                    sess_name,
                    collection: mplan.collection,
                    var_ty: ty.clone().or_else(|| value.ty.clone()),
                    end_stmt_idx: mplan.end_stmt_idx,
                };
                self.active_muts.insert(name.clone(), active.clone());
                block_active.push((name.clone(), active));
                self.changed = true;
                idx += 1;
                continue;
            }

            if let Some(rewritten) = self.try_rewrite_active_mut_stmt(&stmts[idx]) {
                out_stmts.extend(rewritten);
                idx += 1;
                continue;
            }

            out_stmts.push(self.rewrite_stmt(&stmts[idx]));
            idx += 1;
        }

        for (name, active) in block_active.drain(..) {
            if self.active_muts.remove(&name).is_some() {
                out_stmts.push(freeze_to_var(&name, &active, block_expr.span));
            }
        }

        let next_res = if let Some((sess_name, coll, last_name)) = pending_result_chain {
            let mut step_stmts = Vec::new();
            self.emit_linear_step(&sess_name, coll, res, &last_name, false, &mut step_stmts);
            out_stmts.extend(step_stmts);
            marker_call(
                SessionMarker::freeze(coll),
                vec![local_expr(&sess_name, res.span)],
                res.span,
                res.ty.as_ref(),
            )
        } else {
            self.rewrite_expr(res)
        };

        Expr::with_ty(
            ExprKind::Block(out_stmts, Box::new(next_res)),
            block_expr.span,
            block_expr.ty.clone(),
        )
    }

    fn finish_ended_muts(
        &mut self,
        idx: usize,
        span: Span,
        block_active: &mut Vec<(String, ActiveMut)>,
        out_stmts: &mut Vec<Stmt>,
    ) {
        let mut i = 0;
        while i < block_active.len() {
            if block_active[i].1.end_stmt_idx == Some(idx) {
                let (name, active) = block_active.remove(i);
                self.active_muts.remove(&name);
                out_stmts.push(freeze_to_var(&name, &active, span));
            } else {
                i += 1;
            }
        }
    }
}

pub(super) fn freeze_to_var(name: &str, active: &ActiveMut, span: Span) -> Stmt {
    Stmt::Var {
        name: name.to_owned(),
        ty: active.var_ty.clone(),
        value: marker_call(
            SessionMarker::freeze(active.collection),
            vec![local_expr(&active.sess_name, span)],
            span,
            active.var_ty.as_ref(),
        ),
    }
}

pub(super) fn marker_call(
    marker: SessionMarker,
    args: Vec<Expr>,
    span: Span,
    ty: Option<&TypeRef>,
) -> Expr {
    let mut cur = Expr::new(
        ExprKind::Global {
            module: TRANSIENT_MODULE.to_owned(),
            name: marker.symbol().to_owned(),
            type_args: Vec::new(),
        },
        span,
    );
    let last = args.len().saturating_sub(1);
    for (idx, arg) in args.into_iter().enumerate() {
        let res_ty = if idx == last { ty.cloned() } else { None };
        cur = Expr::with_ty(
            ExprKind::App {
                func: Box::new(cur),
                arg: Box::new(arg),
                stage: Stage::Pure,
                arg_first: false,
            },
            span,
            res_ty,
        );
    }
    cur
}

pub(super) fn local_expr(name: &str, span: Span) -> Expr {
    Expr::new(ExprKind::Local(name.to_owned()), span)
}

pub(super) fn unit_expr(span: Span) -> Expr {
    Expr::new(ExprKind::Lit(Lit::Unit), span)
}

pub(super) fn let_bind(name: &str, value: Expr) -> Stmt {
    Stmt::Let {
        pat: Pat::Bind(name.to_owned()),
        value,
        binder_types: Vec::new(),
    }
}

pub(super) fn let_bind_typed(name: &str, value: Expr, ty: Option<TypeRef>) -> Stmt {
    let binder_types = ty.map_or_else(Vec::new, |t| vec![(name.to_owned(), t)]);
    Stmt::Let {
        pat: Pat::Bind(name.to_owned()),
        value,
        binder_types,
    }
}
