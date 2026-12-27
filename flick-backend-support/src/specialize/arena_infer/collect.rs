//! AST expression/block/application/pattern collection pass for
//! [`FnAnalyzer`] (`#2564`).

use std::collections::BTreeSet;

use flick_ir::BinOp;

use super::ArenaSkipReason;
use super::analyze::{FnAnalyzer, LocalInfo};
use super::walk::{
    classify_alloc, collect_free_vars, collect_pat_names, expr_id, flatten_app,
    is_borrowing_foreign, is_slice_copying_foreign, strip_lifts,
};
use crate::specialize::{SpecExpr, SpecExprKind, SpecPat, SpecStmt};

impl FnAnalyzer<'_> {
    #[expect(
        clippy::too_many_lines,
        reason = "intra-procedural AST walk collecting allocation sites, scopes, and escape constraints"
    )]
    pub(super) fn walk_expr(
        &mut self,
        expr: &SpecExpr,
        scope_id: usize,
        escape_ctx: Option<ArenaSkipReason>,
        binding_hint: Option<String>,
    ) {
        match &expr.kind {
            SpecExprKind::Local(name) => {
                if let Some(lid) = self.lookup_local(name) {
                    self.locals[lid].uses += 1;
                    if let Some(reason) = escape_ctx
                        && self.locals[lid].self_escape.is_none()
                    {
                        self.locals[lid].self_escape = Some(reason);
                    }
                }
            }
            SpecExprKind::Lift(inner, _)
            | SpecExprKind::Box { expr: inner, .. }
            | SpecExprKind::Unbox { expr: inner, .. } => {
                self.walk_expr(inner, scope_id, escape_ctx, binding_hint);
            }
            SpecExprKind::Not(e) | SpecExprKind::Neg(_, e) | SpecExprKind::Ignore(e) => {
                self.walk_expr(e, scope_id, None, None);
            }
            SpecExprKind::FieldOffset { record, .. }
            | SpecExprKind::FieldByLabel { record, .. } => {
                self.walk_expr(record, scope_id, None, None);
                if let Some(reason) = escape_ctx {
                    let rec = strip_lifts(record);
                    if let SpecExprKind::Local(name) = &rec.kind
                        && let Some(lid) = self.lookup_local(name)
                        && self.locals[lid].field_escape.is_none()
                    {
                        self.locals[lid].field_escape = Some(reason);
                    } else if let Some(&cidx) = self.cand_index.get(&expr_id(rec))
                        && self.candidates[cidx].field_escape.is_none()
                    {
                        self.candidates[cidx].field_escape = Some(reason);
                    }
                }
            }
            SpecExprKind::Binary(BinOp::Concat, l, r) => {
                self.walk_expr(l, scope_id, None, None);
                self.walk_expr(r, scope_id, None, None);
                self.register_candidate(expr, binding_hint, scope_id, escape_ctx, &[]);
            }
            SpecExprKind::Binary(BinOp::ListConcat, l, r) => {
                self.walk_expr(l, scope_id, None, None);
                self.walk_expr(r, scope_id, None, None);
                if let Some(reason) = escape_ctx {
                    for side in [l.as_ref(), r.as_ref()] {
                        if let SpecExprKind::Local(n) = &strip_lifts(side).kind
                            && let Some(lid) = self.lookup_local(n)
                            && self.locals[lid].field_escape.is_none()
                        {
                            self.locals[lid].field_escape = Some(reason);
                        }
                    }
                }
            }
            SpecExprKind::Binary(_, l, r) => {
                self.walk_expr(l, scope_id, None, None);
                self.walk_expr(r, scope_id, None, None);
            }
            SpecExprKind::Tuple(es) | SpecExprKind::List(es) => {
                for e in es {
                    self.walk_expr(e, scope_id, escape_ctx, None);
                }
                let refs: Vec<&SpecExpr> = es.iter().collect();
                self.register_candidate(expr, binding_hint, scope_id, escape_ctx, &refs);
            }
            SpecExprKind::Record { fields, .. } => {
                for (_, e) in fields {
                    self.walk_expr(e, scope_id, escape_ctx, None);
                }
                let refs: Vec<&SpecExpr> = fields.iter().map(|(_, e)| e).collect();
                self.register_candidate(expr, binding_hint, scope_id, escape_ctx, &refs);
            }
            SpecExprKind::RecordOverlay(l, r) => {
                self.walk_expr(l, scope_id, escape_ctx, None);
                self.walk_expr(r, scope_id, escape_ctx, None);
            }
            SpecExprKind::UpdateOffset { record, fields } => {
                self.walk_expr(record, scope_id, escape_ctx, None);
                for (_, _, _, e) in fields {
                    self.walk_expr(e, scope_id, escape_ctx, None);
                }
            }
            SpecExprKind::UpdateByLabel { record, fields } => {
                self.walk_expr(record, scope_id, escape_ctx, None);
                for (_, e) in fields {
                    self.walk_expr(e, scope_id, escape_ctx, None);
                }
            }
            SpecExprKind::If(c, t, e) => {
                self.walk_expr(c, scope_id, None, None);
                self.walk_expr(t, scope_id, escape_ctx, None);
                self.walk_expr(e, scope_id, escape_ctx, None);
            }
            SpecExprKind::Block(stmts, tail) => {
                let saved_env = self.env.clone();
                self.walk_block(stmts, tail, scope_id, escape_ctx);
                self.env = saved_env;
            }
            SpecExprKind::Match(scrut, arms) => {
                self.walk_expr(scrut, scope_id, None, None);
                let mut scrut_locals = Vec::new();
                let mut scrut_allocs = Vec::new();
                let mut scrut_ext = false;
                self.collect_value_sources(
                    scrut,
                    &mut scrut_locals,
                    &mut scrut_allocs,
                    &mut scrut_ext,
                );
                let _ = scrut_ext;
                let direct_scrut_local = match &strip_lifts(scrut).kind {
                    SpecExprKind::Local(n) => self.lookup_local(n),
                    _ => None,
                };
                for arm in arms {
                    let saved_env = self.env.clone();
                    self.bind_match_pat(
                        &arm.pat,
                        direct_scrut_local,
                        &scrut_locals,
                        &scrut_allocs,
                        scope_id,
                    );
                    if let Some(g) = &arm.guard {
                        self.walk_expr(g, scope_id, None, None);
                    }
                    self.walk_expr(&arm.body, scope_id, escape_ctx, None);
                    self.env = saved_env;
                }
            }
            SpecExprKind::App { .. } => {
                self.walk_app(expr, scope_id, escape_ctx, binding_hint);
            }
            SpecExprKind::Lambda { params, body } => {
                let mut bound = BTreeSet::new();
                for p in params {
                    let mut names = Vec::new();
                    collect_pat_names(&p.pat, &mut names);
                    bound.extend(names);
                }
                let mut free = BTreeSet::new();
                collect_free_vars(body, &bound, &mut free);
                for name in free {
                    self.mark_local_self_escape(&name, ArenaSkipReason::EscapesCapture);
                }
                let saved_env = self.env.clone();
                for name in &bound {
                    self.env.remove(name);
                }
                self.walk_expr(body, scope_id, Some(ArenaSkipReason::EscapesCapture), None);
                self.env = saved_env;
            }
            SpecExprKind::Loop { condition, body } => {
                self.walk_expr(condition, scope_id, None, None);
                let loop_scope = self.push_loop_scope(scope_id, expr_id(expr));
                self.walk_expr(body, loop_scope, None, None);
            }
            SpecExprKind::ControlLoop {
                condition, body, ..
            } => {
                if let Some(c) = condition {
                    self.walk_expr(c, scope_id, None, None);
                }
                let loop_scope = self.push_loop_scope(scope_id, expr_id(expr));
                self.walk_expr(body, loop_scope, None, None);
            }
            SpecExprKind::LoopExit { value: Some(v), .. } => {
                self.walk_expr(v, scope_id, Some(ArenaSkipReason::EscapesReturn), None);
            }
            SpecExprKind::Each {
                stop,
                source,
                pat,
                body,
                ..
            } => {
                if let Some(s) = stop {
                    self.walk_expr(s, scope_id, None, None);
                }
                self.walk_expr(source, scope_id, None, None);
                let loop_scope = self.push_loop_scope(scope_id, expr_id(expr));
                let saved_env = self.env.clone();
                let mut names = Vec::new();
                collect_pat_names(pat, &mut names);
                for n in names {
                    self.define_local(LocalInfo {
                        name: n,
                        scope_id: loop_scope,
                        may_be_external: true,
                        ..LocalInfo::default()
                    });
                }
                self.walk_expr(body, loop_scope, None, None);
                self.env = saved_env;
            }
            _ => {}
        }
    }

    fn walk_block(
        &mut self,
        stmts: &[SpecStmt],
        tail: &SpecExpr,
        scope_id: usize,
        escape_ctx: Option<ArenaSkipReason>,
    ) {
        for stmt in stmts {
            match stmt {
                SpecStmt::Let { pat, value, .. } => {
                    let hint = match pat {
                        SpecPat::Bind(n) => Some(n.clone()),
                        _ => None,
                    };
                    self.walk_expr(value, scope_id, None, hint);
                    let val_inner = strip_lifts(value);
                    let direct_alloc = self
                        .cand_index
                        .contains_key(&expr_id(val_inner))
                        .then(|| expr_id(val_inner));
                    let mut alias_locals = Vec::new();
                    let mut alias_allocs = Vec::new();
                    let mut may_be_external = false;
                    if direct_alloc.is_none() {
                        self.collect_value_sources(
                            val_inner,
                            &mut alias_locals,
                            &mut alias_allocs,
                            &mut may_be_external,
                        );
                    }
                    match pat {
                        SpecPat::Bind(name) => {
                            let lid = self.define_local(LocalInfo {
                                name: name.clone(),
                                scope_id,
                                alloc_node: direct_alloc,
                                alias_locals,
                                alias_allocs,
                                may_be_external,
                                ..LocalInfo::default()
                            });
                            if let Some(nid) = direct_alloc {
                                let cidx = self.cand_index[&nid];
                                self.candidates[cidx].bound_local = Some(lid);
                            }
                        }
                        other => {
                            if let Some(nid) = direct_alloc {
                                alias_allocs.push((nid, false));
                            }
                            let direct_lid = match &val_inner.kind {
                                SpecExprKind::Local(n) => self.lookup_local(n),
                                _ => None,
                            };
                            self.bind_match_pat(
                                other,
                                direct_lid,
                                &alias_locals,
                                &alias_allocs,
                                scope_id,
                            );
                        }
                    }
                }
                SpecStmt::Var { name, value, .. } => {
                    self.walk_expr(
                        value,
                        scope_id,
                        Some(ArenaSkipReason::EscapesMutableStore),
                        None,
                    );
                    self.define_local(LocalInfo {
                        name: name.clone(),
                        scope_id,
                        may_be_external: true,
                        ..LocalInfo::default()
                    });
                }
                SpecStmt::Assign(target, value) => {
                    let target_scope = self
                        .lookup_local(target)
                        .map_or(0, |lid| self.locals[lid].scope_id);
                    let reason = if scope_id == target_scope {
                        ArenaSkipReason::EscapesMutableStore
                    } else {
                        ArenaSkipReason::UnboundedGrowth
                    };
                    self.walk_expr(value, scope_id, Some(reason), None);
                }
                SpecStmt::Fun { name, value, .. } => {
                    self.walk_expr(value, scope_id, Some(ArenaSkipReason::EscapesCapture), None);
                    self.define_local(LocalInfo {
                        name: name.clone(),
                        scope_id,
                        may_be_external: true,
                        ..LocalInfo::default()
                    });
                }
                SpecStmt::Expr(value) => self.walk_expr(value, scope_id, None, None),
            }
        }
        self.walk_expr(tail, scope_id, escape_ctx, None);
    }

    fn walk_app(
        &mut self,
        expr: &SpecExpr,
        scope_id: usize,
        escape_ctx: Option<ArenaSkipReason>,
        binding_hint: Option<String>,
    ) {
        let (head, args) = flatten_app(expr);
        match &head.kind {
            SpecExprKind::Construct { .. } => {
                for a in &args {
                    self.walk_expr(a, scope_id, escape_ctx, None);
                }
                self.register_candidate(expr, binding_hint, scope_id, escape_ctx, &args);
            }
            SpecExprKind::CallDirect { target, dicts } => {
                if !dicts.is_empty() {
                    for a in &args {
                        self.walk_expr(
                            a,
                            scope_id,
                            Some(ArenaSkipReason::SuspendingOrEffectful),
                            None,
                        );
                    }
                    return;
                }
                let target_borrows = self.borrows.get(target);
                let tail_tco_risk = escape_ctx.is_some() && self.target_reaches_self(target);
                for (idx, a) in args.iter().enumerate() {
                    let borrows_arg = !tail_tco_risk
                        && target_borrows
                            .and_then(|v| v.get(idx))
                            .copied()
                            .unwrap_or(false);
                    let arg_esc = (!borrows_arg).then_some(ArenaSkipReason::EscapesReturn);
                    self.walk_expr(a, scope_id, arg_esc, None);
                }
            }
            SpecExprKind::CallForeign { module, name, .. } => {
                let borrows_args = is_borrowing_foreign(module, name);
                let arg_esc = (!borrows_args).then_some(ArenaSkipReason::EscapesForeign);
                for a in &args {
                    self.walk_expr(a, scope_id, arg_esc, None);
                }
                if is_slice_copying_foreign(module, name) && escape_ctx.is_some() {
                    self.slice_promotions += 1;
                }
                if classify_alloc(expr).is_some() {
                    self.register_candidate(expr, binding_hint, scope_id, escape_ctx, &[]);
                }
            }
            _ => {
                self.walk_expr(head, scope_id, None, None);
                for a in &args {
                    self.walk_expr(a, scope_id, Some(ArenaSkipReason::EscapesForeign), None);
                }
            }
        }
    }

    fn bind_match_pat(
        &mut self,
        pat: &SpecPat,
        direct_scrut: Option<usize>,
        scrut_locals: &[(usize, bool)],
        scrut_allocs: &[(usize, bool)],
        scope_id: usize,
    ) {
        match pat {
            SpecPat::Bind(name) => {
                self.define_local(LocalInfo {
                    name: name.clone(),
                    scope_id,
                    alias_locals: scrut_locals.iter().map(|&(l, _)| (l, true)).collect(),
                    alias_allocs: scrut_allocs.iter().map(|&(a, _)| (a, true)).collect(),
                    may_be_external: true,
                    ..LocalInfo::default()
                });
            }
            SpecPat::As(inner, name) => {
                self.define_local(LocalInfo {
                    name: name.clone(),
                    scope_id,
                    alias_locals: scrut_locals.to_vec(),
                    alias_allocs: scrut_allocs.to_vec(),
                    may_be_external: true,
                    ..LocalInfo::default()
                });
                self.bind_match_pat(inner, direct_scrut, scrut_locals, scrut_allocs, scope_id);
            }
            SpecPat::List(elems, rest) => {
                for p in elems {
                    self.bind_match_pat(p, direct_scrut, scrut_locals, scrut_allocs, scope_id);
                }
                if let Some(rest_pat) = rest {
                    let mut rest_names = Vec::new();
                    collect_pat_names(rest_pat, &mut rest_names);
                    for rn in rest_names {
                        self.define_local(LocalInfo {
                            name: rn,
                            scope_id,
                            tail_slice_of: direct_scrut,
                            alias_locals: scrut_locals.to_vec(),
                            alias_allocs: scrut_allocs.to_vec(),
                            may_be_external: true,
                            ..LocalInfo::default()
                        });
                    }
                }
            }
            SpecPat::Tuple(ps) | SpecPat::Con { args: ps, .. } | SpecPat::Or(ps) => {
                for p in ps {
                    self.bind_match_pat(p, direct_scrut, scrut_locals, scrut_allocs, scope_id);
                }
            }
            SpecPat::Record { fields, .. } => {
                for (_, _, p) in fields {
                    self.bind_match_pat(p, direct_scrut, scrut_locals, scrut_allocs, scope_id);
                }
            }
            SpecPat::Wild | SpecPat::Lit(_) => {}
        }
    }
}
