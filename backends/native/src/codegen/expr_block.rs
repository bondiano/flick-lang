//! Lexical block, statement, shadowing, and non-escaping closure SROA lowering for `FnLower`.

use std::collections::{BTreeMap, BTreeSet};

use flick_backend_support::specialize::{
    SpecExpr, SpecExprKind, SpecParam, SpecPat, SpecStmt, ValueRep,
};

use super::CodegenError;
use super::closure::{lower_direct_lambda, lower_direct_lambda_named, lower_lambda_named};
use super::escape::closure_escapes_in_block;
use super::expr::{FnLower, expand_direct_closure_captures};
use super::numeric::LlvmVal;
use super::ownership::{compute_block_liveness, emit_release_val};
use super::pattern::collect_pat_binders;
use super::types::{LlvmType, llvm_type_of_rep_unboxed};

impl FnLower<'_> {
    #[expect(
        clippy::too_many_lines,
        reason = "block statement loop coordinating SROA closures, shadowing, liveness, and var scopes"
    )]
    pub(super) fn lower_block_impl(
        &mut self,
        stmts: &[SpecStmt],
        tail: &SpecExpr,
        live_after: &BTreeSet<String>,
        tail_ret: Option<LlvmType>,
    ) -> Result<LlvmVal, CodegenError> {
        if stmts.is_empty() {
            return if let Some(expected_ret) = tail_ret {
                self.lower_tail(tail, expected_ret)?;
                Ok(LlvmVal::new(expected_ret, expected_ret.zero_lit()))
            } else if self.direct_closures.is_empty() {
                self.lower_expr_live(tail, live_after)
            } else {
                let mut tail_live = live_after.clone();
                expand_direct_closure_captures(&mut tail_live, &self.direct_closures);
                self.lower_expr_live(tail, &tail_live)
            };
        }
        let saved_locals = self.locals.clone();
        let saved_direct = self.direct_closures.clone();
        let saved_vars = self.vars.clone();
        let saved_boxed_vars = self.boxed_vars.clone();
        let saved_dense = self.dense_scope.clone();
        let saved_arena_locals = self.arena_locals.clone();
        let saved_schemas = self.local_schemas.clone();
        let saved_codecs = self.local_codecs.clone();
        let saved_lam_abis = self.local_lambda_abis.clone();
        let mut shadowed_owned: BTreeMap<String, LlvmVal> = BTreeMap::new();
        let mut block_locals: Vec<String> = Vec::new();
        let mut early_dropped_vars: BTreeSet<String> = BTreeSet::new();
        self.var_scopes.push(Vec::new());

        let stmt_liveness = compute_block_liveness(stmts, tail, live_after, &self.direct_closures);

        for (idx, stmt) in stmts.iter().enumerate() {
            let after_stmt = &stmt_liveness[idx];
            // Check for non-escaping local closure binding (`let f = \...` or `fun f = \...`).
            let direct_lambda = match stmt {
                SpecStmt::Let {
                    pat: SpecPat::Bind(name),
                    value,
                    ..
                } => match flatten_local_lambda(value) {
                    Some((params, body))
                        if !closure_escapes_in_block(
                            name,
                            params.len(),
                            &stmts[idx + 1..],
                            tail,
                        ) =>
                    {
                        Some((name.clone(), false, params, body, value))
                    }
                    _ => None,
                },
                SpecStmt::Fun {
                    name,
                    rec,
                    dicts,
                    value,
                    ..
                } if dicts.is_empty() => match flatten_local_lambda(value) {
                    Some((params, body))
                        if !closure_escapes_in_block(
                            name,
                            params.len(),
                            &stmts[idx + 1..],
                            tail,
                        ) && (!*rec
                            || !closure_escapes_in_block(name, params.len(), &[], body)) =>
                    {
                        Some((name.clone(), *rec, params, body, value))
                    }
                    _ => None,
                },
                _ => None,
            };

            if let Some((name, is_rec, params, body, whole)) = direct_lambda {
                let dc = if is_rec {
                    lower_direct_lambda_named(self, Some(&name), &params, body, whole)?
                } else {
                    lower_direct_lambda(self, &params, body, whole)?
                };
                self.direct_closures.insert(name, dc);
                // Recompute nothing needed for captures: `compute_block_liveness` below uses
                // exact `after_stmt` expanded on demand for remaining statements.
                continue;
            }

            // Recompute exact live_after for this statement taking newly registered
            // `direct_closures` captures into account.
            let mut expanded_after;
            let exact_after: &BTreeSet<String> = if self.direct_closures.is_empty() {
                after_stmt
            } else {
                expanded_after = after_stmt.clone();
                expand_direct_closure_captures(&mut expanded_after, &self.direct_closures);
                &expanded_after
            };

            self.lower_stmt_live_ctx(
                stmt,
                &stmts[idx + 1..],
                tail,
                exact_after,
                live_after,
                &mut shadowed_owned,
                &mut block_locals,
            )?;
            self.track_dense_stmt(stmt);
            self.record_stmt_lambda_abi(stmt);
            if self.fw.terminated {
                let _ = self.var_scopes.pop();
                self.locals = saved_locals;
                self.direct_closures = saved_direct;
                self.vars = saved_vars;
                self.boxed_vars = saved_boxed_vars;
                self.dense_scope = saved_dense;
                self.arena_locals = saved_arena_locals;
                self.local_schemas = saved_schemas;
                self.local_codecs = saved_codecs;
                for (k, v) in shadowed_owned {
                    self.owned.insert(k, v);
                }
                let ty = tail_ret.unwrap_or_else(|| {
                    llvm_type_of_rep_unboxed(
                        self.program,
                        self.catalog,
                        &tail.rep,
                        tail.ty.as_ref(),
                    )
                });
                return Ok(LlvmVal::new(ty, ty.zero_lit()));
            }
            self.trim_owned(exact_after);
            if let Some(scope_vars) = self.var_scopes.last().cloned() {
                for vname in scope_vars {
                    if !exact_after.contains(vname.as_str())
                        && !early_dropped_vars.contains(vname.as_str())
                        && let Some((slot, ty)) = self.vars.get(&vname).cloned()
                        && ty == LlvmType::Ptr
                    {
                        self.emit_release_var_slot(&vname);
                        self.fw.emit(&format!("store ptr null, ptr {slot}"));
                        early_dropped_vars.insert(vname);
                    }
                }
            }
        }

        let res = if let Some(expected_ret) = tail_ret {
            self.lower_tail(tail, expected_ret)?;
            LlvmVal::new(expected_ret, expected_ret.zero_lit())
        } else {
            let mut tail_live = live_after.clone();
            expand_direct_closure_captures(&mut tail_live, &self.direct_closures);
            self.lower_expr_live(tail, &tail_live)?
        };

        // Release any block-local variables still owned and any `var` slots declared in this block.
        let declared_vars = self.var_scopes.pop().unwrap_or_default();
        if self.fw.terminated {
            for b in &block_locals {
                self.owned.remove(b);
            }
        } else {
            for b in block_locals.iter().rev() {
                if let Some(val) = self.owned.remove(b) {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &val);
                }
            }
            for vname in declared_vars.iter().rev() {
                self.emit_release_var_slot(vname);
            }
        }

        for (k, v) in shadowed_owned {
            self.owned.insert(k, v);
        }
        self.locals = saved_locals;
        self.direct_closures = saved_direct;
        self.vars = saved_vars;
        self.boxed_vars = saved_boxed_vars;
        self.dense_scope = saved_dense;
        self.arena_locals = saved_arena_locals;
        self.local_schemas = saved_schemas;
        self.local_codecs = saved_codecs;
        self.local_lambda_abis = saved_lam_abis;
        Ok(res)
    }

    pub(super) fn lower_stmt_live(
        &mut self,
        stmt: &SpecStmt,
        after_stmt: &BTreeSet<String>,
        after_block: &BTreeSet<String>,
        shadowed_owned: &mut BTreeMap<String, LlvmVal>,
        block_locals: &mut Vec<String>,
    ) -> Result<(), CodegenError> {
        let dummy_tail = SpecExpr {
            kind: SpecExprKind::Lit(flick_ir::Lit::Unit),
            span: flick_ir::Span::new(flick_ir::FileId::new(0), 0, 0),
            ty: None,
            rep: ValueRep::Boxed,
        };
        self.lower_stmt_live_ctx(
            stmt,
            &[],
            &dummy_tail,
            after_stmt,
            after_block,
            shadowed_owned,
            block_locals,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        clippy::too_many_lines,
        reason = "statement dispatch covering Let (with arena-local tracking), Var, Assign, Expr, and Fun"
    )]
    pub(super) fn lower_stmt_live_ctx(
        &mut self,
        stmt: &SpecStmt,
        rest_stmts: &[SpecStmt],
        block_tail: &SpecExpr,
        after_stmt: &BTreeSet<String>,
        after_block: &BTreeSet<String>,
        shadowed_owned: &mut BTreeMap<String, LlvmVal>,
        block_locals: &mut Vec<String>,
    ) -> Result<(), CodegenError> {
        match stmt {
            SpecStmt::Let { pat, value, .. } => {
                let mut binders = Vec::new();
                collect_pat_binders(pat, &mut binders);
                let mut val_live = after_stmt.clone();
                for b in &binders {
                    if !after_block.contains(*b) {
                        val_live.remove(*b);
                    }
                }
                let is_arena_rhs = self.is_arena_value_expr(value);
                if let SpecPat::Bind(name) = pat {
                    if let Some(sp) = self.resolve_schema_structural(value) {
                        self.local_schemas.insert(name.clone(), sp);
                    }
                    if let Some(cp) = self.resolve_codec_structural(value) {
                        self.local_codecs.insert(name.clone(), cp);
                    }
                }
                let val = self.lower_expr_live(value, &val_live)?;
                for b in &binders {
                    self.stash_shadowed_local(b, after_block, shadowed_owned);
                    self.arena_locals.remove(*b);
                    block_locals.push((*b).to_owned());
                }
                if is_arena_rhs && val.ty == LlvmType::Ptr {
                    match pat {
                        SpecPat::Bind(name) => {
                            self.arena_locals.insert(name.clone());
                            self.locals.insert(name.clone(), val);
                            return Ok(());
                        }
                        SpecPat::Wild => return Ok(()),
                        _ => {}
                    }
                }
                self.bind_irrefutable_pat(pat, val, value.ty.as_ref(), after_stmt, value.span)
            }
            SpecStmt::Var { name, rep, value } => {
                let val = self.lower_expr_live(value, after_stmt)?;
                let ty =
                    llvm_type_of_rep_unboxed(self.program, self.catalog, rep, value.ty.as_ref());
                let coerced = self.coerce(val, ty);
                if super::kernel_ref::var_is_captured_in_block(name, rest_stmts, block_tail) {
                    let cell = self.emit_ref_make_typed(&coerced);
                    self.stash_shadowed_local(name, after_block, shadowed_owned);
                    self.vars.remove(name);
                    self.boxed_vars.insert(name.clone(), ty);
                    block_locals.push(name.clone());
                    self.bind_local_owned(name.clone(), cell, after_stmt);
                    return Ok(());
                }
                self.boxed_vars.remove(name);
                let slot = self.fw.fresh_reg(&format!("slot_{name}"));
                self.fw.emit_alloca(&slot, &ty.ir_name());
                self.fw.emit(&format!(
                    "store {} {}, ptr {slot}",
                    ty.ir_name(),
                    coerced.repr
                ));
                self.vars.insert(name.clone(), (slot, ty));
                if let Some(scope) = self.var_scopes.last_mut() {
                    scope.push(name.clone());
                }
                Ok(())
            }
            SpecStmt::Assign(name, value) => {
                if let Some(&ty) = self.boxed_vars.get(name)
                    && let Some(cell) = self.locals.get(name).cloned()
                {
                    let mut val_live = after_stmt.clone();
                    val_live.insert(name.clone());
                    let val = self.lower_expr_live(value, &val_live)?;
                    let coerced = self.coerce(val, ty);
                    self.emit_ref_set_typed(&cell, &coerced);
                    return Ok(());
                }
                let Some((slot, ty)) = self.vars.get(name).cloned() else {
                    return Err(CodegenError::at(
                        value.span,
                        format!("assignment to unknown mutable variable `{name}`"),
                    ));
                };
                if ty == LlvmType::Ptr
                    && !self.moved_vars.contains_key(name)
                    && super::expr_borrow::count_uncond_var_uses(value, name) == Some(1)
                {
                    let cur = self.fw.fresh_reg("mvar");
                    self.fw.emit(&format!("{cur} = load ptr, ptr {slot}"));
                    self.fw.emit(&format!("store ptr null, ptr {slot}"));
                    self.moved_vars
                        .insert(name.clone(), LlvmVal::new(LlvmType::Ptr, cur));
                    let val = self.lower_expr_live(value, after_stmt)?;
                    if let Some(unconsumed) = self.moved_vars.remove(name) {
                        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &unconsumed);
                    }
                    let coerced = self.coerce(val, ty);
                    self.fw.emit(&format!(
                        "store {} {}, ptr {slot}",
                        ty.ir_name(),
                        coerced.repr
                    ));
                    return Ok(());
                }
                let val = self.lower_expr_live(value, after_stmt)?;
                let coerced = self.coerce(val, ty);
                if self.catalog.is_managed(ty) {
                    let old_reg = self.fw.fresh_reg("oldvar");
                    self.fw
                        .emit(&format!("{old_reg} = load {}, ptr {slot}", ty.ir_name()));
                    self.fw.emit(&format!(
                        "store {} {}, ptr {slot}",
                        ty.ir_name(),
                        coerced.repr
                    ));
                    let old_val = LlvmVal::new(ty, old_reg);
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &old_val);
                } else {
                    self.fw.emit(&format!(
                        "store {} {}, ptr {slot}",
                        ty.ir_name(),
                        coerced.repr
                    ));
                }
                Ok(())
            }
            SpecStmt::Expr(expr) => {
                let is_arena = self.is_arena_value_expr(expr);
                let v = self.lower_expr_live(expr, after_stmt)?;
                if !(is_arena && v.ty == LlvmType::Ptr) {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &v);
                }
                Ok(())
            }
            SpecStmt::Fun {
                name,
                rec,
                dicts,
                value,
                ..
            } => {
                let val = if !dicts.is_empty() {
                    self.lower_poly_local_fun(name, *rec, dicts, value, after_stmt)?
                } else if *rec && let Some((params, body)) = flatten_local_lambda(value) {
                    lower_lambda_named(self, Some(name), &params, body, value, after_stmt)?
                } else {
                    self.lower_expr_live(value, after_stmt)?
                };
                self.stash_shadowed_local(name, after_block, shadowed_owned);
                block_locals.push(name.clone());
                self.bind_local_owned(name.clone(), val, after_stmt);
                Ok(())
            }
        }
    }

    fn stash_shadowed_local(
        &mut self,
        name: &str,
        after_block: &BTreeSet<String>,
        shadowed_owned: &mut BTreeMap<String, LlvmVal>,
    ) {
        if let Some(old_val) = self.owned.remove(name) {
            if after_block.contains(name) || self.is_protected_outer(name) {
                shadowed_owned.entry(name.to_owned()).or_insert(old_val);
            } else {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &old_val);
            }
        }
    }

    pub(super) fn bind_local_owned(
        &mut self,
        name: String,
        val: LlvmVal,
        live_after: &BTreeSet<String>,
    ) {
        if self.catalog.is_managed(val.ty) {
            if live_after.contains(&name) {
                self.owned.insert(name.clone(), val.clone());
                self.locals.insert(name, val);
            } else {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &val);
                self.locals.insert(name, val);
            }
        } else {
            self.locals.insert(name, val);
        }
    }
}

fn flatten_local_lambda(expr: &SpecExpr) -> Option<(Vec<SpecParam>, &SpecExpr)> {
    let mut cur = expr;
    while let SpecExprKind::Box { expr: inner, .. } | SpecExprKind::Lift(inner, _) = &cur.kind {
        cur = inner;
    }
    let SpecExprKind::Lambda { params, body } = &cur.kind else {
        return None;
    };
    let mut all_params = params.clone();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    for p in &all_params {
        let mut names = Vec::new();
        collect_pat_binders(&p.pat, &mut names);
        seen.extend(names.into_iter().map(str::to_owned));
    }
    let first_stage = all_params.first().map(|p| p.stage);
    let mut tail = body.as_ref();
    while let SpecExprKind::Lambda {
        params: inner_params,
        body: inner_body,
    } = &tail.kind
    {
        if first_stage.is_some()
            && inner_params
                .first()
                .is_some_and(|p| Some(p.stage) != first_stage)
        {
            break;
        }
        let mut names = Vec::new();
        for p in inner_params {
            collect_pat_binders(&p.pat, &mut names);
        }
        if !names.iter().all(|n| seen.insert((*n).to_owned())) {
            break;
        }
        all_params.extend(inner_params.iter().cloned());
        tail = inner_body.as_ref();
    }
    Some((all_params, tail))
}
