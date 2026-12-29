//! Quantified constraint dictionary lambda lowering (`SpecDict::Lambda`) for `flick/native`.

use std::collections::{BTreeMap, BTreeSet};

use flick_backend_support::specialize::{
    SpecDict, SpecExpr, SpecExprKind, SpecParam, SpecPat, SpecStmt, ValueRep,
};
use flick_ir::{Span, Stage};

use super::CodegenError;
use super::closure::lower_lambda;
use super::expr::{FnLower, TailContext};
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_retain_val};
use super::types::LlvmType;

impl FnLower<'_> {
    pub(super) fn lower_dict_lambda(
        &mut self,
        params: &[String],
        body: &SpecDict,
        span: Span,
    ) -> Result<LlvmVal, CodegenError> {
        if params.is_empty() {
            return self.lower_spec_dict(body, &BTreeSet::new(), span);
        }
        let nested_body;
        let (p0, inner_dict): (&str, &SpecDict) = if params.len() > 1 {
            nested_body = SpecDict::Lambda {
                params: params[1..].to_vec(),
                body: Box::new(body.clone()),
            };
            (params[0].as_str(), &nested_body)
        } else {
            (params[0].as_str(), body)
        };
        let mut bound = BTreeSet::new();
        bound.insert(p0.to_owned());
        let mut free = BTreeSet::new();
        collect_free_dict_locals(inner_dict, &bound, &self.locals, &mut free);
        let mut captures = Vec::with_capacity(free.len());
        let mut cap_names = Vec::with_capacity(free.len());
        for cname in &free {
            if let Some(cv) = self.locals.get(cname).cloned() {
                let cp = self.coerce(cv, LlvmType::Ptr);
                emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &cp);
                captures.push(cp);
                cap_names.push(cname.clone());
            }
        }
        let fn_name = self.fresh_tramp_name("dlam", "<dict:lam>");
        let env_tys = vec![LlvmType::Ptr; 1 + cap_names.len()];
        let body_ir = {
            let mut sub = FnLower::new(
                self.program,
                self.specialized,
                self.sigs,
                self.tail_plan,
                self.registry,
                self.cps_plan,
                self.catalog,
                self.mw,
                self.rt,
                TailContext::None,
            );
            sub.fn_ret_ty = LlvmType::Ptr;
            sub.wasm_fail_plan = self.wasm_fail_plan;
            sub.fw.start_block("entry");
            let env_ptr = LlvmVal::new(LlvmType::Ptr, "%cl.env");
            for (idx, cname) in cap_names.iter().enumerate() {
                let loaded = sub.rt.emit_load_aggregate_field(
                    &mut sub.fw,
                    sub.catalog,
                    &env_ptr,
                    &env_tys,
                    idx + 1,
                );
                sub.locals.insert(cname.clone(), loaded);
            }
            sub.bind_param(p0.to_owned(), LlvmVal::new(LlvmType::Ptr, "%p.0"));
            let res = sub.lower_spec_dict(inner_dict, &BTreeSet::new(), span)?;
            let out = sub.coerce(res, LlvmType::Ptr);
            sub.trim_owned(&BTreeSet::new());
            sub.fw.emit_term(&format!("ret ptr {}", out.repr));
            sub.fw.body_string()
        };
        self.mw.push_function(&format!(
            "define internal ptr @{fn_name}(ptr %cl.env, ptr %p.0) {{\n{body_ir}}}"
        ));
        let entry = LlvmVal::new(LlvmType::Ptr, format!("@{fn_name}"));
        Ok(self.rt.emit_closure_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            &entry,
            &captures,
        ))
    }

    /// Lowers `SpecExprKind::Abstract(names, body)` into a closure abstracting dictionary params.
    /// Pushes dictionary abstraction past eager `If` / `Block` / `LoopExit` control flow so
    /// strict conditions, mutable snapshots, and `break`/`continue` execute immediately.
    pub(super) fn lower_abstract(
        &mut self,
        names: &[String],
        body: &SpecExpr,
        expr: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let mut raw_body = body;
        while let SpecExprKind::Box { expr: inner, .. }
        | SpecExprKind::Unbox { expr: inner, .. }
        | SpecExprKind::Lift(inner, _) = &raw_body.kind
        {
            raw_body = inner;
        }
        let wrap = |inner: &SpecExpr| SpecExpr {
            kind: SpecExprKind::Abstract(names.to_vec(), Box::new(inner.clone())),
            span: inner.span,
            ty: expr.ty.clone(),
            rep: expr.rep.clone(),
        };
        let mut cond_used = BTreeSet::new();
        match &raw_body.kind {
            SpecExprKind::If(c, t, e) => {
                collect_used_locals(c, &self.direct_closures, &mut cond_used);
                if !names.iter().any(|n| cond_used.contains(n)) {
                    let wt = wrap(t);
                    let we = wrap(e);
                    return self.lower_if(c, &wt, &we, expr, live_after);
                }
            }
            SpecExprKind::Block(stmts, tail) => {
                let mut stmt_uses_dict = false;
                for s in stmts {
                    let val = match s {
                        SpecStmt::Let { value, .. }
                        | SpecStmt::Var { value, .. }
                        | SpecStmt::Assign(_, value)
                        | SpecStmt::Expr(value)
                        | SpecStmt::Fun { value, .. } => value,
                    };
                    collect_used_locals(val, &self.direct_closures, &mut cond_used);
                    if names.iter().any(|n| cond_used.contains(n)) {
                        stmt_uses_dict = true;
                        break;
                    }
                }
                if !stmt_uses_dict {
                    let wtail = wrap(tail);
                    return self.lower_block_impl(stmts, &wtail, live_after, None);
                }
            }
            SpecExprKind::LoopExit { .. } => {
                return self.lower_expr_live(raw_body, live_after);
            }
            SpecExprKind::Dicts(callee, dicts) => {
                if let Some(res) =
                    self.try_lower_abstract_dicts(names, callee, dicts, raw_body, expr, live_after)?
                {
                    return Ok(res);
                }
            }
            _ => {}
        }
        let params: Vec<SpecParam> = names
            .iter()
            .map(|n| SpecParam {
                boxed_ty: None,
                pat: SpecPat::Bind(n.clone()),
                stage: Stage::Runtime,
                rep: ValueRep::Boxed,
                binder_reps: vec![(n.clone(), ValueRep::Boxed)],
            })
            .collect();
        lower_lambda(self, &params, body, expr, live_after)
    }

    fn try_lower_abstract_dicts(
        &mut self,
        names: &[String],
        callee: &SpecExpr,
        dicts: &[SpecDict],
        body: &SpecExpr,
        expr: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        let mut used = BTreeSet::new();
        collect_used_locals(callee, &self.direct_closures, &mut used);
        if names.iter().any(|n| used.contains(n)) {
            return Ok(None);
        }
        let is_eta = dicts.len() == names.len()
            && dicts
                .iter()
                .zip(names.iter())
                .all(|(d, n)| matches!(d, SpecDict::Given(dn) if dn == n));
        if is_eta {
            return self.lower_expr_live(callee, live_after).map(Some);
        }
        let tmp_name = format!("__abs_c_{}", self.fw.fresh_reg("c"));
        let callee_val = self.lower_expr_live(callee, live_after)?;
        let tmp_expr = SpecExpr {
            kind: SpecExprKind::Local(tmp_name.clone()),
            span: callee.span,
            ty: callee.ty.clone(),
            rep: callee.rep.clone(),
        };
        let new_body = SpecExpr {
            kind: SpecExprKind::Dicts(Box::new(tmp_expr), dicts.to_vec()),
            span: body.span,
            ty: body.ty.clone(),
            rep: body.rep.clone(),
        };
        let managed = self.catalog.is_managed(callee_val.ty);
        self.locals.insert(tmp_name.clone(), callee_val.clone());
        let params: Vec<SpecParam> = names
            .iter()
            .map(|n| SpecParam {
                boxed_ty: None,
                pat: SpecPat::Bind(n.clone()),
                stage: Stage::Runtime,
                rep: ValueRep::Boxed,
                binder_reps: vec![(n.clone(), ValueRep::Boxed)],
            })
            .collect();
        let res = lower_lambda(self, &params, &new_body, expr, live_after);
        self.locals.remove(&tmp_name);
        if managed {
            super::ownership::emit_release_val(
                self.catalog,
                self.mw,
                self.rt,
                &mut self.fw,
                &callee_val,
            );
        }
        res.map(Some)
    }

    pub(super) fn lower_poly_local_fun(
        &mut self,
        name: &str,
        rec: bool,
        dicts: &[String],
        value: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let params: Vec<SpecParam> = dicts
            .iter()
            .map(|n| SpecParam {
                boxed_ty: None,
                pat: SpecPat::Bind(n.clone()),
                stage: Stage::Runtime,
                rep: ValueRep::Boxed,
                binder_reps: vec![(n.clone(), ValueRep::Boxed)],
            })
            .collect();
        let synth = SpecExpr {
            kind: SpecExprKind::Lambda {
                params: params.clone(),
                body: Box::new(value.clone()),
            },
            span: value.span,
            ty: None,
            rep: ValueRep::Boxed,
        };
        super::closure::lower_lambda_named(
            self,
            rec.then_some(name),
            &params,
            value,
            &synth,
            live_after,
        )
    }
}

fn collect_free_dict_locals(
    dict: &SpecDict,
    bound: &BTreeSet<String>,
    locals: &BTreeMap<String, LlvmVal>,
    out: &mut BTreeSet<String>,
) {
    match dict {
        SpecDict::Given(n) | SpecDict::Field(n) | SpecDict::Opened { binder: n, .. } => {
            if !bound.contains(n) && locals.contains_key(n) {
                out.insert(n.clone());
            }
        }
        SpecDict::Instance { args, .. } => {
            for a in args {
                collect_free_dict_locals(a, bound, locals, out);
            }
        }
        SpecDict::Super { dict: inner, .. } => {
            collect_free_dict_locals(inner, bound, locals, out);
        }
        SpecDict::Structural { fields, .. } => {
            for f in fields {
                collect_free_dict_locals(f, bound, locals, out);
            }
        }
        SpecDict::Apply { func, args } => {
            collect_free_dict_locals(func, bound, locals, out);
            for a in args {
                collect_free_dict_locals(a, bound, locals, out);
            }
        }
        SpecDict::Lambda { params, body } => {
            let mut nb = bound.clone();
            for p in params {
                nb.insert(p.clone());
            }
            collect_free_dict_locals(body, &nb, locals, out);
        }
        SpecDict::Value { .. }
        | SpecDict::Site { .. }
        | SpecDict::Primitive { .. }
        | SpecDict::Error => {}
    }
}
