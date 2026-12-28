//! Expression evaluation dispatch (`lower_expr` / `lower_expr_live`) for `FnLower`.

use std::collections::BTreeSet;
use std::ptr;

use flick_backend_support::specialize::loop_range::NoWrapFlags;
use flick_backend_support::specialize::{SpecExpr, SpecExprKind};
use flick_ir::{BinOp, IrType, Lang, Lit, Num};

use super::CodegenError;
use super::closure::{emit_partial_application, lower_lambda};
use super::expr::FnLower;
use super::expr_util::expr_kind_name;
use super::numeric::{LlvmVal, emit_binary_scalar_proven, emit_neg, emit_not, emit_scalar_lit};
use super::ownership::{collect_used_locals, emit_release_val, emit_retain_val};
use super::pattern::aggregate_field_types;
use super::types::{LlvmType, lang_of, num_of_type};
use super::unboxed::{emit_box_value, emit_extract_unboxed_field, emit_unbox_value};

impl FnLower<'_> {
    /// Lowers an expression assuming no outer locals are live afterwards.
    pub fn lower_expr(&mut self, expr: &SpecExpr) -> Result<LlvmVal, CodegenError> {
        let empty = BTreeSet::new();
        self.lower_expr_live(expr, &empty)
    }

    /// Lowers an expression to an owned SSA [`LlvmVal`] given the set of locals
    /// still live after this expression completes.
    #[expect(
        clippy::too_many_lines,
        reason = "expression dispatch across Flick specialized IR variants"
    )]
    pub fn lower_expr_live(
        &mut self,
        expr: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        match &expr.kind {
            SpecExprKind::Lit(Lit::String(s)) => {
                Ok(self.rt.emit_utf16_literal(self.mw, &mut self.fw, s))
            }
            SpecExprKind::Lit(lit) => emit_scalar_lit(lit, expr.span)?
                .ok_or_else(|| CodegenError::at(expr.span, "unsupported literal on native target")),
            SpecExprKind::Local(name) => self.use_local_owned(name, live_after, expr.span),
            SpecExprKind::Var(name) => {
                let Some((slot, ty)) = self.vars.get(name).cloned() else {
                    return Err(CodegenError::at(
                        expr.span,
                        format!("unresolved mutable variable `{name}`"),
                    ));
                };
                let reg = self.fw.fresh_reg("var");
                self.fw
                    .emit(&format!("{reg} = load {}, ptr {slot}", ty.ir_name()));
                let val = LlvmVal::new(ty, reg);
                if self.catalog.is_managed(ty) {
                    emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &val);
                }
                Ok(val)
            }
            SpecExprKind::Block(stmts, tail) => {
                self.lower_block_impl(stmts, tail, live_after, None)
            }
            SpecExprKind::If(cond, then_br, else_br) => {
                self.lower_if(cond, then_br, else_br, expr, live_after)
            }
            SpecExprKind::Binary(BinOp::And, lhs, rhs) => {
                self.lower_short_circuit(lhs, rhs, true, live_after)
            }
            SpecExprKind::Binary(BinOp::Or, lhs, rhs) => {
                self.lower_short_circuit(lhs, rhs, false, live_after)
            }
            SpecExprKind::Binary(BinOp::Concat, lhs, rhs) => {
                let mut lhs_live = live_after.clone();
                collect_used_locals(rhs, &self.direct_closures, &mut lhs_live);
                let (l, rel_l) = self.borrow_expr(lhs, &lhs_live)?;
                let (r, rel_r) = self.borrow_expr(rhs, live_after)?;
                let out = if let Some((arena_reg, _)) = self.active_arena_for(expr) {
                    self.rt
                        .emit_arena_utf16_concat(self.mw, &mut self.fw, &arena_reg, &l, &r)
                } else {
                    self.rt.emit_utf16_concat(self.mw, &mut self.fw, &l, &r)
                };
                if rel_r {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &r);
                }
                if rel_l {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &l);
                }
                Ok(out)
            }
            SpecExprKind::Binary(BinOp::ListConcat, lhs, rhs) => {
                self.lower_list_concat(lhs, rhs, live_after)
            }
            SpecExprKind::Binary(op, lhs, rhs) => {
                let mut lhs_live = live_after.clone();
                collect_used_locals(rhs, &self.direct_closures, &mut lhs_live);
                if matches!(op, BinOp::Eq | BinOp::NotEq | BinOp::Same | BinOp::NotSame)
                    && self.is_string_expr(lhs)
                {
                    let (l, rel_l) = self.borrow_expr(lhs, &lhs_live)?;
                    let (r, rel_r) = self.borrow_expr(rhs, live_after)?;
                    let negate = matches!(op, BinOp::NotEq | BinOp::NotSame);
                    let out = self.rt.emit_utf16_eq(self.mw, &mut self.fw, &l, &r, negate);
                    if rel_r {
                        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &r);
                    }
                    if rel_l {
                        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &l);
                    }
                    return Ok(out);
                }
                let raw_lhs = match &lhs.kind {
                    SpecExprKind::Box { expr: inner, .. } => inner.as_ref(),
                    _ => lhs.as_ref(),
                };
                let raw_rhs = match &rhs.kind {
                    SpecExprKind::Box { expr: inner, .. } => inner.as_ref(),
                    _ => rhs.as_ref(),
                };
                let mut l = self.lower_expr_live(raw_lhs, &lhs_live)?;
                let mut r = self.lower_expr_live(raw_rhs, live_after)?;
                let operand_num = raw_lhs
                    .ty
                    .as_ref()
                    .or(lhs.ty.as_ref())
                    .and_then(|t| num_of_type(self.program, t));
                if l.ty == LlvmType::Ptr && r.ty != LlvmType::Ptr {
                    l = self.coerce(l, r.ty);
                } else if r.ty == LlvmType::Ptr && l.ty != LlvmType::Ptr {
                    r = self.coerce(r, l.ty);
                } else if l.ty == LlvmType::Ptr
                    && r.ty == LlvmType::Ptr
                    && let Some(num) = operand_num
                {
                    let sty = match num {
                        Num::Int | Num::UInt32 => LlvmType::I32,
                        Num::Int8 | Num::UInt8 => LlvmType::I8,
                        Num::Int16 | Num::UInt16 => LlvmType::I16,
                        Num::Int64 | Num::UInt64 => LlvmType::I64,
                        Num::Float32 => LlvmType::F32,
                        Num::Float => LlvmType::F64,
                        Num::BigInt => LlvmType::Ptr,
                    };
                    l = self.coerce(l, sty);
                    r = self.coerce(r, sty);
                }
                let node_id = ptr::from_ref(expr) as usize;
                let (proven_urem, mut proven_no_wrap) = match &self.active_range_proof {
                    Some(proof) => (
                        proof.urem_nodes.contains(&node_id),
                        proof.no_wrap_nodes.get(&node_id).copied(),
                    ),
                    None => (false, None),
                };
                if proven_no_wrap.is_none() && self.is_dense_index_step_expr(expr) {
                    proven_no_wrap = Some(NoWrapFlags {
                        nsw: true,
                        nuw: true,
                    });
                }
                emit_binary_scalar_proven(
                    &mut self.fw,
                    *op,
                    &l,
                    &r,
                    operand_num,
                    proven_urem,
                    proven_no_wrap,
                    expr.span,
                )
            }
            SpecExprKind::Neg(num, inner) => {
                let v = self.lower_expr_live(inner, live_after)?;
                emit_neg(&mut self.fw, *num, &v, expr.span)
            }
            SpecExprKind::Not(inner) => {
                let v = self.lower_expr_live(inner, live_after)?;
                Ok(emit_not(&mut self.fw, &v))
            }
            SpecExprKind::Ignore(inner) => {
                let is_arena = self.is_arena_value_expr(inner);
                let v = self.lower_expr_live(inner, live_after)?;
                if !(is_arena && v.ty == LlvmType::Ptr) {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &v);
                }
                Ok(LlvmVal::unit())
            }
            SpecExprKind::Loop { condition, body } => {
                self.lower_while(condition, body, expr, live_after)
            }
            SpecExprKind::ControlLoop {
                id,
                condition,
                body,
                ..
            } => self.lower_control_loop(id, condition.as_deref(), body, expr, live_after),
            SpecExprKind::LoopExit { id, value } => {
                self.lower_loop_exit(id, value.as_deref(), expr)
            }
            SpecExprKind::Match(scrut, arms) => self.lower_match(scrut, arms, expr, live_after),
            SpecExprKind::Tuple(elems) => self.lower_tuple(elems, expr, live_after),
            SpecExprKind::List(elems) => self.lower_list(elems, expr, live_after),
            SpecExprKind::Generate { body, .. } => self.lower_generate(body, expr, live_after),
            SpecExprKind::Yield(inner) => self.lower_yield(inner, expr.span, live_after),
            SpecExprKind::Each {
                stop,
                source,
                pat,
                body,
                ..
            } => self.lower_each(stop.as_deref(), source, pat, body, expr, live_after),
            SpecExprKind::Record { fields, .. } => self.lower_record(fields, expr, live_after),
            SpecExprKind::RecordOverlay(left, right) => {
                self.lower_record_overlay(left, right, expr.ty.as_ref(), expr.span, live_after)
            }
            SpecExprKind::UpdateByLabel { record, fields } => self.lower_record_update_by_label(
                record,
                fields,
                expr.ty.as_ref(),
                expr.span,
                live_after,
            ),
            SpecExprKind::UpdateOffset { record, fields } => {
                let pairs: Vec<(String, SpecExpr)> = fields
                    .iter()
                    .map(|(label, _, _, e)| (label.clone(), e.clone()))
                    .collect();
                self.lower_record_update_by_label(
                    record,
                    &pairs,
                    expr.ty.as_ref(),
                    expr.span,
                    live_after,
                )
            }
            SpecExprKind::FieldByLabel { record, label } => {
                self.lower_field_by_label(record, label, expr.span, live_after)
            }
            SpecExprKind::FieldOffset { record, index, .. } => {
                let (rec, rel_rec) = self.borrow_expr(record, live_after)?;
                let out = match rec.ty {
                    LlvmType::Agg(agg_id) => {
                        let extracted = emit_extract_unboxed_field(
                            self.catalog,
                            &mut self.fw,
                            &rec,
                            agg_id,
                            0,
                            *index,
                        );
                        if self.catalog.is_managed(extracted.ty) {
                            emit_retain_val(
                                self.catalog,
                                self.mw,
                                self.rt,
                                &mut self.fw,
                                &extracted,
                            );
                        }
                        extracted
                    }
                    LlvmType::Ptr => {
                        let ftypes =
                            aggregate_field_types(self.program, self.catalog, record.ty.as_ref())
                                .ok_or_else(|| {
                                CodegenError::at(
                                    expr.span,
                                    "cannot resolve record layout for field read",
                                )
                            })?;
                        let loaded = self.rt.emit_load_aggregate_field(
                            &mut self.fw,
                            self.catalog,
                            &rec,
                            &ftypes,
                            *index,
                        );
                        if self.catalog.is_managed(loaded.ty) {
                            emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &loaded);
                        }
                        loaded
                    }
                    _ => {
                        return Err(CodegenError::at(
                            expr.span,
                            "field projection on non-aggregate value",
                        ));
                    }
                };
                if rel_rec {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rec);
                }
                Ok(out)
            }
            SpecExprKind::Construct { ctor, .. } => {
                self.lower_nullary_ctor(ctor, expr.ty.as_ref(), expr.span)
            }
            SpecExprKind::CallDirect { target, dicts }
            | SpecExprKind::CallFallback { target, dicts } => {
                if !dicts.is_empty() {
                    return Err(CodegenError::at(
                        expr.span,
                        "runtime dictionary specialization calls are not yet supported on native",
                    ));
                }
                let sig = self
                    .sigs
                    .get(target)
                    .ok_or_else(|| {
                        CodegenError::at(expr.span, format!("unknown direct target `{target}`"))
                    })?
                    .clone();
                if sig.params.is_empty() {
                    let reg = self.fw.fresh_reg("call");
                    self.fw.emit(&format!(
                        "{reg} = call {} @{}()",
                        sig.ret.ir_name(),
                        sig.llvm_name
                    ));
                    Ok(LlvmVal::new(sig.ret, reg))
                } else {
                    Ok(emit_partial_application(self, &sig, &[]))
                }
            }
            SpecExprKind::CallForeign {
                module,
                name,
                dicts,
                ..
            } if dicts.is_empty() => self.lower_foreign_call(module, name, &[], expr, live_after),
            SpecExprKind::App { .. } => self.lower_app(expr, live_after),
            SpecExprKind::Lambda { params, body } => {
                lower_lambda(self, params, body, expr, live_after)
            }
            SpecExprKind::Handle(handler) => self.lower_handle(handler, expr, live_after),
            SpecExprKind::Task(body) => self.lower_task_expr(body, expr, live_after),
            SpecExprKind::Await(inner) => self.lower_await_expr(inner, expr, live_after),
            SpecExprKind::ReadOwnerEvidence => self.lower_read_owner_evidence(expr.span),
            SpecExprKind::WithOwnerEvidence(owner, inner) => {
                self.lower_with_owner_evidence(owner, inner, expr.span, live_after)
            }
            SpecExprKind::Within(owner, inner) => {
                self.lower_within_owner(owner, inner, expr.span, live_after)
            }
            SpecExprKind::Storage(op, args, _) => self.lower_storage(op, args, expr, live_after),
            SpecExprKind::Box { expr: inner, .. } => {
                let v = self.lower_expr_live(inner, live_after)?;
                Ok(emit_box_value(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &v,
                ))
            }
            SpecExprKind::Unbox {
                expr: inner, to_ty, ..
            } => {
                let raw_inner = match &inner.kind {
                    SpecExprKind::Box { expr: raw, .. } => raw.as_ref(),
                    _ => inner.as_ref(),
                };
                let v = self.lower_expr_live(raw_inner, live_after)?;
                let target = self.catalog.resolve_type(self.program, to_ty);
                if v.ty == target {
                    Ok(v)
                } else {
                    Ok(emit_unbox_value(
                        self.catalog,
                        self.mw,
                        self.rt,
                        &mut self.fw,
                        &v,
                        target,
                        true,
                    ))
                }
            }
            SpecExprKind::Lift(inner, _) => self.lower_expr_live(inner, live_after),
            _ => Err(CodegenError::at(
                expr.span,
                format!(
                    "expression form `{}` is not yet supported on native target `{}`",
                    expr_kind_name(&expr.kind),
                    self.rt.profile.triple
                ),
            )),
        }
    }

    fn is_string_expr(&self, expr: &SpecExpr) -> bool {
        if matches!(expr.kind, SpecExprKind::Lit(Lit::String(_))) {
            return true;
        }
        expr.ty.as_ref().is_some_and(|ty| {
            matches!(
                &**ty,
                IrType::Named { module, name, .. }
                    if lang_of(self.program, module, name) == Some(Lang::String)
            )
        })
    }

    pub(super) fn eval_args(
        &mut self,
        args: &[&SpecExpr],
        params: &[(String, LlvmType)],
        live_after: &BTreeSet<String>,
    ) -> Result<Vec<LlvmVal>, CodegenError> {
        let mut live_after_arg = vec![BTreeSet::new(); args.len()];
        let mut acc = live_after.clone();
        for idx in (0..args.len()).rev() {
            live_after_arg[idx].clone_from(&acc);
            collect_used_locals(args[idx], &self.direct_closures, &mut acc);
        }
        let mut out = Vec::with_capacity(args.len());
        for ((arg, (_, pty)), arg_live) in args.iter().zip(params).zip(&live_after_arg) {
            let v = self.lower_expr_live(arg, arg_live)?;
            out.push(self.coerce(v, *pty));
        }
        Ok(out)
    }
}
