//! Expression evaluation dispatch (`lower_expr` / `lower_expr_live`) for `FnLower`.

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind};
use flick_ir::{BinOp, Lit};

use super::CodegenError;
use super::closure::{emit_partial_application, lower_lambda};
use super::expr::FnLower;
use super::expr_util::expr_kind_name;
use super::numeric::{LlvmVal, emit_neg, emit_not, emit_scalar_lit};
use super::ownership::{collect_used_locals, emit_release_val, emit_retain_val};
use super::pattern::aggregate_field_types;
use super::types::LlvmType;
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
            SpecExprKind::Lit(Lit::String(s))
            | SpecExprKind::ServiceTag(s)
            | SpecExprKind::Label(s) => Ok(self.rt.emit_utf16_literal(self.mw, &mut self.fw, s)),
            SpecExprKind::Lit(Lit::BigInt(s)) => Ok(self.emit_bigint_lit(s)),
            SpecExprKind::Lit(lit) => emit_scalar_lit(lit, expr.span)?
                .ok_or_else(|| CodegenError::at(expr.span, "unsupported literal on native target")),
            SpecExprKind::Local(name) => self.use_local_owned(name, live_after, expr.span),
            SpecExprKind::Var(name) => {
                if let Some(moved) = self.moved_vars.remove(name) {
                    return Ok(moved);
                }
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
                if let Some(fast) =
                    self.try_lower_prefix_show_int_concat(lhs, rhs, expr, live_after)?
                {
                    return Ok(fast);
                }
                let mut lhs_live = live_after.clone();
                collect_used_locals(rhs, &self.direct_closures, &mut lhs_live);
                let tmark = self.wasm_temps_mark();
                let (l, rel_l) = self.borrow_expr(lhs, &lhs_live)?;
                if rel_l {
                    self.wasm_push_temp(&l);
                }
                let (r, rel_r) = self.borrow_expr(rhs, live_after)?;
                self.wasm_truncate_temps(tmark);
                let (out, consumed_l) = if let Some((arena_reg, _)) = self.active_arena_for(expr) {
                    (
                        self.rt
                            .emit_arena_utf16_concat(self.mw, &mut self.fw, &arena_reg, &l, &r),
                        false,
                    )
                } else if rel_l {
                    (
                        self.rt
                            .emit_utf16_concat_owned(self.mw, &mut self.fw, &l, &r),
                        true,
                    )
                } else {
                    (
                        self.rt.emit_utf16_concat(self.mw, &mut self.fw, &l, &r),
                        false,
                    )
                };
                if rel_r {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &r);
                }
                if rel_l && !consumed_l {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &l);
                }
                Ok(out)
            }
            SpecExprKind::Binary(BinOp::ListConcat, lhs, rhs) => {
                self.lower_list_concat(lhs, rhs, live_after)
            }
            SpecExprKind::Binary(op, lhs, rhs) => {
                self.lower_binary_op(*op, lhs, rhs, expr, live_after)
            }
            SpecExprKind::Neg(flick_ir::Num::BigInt, inner) => {
                let v = self.lower_expr_live(inner, live_after)?;
                Ok(self.emit_bigint_neg(&v))
            }
            SpecExprKind::Neg(num, inner) => {
                let v = self.lower_expr_live(inner, live_after)?;
                emit_neg(&mut self.fw, *num, &v, expr.span)
            }
            SpecExprKind::Not(inner) => {
                let v = self.lower_expr_live(inner, live_after)?;
                let b = self.coerce(v, LlvmType::I1);
                Ok(emit_not(&mut self.fw, &b))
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
                if let SpecExprKind::Local(rname) = &super::kernel_list::strip_wrappers(record).kind
                    && self
                        .moved_record_field
                        .as_ref()
                        .is_some_and(|(mname, _, midx, _)| mname == rname && *midx == *index)
                    && let Some((_, _, _, moved_val)) = self.moved_record_field.take()
                {
                    return Ok(moved_val);
                }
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
                self.lower_ctor_apply(ctor, &[], expr, live_after)
            }
            SpecExprKind::CallDirect { target, dicts }
            | SpecExprKind::CallFallback { target, dicts } => {
                let sig = self
                    .sigs
                    .get(target)
                    .ok_or_else(|| {
                        CodegenError::at(expr.span, format!("unknown direct target `{target}`"))
                    })?
                    .clone();
                let mut dvals = Vec::with_capacity(dicts.len());
                for d in dicts {
                    dvals.push(self.lower_spec_dict(d, live_after, expr.span)?);
                }
                if sig.params.len() == dvals.len() {
                    let args_str = super::expr::format_call_args(&dvals);
                    let reg = self.fw.fresh_reg("call");
                    self.fw.emit(&format!(
                        "{reg} = call {} @{}({args_str})",
                        sig.ret.ir_name(),
                        sig.llvm_name
                    ));
                    let callee_may_fail = self.fn_may_fail(target);
                    self.emit_wasm_err_check(callee_may_fail);
                    Ok(LlvmVal::new(sig.ret, reg))
                } else {
                    Ok(emit_partial_application(self, &sig, &dvals))
                }
            }
            SpecExprKind::CallForeign { module, name, .. } => {
                self.lower_foreign_call(module, name, &[], expr, live_after)
            }
            SpecExprKind::Dictionary(fields) => self.lower_dictionary(fields, live_after),
            SpecExprKind::MethodCall { dict, name } => {
                self.lower_method_call_value(dict, name, expr, live_after)
            }
            SpecExprKind::Abstract(names, body) => {
                self.lower_abstract(names, body, expr, live_after)
            }
            SpecExprKind::Dicts(inner, dicts) => {
                self.lower_dicts_expr(inner, dicts, expr, live_after)
            }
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
            SpecExprKind::Perform { effect, op, .. } => {
                if let Some(val) =
                    self.try_lower_direct_host_perform(effect, op, &[], expr, live_after)?
                {
                    return Ok(val);
                }
                Err(CodegenError::at(
                    expr.span,
                    format!("unhandled or non-inlineable effect perform `{effect}.{op}`"),
                ))
            }
            SpecExprKind::Lift(inner, _) => self.lower_expr_live(inner, live_after),
            SpecExprKind::Unwrap(_) => Err(CodegenError::at(
                expr.span,
                format!(
                    "expression form `{}` is not yet supported on native target `{}`",
                    expr_kind_name(&expr.kind),
                    self.rt.profile.triple
                ),
            )),
        }
    }
}
