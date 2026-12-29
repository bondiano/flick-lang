//! Expression evaluation dispatch (`lower_expr` / `lower_expr_live`) for `FnLower`.

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, ValueRep};
use flick_ir::{BinOp, Lit, Num};

use super::CodegenError;
use super::closure::{emit_partial_application, lower_lambda};
use super::expr::FnLower;
use super::numeric::{LlvmVal, emit_neg, emit_not, emit_scalar_lit};
use super::ownership::{collect_used_locals, emit_release_val, emit_retain_val};
use super::pattern::aggregate_field_types;
use super::types::{LlvmType, llvm_type_of_rep_unboxed};
use super::unboxed::emit_extract_unboxed_field;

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
                if let Some(&ty) = self.boxed_vars.get(name)
                    && let Some(cell) = self.locals.get(name).cloned()
                {
                    return Ok(self.emit_ref_get_typed(&cell, ty));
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
                let (l, rel_l) = if l.ty == LlvmType::Ptr {
                    (l, rel_l)
                } else {
                    if !rel_l && self.catalog.is_managed(l.ty) {
                        emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &l);
                    }
                    (self.coerce(l, LlvmType::Ptr), true)
                };
                if rel_l {
                    self.wasm_push_temp(&l);
                }
                let mut rhs_live = live_after.clone();
                if !rel_l {
                    collect_used_locals(lhs, &self.direct_closures, &mut rhs_live);
                }
                let (r, rel_r) = self.borrow_expr(rhs, &rhs_live)?;
                let (r, rel_r) = if r.ty == LlvmType::Ptr {
                    (r, rel_r)
                } else {
                    if !rel_r && self.catalog.is_managed(r.ty) {
                        emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &r);
                    }
                    (self.coerce(r, LlvmType::Ptr), true)
                };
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
                } else if !rel_l {
                    self.trim_owned(live_after);
                }
                Ok(out)
            }
            SpecExprKind::Binary(BinOp::ListConcat, lhs, rhs) => {
                self.lower_list_concat(lhs, rhs, live_after)
            }
            SpecExprKind::Binary(op, lhs, rhs) => {
                self.lower_binary_op(*op, lhs, rhs, expr, live_after)
            }
            SpecExprKind::Neg(Num::BigInt, inner) => {
                let v = self.lower_expr_live(inner, live_after)?;
                Ok(self.emit_bigint_neg(&v))
            }
            SpecExprKind::Neg(num, inner) => {
                let v = self.lower_expr_live(inner, live_after)?;
                let target_ty = match num {
                    Num::Int8 | Num::UInt8 => LlvmType::I8,
                    Num::Int16 | Num::UInt16 => LlvmType::I16,
                    Num::Int | Num::UInt32 => LlvmType::I32,
                    Num::Int64 | Num::UInt64 => LlvmType::I64,
                    Num::Float32 => LlvmType::F32,
                    Num::Float => LlvmType::F64,
                    Num::BigInt => LlvmType::Ptr,
                };
                let coerced = self.coerce(v, target_ty);
                emit_neg(&mut self.fw, *num, &coerced, expr.span)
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
                iterable,
            } => {
                self.lower_control_loop(id, condition.as_deref(), body, *iterable, expr, live_after)
            }
            SpecExprKind::LoopExit { id, value } => {
                self.lower_loop_exit(id, value.as_deref(), expr)
            }
            SpecExprKind::Match(scrut, arms) => self.lower_match(scrut, arms, expr, live_after),
            SpecExprKind::Tuple(elems) => self.lower_tuple(elems, expr, live_after),
            SpecExprKind::List(elems) => self.lower_list(elems, expr, live_after),
            SpecExprKind::Generate {
                body,
                strict,
                limit,
                ..
            } => self.lower_generate(body, *strict, limit.as_deref(), expr, live_after),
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
                self.lower_field_by_label(record, label, expr, live_after)
            }
            SpecExprKind::FieldOffset {
                record,
                label,
                index,
                ..
            } => {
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
                    LlvmType::Ptr if self.is_dict_record_ty(record.ty.as_ref()) => {
                        let target_ty = llvm_type_of_rep_unboxed(
                            self.program,
                            self.catalog,
                            &expr.rep,
                            expr.ty.as_ref(),
                        );
                        self.emit_dict_record_get(&rec, label, *index, target_ty)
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
                        let raw = self.emit_heap_record_field_get(&rec, label, &ftypes, *index);
                        if matches!(expr.rep, ValueRep::Boxed) {
                            self.coerce(raw, LlvmType::Ptr)
                        } else {
                            raw
                        }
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
                Ok(self.adapt_field_closure_if_needed(
                    out,
                    record.ty.as_ref(),
                    label,
                    expr.ty.as_ref(),
                    &expr.rep,
                ))
            }
            SpecExprKind::Construct { ctor, dicts, .. } => {
                self.lower_ctor_apply(ctor, dicts, &[], expr, live_after)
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
                    let pap_ty = (matches!(expr.kind, SpecExprKind::CallDirect { .. })
                        && matches!(expr.rep, ValueRep::Unboxed(_)))
                    .then_some(expr.ty.as_ref())
                    .flatten();
                    Ok(emit_partial_application(self, &sig, &dvals, pap_ty))
                }
            }
            SpecExprKind::CallForeign {
                module,
                name,
                dicts,
                ..
            } => self.lower_foreign_call(module, name, dicts, &[], &[], expr, live_after),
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
            SpecExprKind::Box {
                expr: inner,
                from_ty,
            } => {
                let v = self.lower_expr_live(inner, live_after)?;
                Ok(self.emit_box_large_agg_if_needed(v, from_ty.as_ref().or(inner.ty.as_ref())))
            }
            SpecExprKind::Unbox {
                expr: inner, to_ty, ..
            } => self.lower_unbox_expr(inner, to_ty, live_after),
            SpecExprKind::Perform {
                effect,
                op,
                stages,
                dicts,
            } => {
                if let Some(val) =
                    self.try_lower_direct_host_perform(effect, op, &[], expr, live_after)?
                {
                    return Ok(val);
                }
                if self.cps_plan.is_dyn_effect(effect) {
                    return super::dyn_perform::lower_dyn_perform(
                        self,
                        effect,
                        op,
                        stages,
                        dicts,
                        &[],
                        expr,
                        live_after,
                    );
                }
                Err(CodegenError::at(
                    expr.span,
                    format!("unhandled or non-inlineable effect perform `{effect}.{op}`"),
                ))
            }
            SpecExprKind::Lift(inner, _) => self.lower_expr_live(inner, live_after),
            SpecExprKind::Unwrap(inner) => {
                let v = self.lower_expr_live(inner, live_after)?;
                let ret_ty = llvm_type_of_rep_unboxed(
                    self.program,
                    self.catalog,
                    &expr.rep,
                    expr.ty.as_ref(),
                );
                Ok(self.lower_option_unwrap(&v, ret_ty))
            }
        }
    }
}
