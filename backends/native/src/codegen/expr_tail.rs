//! Tail-call emission helpers (`MustTail`, `LoopSelf`, `LoopLocal`, `TrampolineScc`)
//! for [`FnLower`].

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, SymbolId};

use super::CodegenError;
use super::expr::{FnLower, TailContext, format_call_args};
use super::tail_trampoline::TailMode;
use super::types::LlvmType;

impl FnLower<'_> {
    pub(super) fn try_emit_tail_call(
        &mut self,
        target: &SymbolId,
        args: &[&SpecExpr],
        expected_ret: LlvmType,
    ) -> Result<bool, CodegenError> {
        let empty = BTreeSet::new();
        match &self.tail_ctx {
            TailContext::MustTail { scc_id } => {
                if self.tail_plan.mode(target) != (TailMode::MustTail { scc_id: *scc_id }) {
                    return Ok(false);
                }
                let sig = self.sigs[target].clone();
                let ro_indices = self
                    .readonly_tail_self
                    .as_ref()
                    .filter(|(s, _)| s == target)
                    .map(|(_, idxs)| idxs.clone());
                let evaled = if let Some(ro_set) = ro_indices
                    && !ro_set.is_empty()
                {
                    self.eval_tail_args_with_borrowed(args, &sig.params, &ro_set)?
                } else {
                    self.eval_args(args, &sig.params, &empty)?
                };
                self.release_all_owned_and_vars();
                let callee = format!("@__flick_tail_{}", sig.llvm_name);
                let res = self.fw.fresh_reg("tcall");
                let args_str = format_call_args(&evaled);
                self.fw.emit(&format!(
                    "{res} = musttail call tailcc {} {callee}({args_str})",
                    expected_ret.ir_name()
                ));
                self.fw.emit_ret(expected_ret, &res);
                Ok(true)
            }
            TailContext::LoopSelf {
                self_sym,
                header_lbl,
                param_slots,
            } => {
                if target != self_sym {
                    return Ok(false);
                }
                let header = header_lbl.clone();
                let slots = param_slots.clone();
                let sig = &self.sigs[target];
                let evaled = self.eval_args(args, &sig.params, &empty)?;
                self.release_owned_and_vars_only();
                self.emit_reset_for_self_tail();
                for ((slot, ty), val) in slots.iter().zip(evaled) {
                    let c = self.coerce(val, *ty);
                    self.fw
                        .emit(&format!("store {} {}, ptr {slot}", ty.ir_name(), c.repr));
                }
                self.fw.emit_term(&format!("br label %{header}"));
                Ok(true)
            }
            TailContext::TrampolineScc {
                scc_id,
                dispatch_lbl,
                tag_slot,
                param_slots,
            } => {
                let Some(tag) = self.tail_plan.scc_tag(*scc_id, target) else {
                    return Ok(false);
                };
                let dispatch = dispatch_lbl.clone();
                let tslot = tag_slot.clone();
                let slots = param_slots.clone();
                let sig = &self.sigs[target];
                let evaled = self.eval_args(args, &sig.params, &empty)?;
                self.release_owned_and_vars_only();
                self.emit_reset_for_self_tail();
                for ((slot, ty), val) in slots.iter().zip(evaled) {
                    let c = self.coerce(val, *ty);
                    self.fw
                        .emit(&format!("store {} {}, ptr {slot}", ty.ir_name(), c.repr));
                }
                self.fw.emit(&format!("store i32 {tag}, ptr {tslot}"));
                self.fw.emit_term(&format!("br label %{dispatch}"));
                Ok(true)
            }
            TailContext::None | TailContext::LoopLocal { .. } => Ok(false),
        }
    }

    pub(super) fn try_emit_local_tail_loop(
        &mut self,
        expr: &SpecExpr,
    ) -> Result<bool, CodegenError> {
        let TailContext::LoopLocal {
            self_name,
            header_lbl,
            param_slots,
            capture_names,
        } = &self.tail_ctx
        else {
            return Ok(false);
        };
        let mut args = Vec::new();
        let mut head = expr;
        while let SpecExprKind::App { func, arg, .. } = &head.kind {
            args.push(arg.as_ref());
            let mut next = func.as_ref();
            while let SpecExprKind::Lift(inner, _)
            | SpecExprKind::Box { expr: inner, .. }
            | SpecExprKind::Unbox { expr: inner, .. } = &next.kind
            {
                next = inner.as_ref();
            }
            head = next;
        }
        let SpecExprKind::Local(name) = &head.kind else {
            return Ok(false);
        };
        if name != self_name || args.len() != param_slots.len() {
            return Ok(false);
        }
        args.reverse();
        let header = header_lbl.clone();
        let slots = param_slots.clone();
        let caps = capture_names.clone();
        let param_sig: Vec<(String, LlvmType)> = slots
            .iter()
            .enumerate()
            .map(|(i, (_, t))| (format!("lp{i}"), *t))
            .collect();
        let evaled = self.eval_args(&args, &param_sig, &caps)?;
        self.trim_owned(&caps);
        let var_names: Vec<String> = self
            .var_scopes
            .iter()
            .rev()
            .flat_map(|scope| scope.iter().rev().cloned())
            .collect();
        for vname in var_names {
            self.emit_release_var_slot(&vname);
        }
        for ((slot, ty), val) in slots.iter().zip(evaled) {
            let c = self.coerce(val, *ty);
            self.fw
                .emit(&format!("store {} {}, ptr {slot}", ty.ir_name(), c.repr));
        }
        self.fw.emit_term(&format!("br label %{header}"));
        Ok(true)
    }

    fn eval_tail_args_with_borrowed(
        &mut self,
        args: &[&SpecExpr],
        params: &[(String, LlvmType)],
        ro_indices: &BTreeSet<usize>,
    ) -> Result<Vec<super::numeric::LlvmVal>, CodegenError> {
        let mut live_vec = vec![BTreeSet::new(); args.len()];
        let mut acc = BTreeSet::new();
        for i in (0..args.len()).rev() {
            live_vec[i].clone_from(&acc);
            super::ownership::collect_used_locals(args[i], &self.direct_closures, &mut acc);
        }
        let mut out = Vec::with_capacity(args.len());
        for (idx, ((arg, (_, pty)), lv)) in args.iter().zip(params).zip(&live_vec).enumerate() {
            let val = if ro_indices.contains(&idx) {
                self.eval_borrowed_ro_chain(arg, lv)?
            } else {
                self.lower_expr_live(arg, lv)?
            };
            out.push(self.coerce(val, *pty));
        }
        Ok(out)
    }

    fn eval_borrowed_ro_chain(
        &mut self,
        expr: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<super::numeric::LlvmVal, CodegenError> {
        let stripped = super::kernel_list::strip_wrappers(expr);
        match &stripped.kind {
            SpecExprKind::Local(name) if self.borrowed_locals.contains(name) => {
                self.locals.get(name).cloned().ok_or_else(|| {
                    CodegenError::at(expr.span, format!("unresolved local `{name}`"))
                })
            }
            SpecExprKind::FieldOffset { record, index, .. } => {
                let rec = self.eval_borrowed_ro_chain(record, live_after)?;
                match rec.ty {
                    LlvmType::Agg(agg_id) => Ok(super::unboxed::emit_extract_unboxed_field(
                        self.catalog,
                        &mut self.fw,
                        &rec,
                        agg_id,
                        0,
                        *index,
                    )),
                    LlvmType::Ptr => {
                        let ftypes = super::pattern::aggregate_field_types(
                            self.program,
                            self.catalog,
                            record.ty.as_ref(),
                        )
                        .ok_or_else(|| {
                            CodegenError::at(expr.span, "cannot resolve record layout for borrow")
                        })?;
                        Ok(self.rt.emit_load_aggregate_field(
                            &mut self.fw,
                            self.catalog,
                            &rec,
                            &ftypes,
                            *index,
                        ))
                    }
                    _ => self.lower_expr_live(expr, live_after),
                }
            }
            SpecExprKind::FieldByLabel { record, label } => {
                let rec = self.eval_borrowed_ro_chain(record, live_after)?;
                self.extract_record_field_borrowed(&rec, record, label, expr.span)
            }
            _ => self.lower_expr_live(expr, live_after),
        }
    }
}
