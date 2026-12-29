//! Tail-call emission helpers (`MustTail`, `LoopSelf`, `LoopLocal`, `TrampolineScc`)
//! for [`FnLower`].

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, SymbolId};
use flick_ir::Span;

use super::CodegenError;
use super::expr::{FnLower, TailContext, format_call_args};
use super::numeric::LlvmVal;
use super::tail_trampoline::TailMode;
use super::types::LlvmType;
use super::unboxed::emit_extract_unboxed_field;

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
                if self.host_stack_buffer_count > 0 {
                    return Ok(false);
                }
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
                self.emit_coop_interrupt_poll();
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
                self.emit_coop_interrupt_poll();
                self.fw.emit_term(&format!("br label %{header}"));
                Ok(true)
            }
            TailContext::TrampolineScc {
                scc_id,
                dispatch_lbl,
                tag_slot,
                member_slots,
            } => {
                let Some(tag) = self.tail_plan.scc_tag(*scc_id, target) else {
                    return Ok(false);
                };
                let dispatch = dispatch_lbl.clone();
                let tslot = tag_slot.clone();
                let slots = member_slots[tag as usize].clone();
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
                self.emit_coop_interrupt_poll();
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
        self.emit_coop_interrupt_poll();
        self.fw.emit_term(&format!("br label %{header}"));
        Ok(true)
    }

    /// Emits a 3-instruction cooperative interruption poll on POSIX async/timeout
    /// programs so tight infinite loops/tail recursion stay interruptible (`codegen/release`).
    pub(super) fn emit_coop_interrupt_poll(&mut self) {
        if !self.cps_plan.has_async_cancel {
            return;
        }
        self.rt.require_par_stream(self.mw);
        self.mw.declare_extern(
            "flick_par_int_pending",
            "@flick_par_int_pending = external global i32",
        );
        self.mw.declare_extern(
            "flick_par_check_interrupt",
            "declare void @flick_par_check_interrupt() cold",
        );
        let slot = self.fw.get_or_init_ip_ctr();
        let c0 = self.fw.fresh_reg("ip.c0");
        let c1 = self.fw.fresh_reg("ip.c1");
        let mask = self.fw.fresh_reg("ip.m");
        let due = self.fw.fresh_reg("ip.due");
        let p = self.fw.fresh_reg("ip.v");
        let nz = self.fw.fresh_reg("ip.nz");
        let lbl_poll = self.fw.fresh_label("ip.poll");
        let lbl_chk = self.fw.fresh_label("ip.chk");
        let lbl_ok = self.fw.fresh_label("ip.ok");
        self.fw
            .emit(&format!("{c0} = load i32, ptr {slot}, align 4"));
        self.fw.emit(&format!("{c1} = add i32 {c0}, 1"));
        self.fw
            .emit(&format!("store i32 {c1}, ptr {slot}, align 4"));
        self.fw.emit(&format!("{mask} = and i32 {c1}, 255"));
        self.fw.emit(&format!("{due} = icmp eq i32 {mask}, 0"));
        self.fw
            .emit_term(&format!("br i1 {due}, label %{lbl_poll}, label %{lbl_ok}"));
        self.fw.start_block(&lbl_poll);
        self.fw.emit(&format!(
            "{p} = load atomic i32, ptr @flick_par_int_pending monotonic, align 4"
        ));
        self.fw.emit(&format!("{nz} = icmp ne i32 {p}, 0"));
        self.fw
            .emit_term(&format!("br i1 {nz}, label %{lbl_chk}, label %{lbl_ok}"));
        self.fw.start_block(&lbl_chk);
        self.fw.emit("call void @flick_par_check_interrupt()");
        self.fw.emit_term(&format!("br label %{lbl_ok}"));
        self.fw.start_block(&lbl_ok);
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

    fn extract_record_field_borrowed(
        &mut self,
        rec: &LlvmVal,
        record_expr: &SpecExpr,
        label: &str,
        span: Span,
    ) -> Result<LlvmVal, CodegenError> {
        let fields = self
            .resolve_record_fields(record_expr.ty.as_ref())
            .ok_or_else(|| {
                CodegenError::at(span, format!("cannot resolve layout for `.{label}`"))
            })?;
        let index = fields
            .iter()
            .position(|(l, _)| l == label)
            .ok_or_else(|| CodegenError::at(span, format!("unknown record field `{label}`")))?;
        let ftypes: Vec<LlvmType> = fields.iter().map(|(_, t)| *t).collect();
        match rec.ty {
            LlvmType::Agg(agg_id) => Ok(emit_extract_unboxed_field(
                self.catalog,
                &mut self.fw,
                rec,
                agg_id,
                0,
                index,
            )),
            LlvmType::Ptr => Ok(self.rt.emit_load_aggregate_field(
                &mut self.fw,
                self.catalog,
                rec,
                &ftypes,
                index,
            )),
            _ => Err(CodegenError::at(
                span,
                "field projection on non-aggregate value",
            )),
        }
    }
}
