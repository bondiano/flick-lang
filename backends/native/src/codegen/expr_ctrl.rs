//! Control-flow (`if`, short-circuit booleans, `while`, `ControlLoop`, `Handle`)
//! and aggregate (`Tuple`, `Record`, nullary `Construct`) lowering.

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, SpecHandler};
use flick_ir::{Constructor, Span, cmp_utf16};

use super::CodegenError;
use super::expr::{FnLower, LoopTarget};
use super::numeric::LlvmVal;
use super::pattern::collect_inline_handlers;
use super::runtime_calls::TAG_ADT;
use super::types::{LlvmType, llvm_type_of_rep};

impl FnLower<'_> {
    pub(super) fn lower_if(
        &mut self,
        cond: &SpecExpr,
        then_br: &SpecExpr,
        else_br: &SpecExpr,
        whole: &SpecExpr,
    ) -> Result<LlvmVal, CodegenError> {
        let c = self.lower_expr(cond)?;
        let res_ty = llvm_type_of_rep(self.program, &whole.rep, whole.ty.as_ref());
        let lbl_then = self.fw.fresh_label("if.t");
        let lbl_else = self.fw.fresh_label("if.e");
        let lbl_join = self.fw.fresh_label("if.j");
        self.fw.emit_term(&format!(
            "br i1 {}, label %{lbl_then}, label %{lbl_else}",
            c.repr
        ));

        self.fw.start_block(&lbl_then);
        let then_raw = self.lower_expr(then_br)?;
        let then_live = !self.fw.terminated;
        let then_val = self.coerce(then_raw, res_ty);
        let then_end = self.fw.current_block.clone();
        if then_live {
            self.fw.emit_term(&format!("br label %{lbl_join}"));
        }

        self.fw.start_block(&lbl_else);
        let else_raw = self.lower_expr(else_br)?;
        let else_live = !self.fw.terminated;
        let else_val = self.coerce(else_raw, res_ty);
        let else_end = self.fw.current_block.clone();
        if else_live {
            self.fw.emit_term(&format!("br label %{lbl_join}"));
        }

        if !then_live && !else_live {
            return Ok(LlvmVal::new(res_ty, res_ty.zero_lit()));
        }
        self.fw.start_block(&lbl_join);
        let out = self.fw.fresh_reg("ifres");
        match (then_live, else_live) {
            (true, true) => {
                self.fw.emit(&format!(
                    "{out} = phi {} [ {}, %{then_end} ], [ {}, %{else_end} ]",
                    res_ty.ir_name(),
                    then_val.repr,
                    else_val.repr
                ));
                Ok(LlvmVal::new(res_ty, out))
            }
            (true, false) => Ok(then_val),
            (false, true) => Ok(else_val),
            (false, false) => unreachable!(),
        }
    }

    pub(super) fn lower_short_circuit(
        &mut self,
        lhs: &SpecExpr,
        rhs: &SpecExpr,
        is_and: bool,
    ) -> Result<LlvmVal, CodegenError> {
        let left = self.lower_expr(lhs)?;
        let left_blk = self.fw.current_block.clone();
        let lbl_rhs = self.fw.fresh_label("sc.rhs");
        let lbl_done = self.fw.fresh_label("sc.done");
        if is_and {
            self.fw.emit_term(&format!(
                "br i1 {}, label %{lbl_rhs}, label %{lbl_done}",
                left.repr
            ));
        } else {
            self.fw.emit_term(&format!(
                "br i1 {}, label %{lbl_done}, label %{lbl_rhs}",
                left.repr
            ));
        }
        self.fw.start_block(&lbl_rhs);
        let right = self.lower_expr(rhs)?;
        let right_blk = self.fw.current_block.clone();
        self.fw.emit_term(&format!("br label %{lbl_done}"));
        self.fw.start_block(&lbl_done);
        let out = self.fw.fresh_reg("sc");
        let short_lit = if is_and { "false" } else { "true" };
        self.fw.emit(&format!(
            "{out} = phi i1 [ {short_lit}, %{left_blk} ], [ {}, %{right_blk} ]",
            right.repr
        ));
        Ok(LlvmVal::new(LlvmType::I1, out))
    }

    pub(super) fn lower_while(
        &mut self,
        cond: &SpecExpr,
        body: &SpecExpr,
    ) -> Result<LlvmVal, CodegenError> {
        let lbl_cond = self.fw.fresh_label("while.cond");
        let lbl_body = self.fw.fresh_label("while.body");
        let lbl_done = self.fw.fresh_label("while.done");
        self.fw.emit_term(&format!("br label %{lbl_cond}"));
        self.fw.start_block(&lbl_cond);
        let c = self.lower_expr(cond)?;
        self.fw.emit_term(&format!(
            "br i1 {}, label %{lbl_body}, label %{lbl_done}",
            c.repr
        ));
        self.fw.start_block(&lbl_body);
        let _ = self.lower_expr(body)?;
        if !self.fw.terminated {
            self.fw.emit_term(&format!("br label %{lbl_cond}"));
        }
        self.fw.start_block(&lbl_done);
        Ok(LlvmVal::unit())
    }

    pub(super) fn lower_control_loop(
        &mut self,
        id: &str,
        cond: Option<&SpecExpr>,
        body: &SpecExpr,
        whole: &SpecExpr,
    ) -> Result<LlvmVal, CodegenError> {
        let res_ty = llvm_type_of_rep(self.program, &whole.rep, whole.ty.as_ref());
        let res_slot = self.fw.fresh_reg("loop.res");
        self.fw
            .emit(&format!("{res_slot} = alloca {}", res_ty.ir_name()));
        self.fw.emit(&format!(
            "store {} {}, ptr {res_slot}",
            res_ty.ir_name(),
            res_ty.zero_lit()
        ));
        let lbl_cond = self.fw.fresh_label("cloop.cond");
        let lbl_body = self.fw.fresh_label("cloop.body");
        let lbl_done = self.fw.fresh_label("cloop.done");
        self.loops.insert(
            id.to_owned(),
            LoopTarget {
                cond_lbl: lbl_cond.clone(),
                exit_lbl: lbl_done.clone(),
                res_slot: res_slot.clone(),
                res_ty,
            },
        );
        self.fw.emit_term(&format!("br label %{lbl_cond}"));
        self.fw.start_block(&lbl_cond);
        if let Some(cond_expr) = cond {
            let c = self.lower_expr(cond_expr)?;
            self.fw.emit_term(&format!(
                "br i1 {}, label %{lbl_body}, label %{lbl_done}",
                c.repr
            ));
        } else {
            self.fw.emit_term(&format!("br label %{lbl_body}"));
        }
        self.fw.start_block(&lbl_body);
        let _ = self.lower_expr(body)?;
        if !self.fw.terminated {
            self.fw.emit_term(&format!("br label %{lbl_cond}"));
        }
        self.loops.remove(id);
        self.fw.start_block(&lbl_done);
        let out = self.fw.fresh_reg("cloop.out");
        self.fw.emit(&format!(
            "{out} = load {}, ptr {res_slot}",
            res_ty.ir_name()
        ));
        Ok(LlvmVal::new(res_ty, out))
    }

    pub(super) fn lower_loop_exit(
        &mut self,
        id: &str,
        value: Option<&SpecExpr>,
        whole: &SpecExpr,
    ) -> Result<LlvmVal, CodegenError> {
        let Some(target) = self.loops.get(id) else {
            return Err(CodegenError::at(
                whole.span,
                format!("loop exit references unknown loop `{id}`"),
            ));
        };
        let cond_lbl = target.cond_lbl.clone();
        let exit_lbl = target.exit_lbl.clone();
        let res_slot = target.res_slot.clone();
        let res_ty = target.res_ty;
        if let Some(val_expr) = value {
            let v = self.lower_expr(val_expr)?;
            let c = self.coerce(v, res_ty);
            self.fw.emit(&format!(
                "store {} {}, ptr {res_slot}",
                res_ty.ir_name(),
                c.repr
            ));
            self.fw.emit_term(&format!("br label %{exit_lbl}"));
        } else {
            self.fw.emit_term(&format!("br label %{cond_lbl}"));
        }
        Ok(LlvmVal::new(res_ty, res_ty.zero_lit()))
    }

    pub(super) fn lower_tuple(&mut self, elems: &[SpecExpr]) -> Result<LlvmVal, CodegenError> {
        let mut vals = Vec::with_capacity(elems.len());
        for e in elems {
            vals.push(self.lower_expr(e)?);
        }
        Ok(self
            .rt
            .emit_heap_aggregate(self.mw, &mut self.fw, TAG_ADT, 0, &vals))
    }

    pub(super) fn lower_record(
        &mut self,
        fields: &[(String, SpecExpr)],
    ) -> Result<LlvmVal, CodegenError> {
        let mut evaled: Vec<(String, LlvmVal)> = Vec::with_capacity(fields.len());
        for (label, expr) in fields {
            evaled.push((label.clone(), self.lower_expr(expr)?));
        }
        evaled.sort_by(|(a, _), (b, _)| cmp_utf16(a, b));
        let vals: Vec<LlvmVal> = evaled.into_iter().map(|(_, v)| v).collect();
        Ok(self
            .rt
            .emit_heap_aggregate(self.mw, &mut self.fw, TAG_ADT, 0, &vals))
    }

    pub(super) fn lower_nullary_ctor(
        &mut self,
        ctor: &Constructor,
        span: Span,
    ) -> Result<LlvmVal, CodegenError> {
        let info = self
            .registry
            .lookup(&ctor.module, &ctor.name)
            .ok_or_else(|| {
                CodegenError::at(
                    span,
                    format!("unknown constructor `{}.{}`", ctor.module, ctor.name),
                )
            })?;
        if info.is_enum {
            Ok(LlvmVal::new(LlvmType::I32, info.tag.to_string()))
        } else {
            Ok(self
                .rt
                .emit_heap_aggregate(self.mw, &mut self.fw, TAG_ADT, info.tag, &[]))
        }
    }

    pub(super) fn lower_handle(
        &mut self,
        handler: &SpecHandler,
        span: Span,
    ) -> Result<LlvmVal, CodegenError> {
        if handler.ret.is_some() || !handler.errors.is_empty() {
            return Err(CodegenError::at(
                span,
                "return/error handler clauses are not yet supported in inline native lowering",
            ));
        }
        let added = collect_inline_handlers(&handler.effects, span)?;
        let saved = self.inline_handlers.clone();
        self.inline_handlers.extend(added);
        let out = self.lower_expr(&handler.body)?;
        self.inline_handlers = saved;
        Ok(out)
    }
}

pub(super) fn expr_kind_name(kind: &SpecExprKind) -> &'static str {
    match kind {
        SpecExprKind::Box { .. } => "Box",
        SpecExprKind::Unbox { .. } => "Unbox",
        SpecExprKind::CallFallback { .. } => "CallFallback",
        SpecExprKind::MethodCall { .. } => "MethodCall",
        SpecExprKind::FieldByLabel { .. } => "FieldByLabel",
        SpecExprKind::UpdateOffset { .. } => "UpdateOffset",
        SpecExprKind::UpdateByLabel { .. } => "UpdateByLabel",
        SpecExprKind::RecordOverlay(..) => "RecordOverlay",
        SpecExprKind::Perform { .. } => "Perform",
        SpecExprKind::ServiceTag(_) => "ServiceTag",
        SpecExprKind::Label(_) => "Label",
        SpecExprKind::Generate { .. } => "Generate",
        SpecExprKind::Each { .. } => "Each",
        SpecExprKind::Yield(_) => "Yield",
        SpecExprKind::Dicts(..) => "Dicts",
        SpecExprKind::Abstract(..) => "Abstract",
        SpecExprKind::List(_) => "List",
        SpecExprKind::Dictionary(_) => "Dictionary",
        SpecExprKind::Unwrap(_) => "Unwrap",
        SpecExprKind::Await(_) => "Await",
        SpecExprKind::Task(_) => "Task",
        SpecExprKind::Within(..) => "Within",
        SpecExprKind::Storage(..) => "Storage",
        SpecExprKind::ReadOwnerEvidence => "ReadOwnerEvidence",
        SpecExprKind::WithOwnerEvidence(..) => "WithOwnerEvidence",
        _ => "Expr",
    }
}
