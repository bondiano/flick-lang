//! Pattern matching and irrefutable destructuring lowering for `SpecPat`.

use std::fmt::Write as _;

use flick_backend_support::specialize::{SpecArm, SpecExpr, SpecPat};
use flick_ir::{BinOp, Lit, Span, TypeRef};

use super::CodegenError;
use super::expr::FnLower;
use super::numeric::{LlvmVal, emit_binary_scalar, emit_scalar_lit};
use super::pattern::aggregate_field_types;
use super::types::{LlvmType, llvm_type_of_rep};

impl FnLower<'_> {
    pub(super) fn lower_match(
        &mut self,
        scrut: &SpecExpr,
        arms: &[SpecArm],
        whole: &SpecExpr,
    ) -> Result<LlvmVal, CodegenError> {
        let val = self.lower_expr(scrut)?;
        let mut res_ty = llvm_type_of_rep(self.program, &whole.rep, whole.ty.as_ref());
        if whole.ty.is_none()
            && res_ty == LlvmType::Ptr
            && let Some(first) = arms.first()
        {
            let arm_ty = llvm_type_of_rep(self.program, &first.body.rep, first.body.ty.as_ref());
            if arm_ty != LlvmType::Ptr {
                res_ty = arm_ty;
            }
        }
        let lbl_done = self.fw.fresh_label("match.done");
        let mut incoming: Vec<(String, String)> = Vec::new();
        for (idx, arm) in arms.iter().enumerate() {
            let lbl_arm = self.fw.fresh_label(&format!("match.arm{idx}"));
            let lbl_next = self.fw.fresh_label(&format!("match.next{idx}"));
            let saved = self.locals.clone();
            let matched = self.test_and_bind_pat(&arm.pat, &val, scrut.ty.as_ref(), whole.span)?;
            if let Some(guard) = &arm.guard {
                let lbl_guard = self.fw.fresh_label(&format!("match.g{idx}"));
                self.fw.emit_term(&format!(
                    "br i1 {}, label %{lbl_guard}, label %{lbl_next}",
                    matched.repr
                ));
                self.fw.start_block(&lbl_guard);
                let gv = self.lower_expr(guard)?;
                self.fw.emit_term(&format!(
                    "br i1 {}, label %{lbl_arm}, label %{lbl_next}",
                    gv.repr
                ));
            } else {
                self.fw.emit_term(&format!(
                    "br i1 {}, label %{lbl_arm}, label %{lbl_next}",
                    matched.repr
                ));
            }
            self.fw.start_block(&lbl_arm);
            let body_val = self.lower_expr(&arm.body)?;
            if !self.fw.terminated {
                let coerced = self.coerce(body_val, res_ty);
                incoming.push((coerced.repr, self.fw.current_block.clone()));
                self.fw.emit_term(&format!("br label %{lbl_done}"));
            }
            self.locals = saved;
            self.fw.start_block(&lbl_next);
        }
        self.rt.require_trap(self.mw);
        self.fw.emit("call void @llvm.trap()");
        self.fw.emit_term("unreachable");

        self.fw.start_block(&lbl_done);
        if incoming.is_empty() {
            return Ok(LlvmVal::new(res_ty, res_ty.zero_lit()));
        }
        let out = self.fw.fresh_reg("matchres");
        let mut phi = format!("{out} = phi {} ", res_ty.ir_name());
        for (i, (v, blk)) in incoming.iter().enumerate() {
            if i > 0 {
                phi.push_str(", ");
            }
            let _ = write!(phi, "[ {v}, %{blk} ]");
        }
        self.fw.emit(&phi);
        Ok(LlvmVal::new(res_ty, out))
    }

    pub(super) fn test_and_bind_pat(
        &mut self,
        pat: &SpecPat,
        val: &LlvmVal,
        scrut_ty: Option<&TypeRef>,
        span: Span,
    ) -> Result<LlvmVal, CodegenError> {
        match pat {
            SpecPat::Wild => Ok(LlvmVal::new(LlvmType::I1, "true")),
            SpecPat::Bind(name) => {
                self.locals.insert(name.clone(), val.clone());
                Ok(LlvmVal::new(LlvmType::I1, "true"))
            }
            SpecPat::Lit(lit) => {
                let lit_val = match lit {
                    Lit::String(s) => self.rt.emit_utf16_literal(self.mw, &mut self.fw, s),
                    other => emit_scalar_lit(other, span)?.ok_or_else(|| {
                        CodegenError::at(span, "unsupported literal pattern on native")
                    })?,
                };
                if matches!(lit, Lit::String(_)) {
                    Ok(self
                        .rt
                        .emit_utf16_eq(self.mw, &mut self.fw, val, &lit_val, false))
                } else {
                    let coerced = self.coerce(lit_val, val.ty);
                    emit_binary_scalar(&mut self.fw, BinOp::Eq, val, &coerced, None, span)
                }
            }
            SpecPat::Con { ctor, args, .. } => {
                let info = self
                    .registry
                    .lookup(&ctor.module, &ctor.name)
                    .cloned()
                    .ok_or_else(|| {
                        CodegenError::at(
                            span,
                            format!(
                                "unknown constructor pattern `{}.{}`",
                                ctor.module, ctor.name
                            ),
                        )
                    })?;
                if info.is_enum {
                    let cmp = self.fw.fresh_reg("ptag");
                    self.fw
                        .emit(&format!("{cmp} = icmp eq i32 {}, {}", val.repr, info.tag));
                    return Ok(LlvmVal::new(LlvmType::I1, cmp));
                }
                let tag_val = self.rt.emit_load_ctor_tag(&mut self.fw, val);
                let mut acc = self.fw.fresh_reg("ptag");
                self.fw.emit(&format!(
                    "{acc} = icmp eq i32 {}, {}",
                    tag_val.repr, info.tag
                ));
                for (i, sub) in args.iter().enumerate() {
                    let fld =
                        self.rt
                            .emit_load_aggregate_field(&mut self.fw, val, &info.field_types, i);
                    let sub_ok = self.test_and_bind_pat(sub, &fld, None, span)?;
                    let next = self.fw.fresh_reg("pand");
                    self.fw
                        .emit(&format!("{next} = and i1 {acc}, {}", sub_ok.repr));
                    acc = next;
                }
                Ok(LlvmVal::new(LlvmType::I1, acc))
            }
            SpecPat::Tuple(pats) => {
                let ftypes = aggregate_field_types(self.program, scrut_ty).ok_or_else(|| {
                    CodegenError::at(span, "cannot resolve tuple layout for pattern match")
                })?;
                let mut acc = String::from("true");
                for (i, sub) in pats.iter().enumerate() {
                    let fld = self
                        .rt
                        .emit_load_aggregate_field(&mut self.fw, val, &ftypes, i);
                    let sub_ok = self.test_and_bind_pat(sub, &fld, None, span)?;
                    let next = self.fw.fresh_reg("tand");
                    self.fw
                        .emit(&format!("{next} = and i1 {acc}, {}", sub_ok.repr));
                    acc = next;
                }
                Ok(LlvmVal::new(LlvmType::I1, acc))
            }
            SpecPat::As(inner, name) => {
                self.locals.insert(name.clone(), val.clone());
                self.test_and_bind_pat(inner, val, scrut_ty, span)
            }
            _ => Err(CodegenError::at(
                span,
                "unsupported pattern form on native target",
            )),
        }
    }

    pub(super) fn bind_irrefutable_pat(
        &mut self,
        pat: &SpecPat,
        val: LlvmVal,
        ty: Option<&TypeRef>,
        span: Span,
    ) -> Result<(), CodegenError> {
        match pat {
            SpecPat::Wild => Ok(()),
            SpecPat::Bind(name) => {
                self.locals.insert(name.clone(), val);
                Ok(())
            }
            SpecPat::Tuple(pats) => {
                let ftypes = aggregate_field_types(self.program, ty).ok_or_else(|| {
                    CodegenError::at(span, "cannot resolve tuple layout for destructuring")
                })?;
                for (i, sub) in pats.iter().enumerate() {
                    let fld = self
                        .rt
                        .emit_load_aggregate_field(&mut self.fw, &val, &ftypes, i);
                    self.bind_irrefutable_pat(sub, fld, None, span)?;
                }
                Ok(())
            }
            _ => Err(CodegenError::at(
                span,
                "unsupported irrefutable pattern on native target",
            )),
        }
    }
}
