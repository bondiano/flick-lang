//! Binary operator lowering and call argument evaluation helpers for `FnLower`.

use std::collections::BTreeSet;
use std::ptr;

use flick_backend_support::specialize::loop_range::NoWrapFlags;
use flick_backend_support::specialize::{SpecExpr, SpecExprKind};
use flick_ir::{Arith, BinOp, IrType, Lang, Lit, Num};

use super::CodegenError;
use super::expr::FnLower;
use super::numeric::{LlvmVal, emit_binary_scalar_proven};
use super::ownership::{collect_used_locals, emit_release_val};
use super::types::{LlvmType, lang_of, num_of_type};

impl FnLower<'_> {
    #[expect(
        clippy::too_many_lines,
        reason = "handles string, list, unboxed aggregate, and scalar binary operations"
    )]
    pub(super) fn lower_binary_op(
        &mut self,
        op: BinOp,
        lhs: &SpecExpr,
        rhs: &SpecExpr,
        expr: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let mut lhs_live = live_after.clone();
        collect_used_locals(rhs, &self.direct_closures, &mut lhs_live);
        if matches!(
            op,
            BinOp::Eq
                | BinOp::NotEq
                | BinOp::Same
                | BinOp::NotSame
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
        ) && self.is_string_expr(lhs)
        {
            let tmark = self.wasm_temps_mark();
            let (l, rel_l) = self.borrow_expr(lhs, &lhs_live)?;
            if rel_l {
                self.wasm_push_temp(&l);
            }
            let (r, rel_r) = self.borrow_expr(rhs, live_after)?;
            self.wasm_truncate_temps(tmark);
            let out = if matches!(op, BinOp::Eq | BinOp::NotEq | BinOp::Same | BinOp::NotSame) {
                let negate = matches!(op, BinOp::NotEq | BinOp::NotSame);
                self.rt.emit_utf16_eq(self.mw, &mut self.fw, &l, &r, negate)
            } else {
                self.rt.require_utf16(self.mw);
                let cmp_i = self.fw.fresh_reg("scmp");
                let pred = match op {
                    BinOp::Lt => "slt",
                    BinOp::Le => "sle",
                    BinOp::Gt => "sgt",
                    _ => "sge",
                };
                self.fw.emit(&format!(
                    "{cmp_i} = call i32 @flick_utf16_cmp(ptr {}, ptr {})",
                    l.repr, r.repr
                ));
                let res = self.fw.fresh_reg("scmpb");
                self.fw.emit(&format!("{res} = icmp {pred} i32 {cmp_i}, 0"));
                LlvmVal::new(LlvmType::I1, res)
            };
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
            _ => lhs,
        };
        let raw_rhs = match &rhs.kind {
            SpecExprKind::Box { expr: inner, .. } => inner.as_ref(),
            _ => rhs,
        };
        if matches!(op, BinOp::Eq | BinOp::NotEq | BinOp::Same | BinOp::NotSame)
            && let (SpecExprKind::List(la), SpecExprKind::List(rb)) = (&raw_lhs.kind, &raw_rhs.kind)
            && let Some(elem_ref) =
                super::collections::collection_item_type(lhs.ty.as_ref().or(rhs.ty.as_ref()))
            && !matches!(
                self.catalog.resolve_type(self.program, elem_ref),
                LlvmType::Ptr
            )
            && let Some(fast) = self.try_lower_literal_list_eq(
                la,
                rb,
                matches!(op, BinOp::NotEq | BinOp::NotSame),
                live_after,
            )?
        {
            return Ok(fast);
        }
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
        let is_bigint_op = matches!(op, BinOp::Arith(_, Num::BigInt))
            || (matches!(
                op,
                BinOp::Eq
                    | BinOp::NotEq
                    | BinOp::Same
                    | BinOp::NotSame
                    | BinOp::Lt
                    | BinOp::Le
                    | BinOp::Gt
                    | BinOp::Ge
            ) && self.is_bigint_type(raw_lhs.ty.as_ref().or(lhs.ty.as_ref())));
        if is_bigint_op {
            return self.emit_bigint_binary(op, &l, &r, expr.span);
        }
        if matches!(op, BinOp::Eq | BinOp::NotEq | BinOp::Same | BinOp::NotSame)
            && l.ty == LlvmType::Ptr
            && r.ty == LlvmType::Ptr
            && let Some(elem_ref) =
                super::collections::collection_item_type(lhs.ty.as_ref().or(rhs.ty.as_ref()))
        {
            let negate = matches!(op, BinOp::NotEq | BinOp::NotSame);
            let out = self.emit_list_eq(&l, &r, Some(elem_ref), negate);
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &r);
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &l);
            return Ok(out);
        }
        if matches!(op, BinOp::Eq | BinOp::NotEq | BinOp::Same | BinOp::NotSame)
            && matches!(l.ty, LlvmType::Agg(_))
        {
            if r.ty != l.ty {
                r = self.coerce(r, l.ty);
            }
            let negate = matches!(op, BinOp::NotEq | BinOp::NotSame);
            let out = super::unboxed::emit_unboxed_eq(
                self.catalog,
                self.mw,
                self.rt,
                &mut self.fw,
                &l,
                &r,
                negate,
            );
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &r);
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &l);
            return Ok(out);
        }
        if matches!(op, BinOp::Arith(Arith::Pow, Num::Float | Num::Float32)) {
            let (ty, intr) = if matches!(op, BinOp::Arith(Arith::Pow, Num::Float32)) {
                (LlvmType::F32, "llvm.pow.f32")
            } else {
                (LlvmType::F64, "llvm.pow.f64")
            };
            let lv = self.coerce(l, ty);
            let rv = self.coerce(r, ty);
            let ir = ty.ir_name();
            self.mw.declare_extern(
                intr,
                &format!("declare {ir} @{intr}({ir}, {ir}) nounwind willreturn"),
            );
            let out = self.fw.fresh_reg("fpow");
            self.fw.emit(&format!(
                "{out} = call {ir} @{intr}({ir} {}, {ir} {})",
                lv.repr, rv.repr
            ));
            return Ok(LlvmVal::new(ty, out));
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
            op,
            &l,
            &r,
            operand_num,
            proven_urem,
            proven_no_wrap,
            expr.span,
        )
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
        let tmark = self.wasm_temps_mark();
        let mut out = Vec::with_capacity(args.len());
        for ((arg, (_, pty)), arg_live) in args.iter().zip(params).zip(&live_after_arg) {
            let v = self.lower_expr_live(arg, arg_live)?;
            let c = self.coerce(v, *pty);
            self.wasm_push_temp(&c);
            out.push(c);
        }
        self.wasm_truncate_temps(tmark);
        Ok(out)
    }
}
