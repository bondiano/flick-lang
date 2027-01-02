//! Binary operator lowering and call argument evaluation helpers for `FnLower`.

use std::collections::BTreeSet;
use std::ptr;

use flick_backend_support::specialize::loop_range::NoWrapFlags;
use flick_backend_support::specialize::{
    SpecExpr, SpecExprKind, SpecPat, SpecStmt, SymbolId, ValueRep,
};
use flick_ir::{Arith, BinOp, IrType, Lang, Lit, Num, Span};

use super::CodegenError;
use super::escape::DirectClosure;
use super::expr::{FnLower, format_call_args};
use super::numeric::{LlvmVal, emit_binary_scalar_proven};
use super::ownership::{collect_used_locals, emit_release_val, emit_retain_val};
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
            } else {
                self.trim_owned(live_after);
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
        if self.fw.terminated {
            return Ok(LlvmVal::new(LlvmType::I32, "0"));
        }
        let mut r = self.lower_expr_live(raw_rhs, live_after)?;
        if self.fw.terminated {
            return Ok(LlvmVal::new(LlvmType::I32, "0"));
        }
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
        {
            let op_ty = raw_lhs
                .ty
                .as_ref()
                .or(lhs.ty.as_ref())
                .or(raw_rhs.ty.as_ref())
                .or(rhs.ty.as_ref());
            let negate = matches!(op, BinOp::NotEq | BinOp::NotSame);
            let out = if super::adt_eq::is_list_type(self.program, op_ty) {
                let elem_ref = super::collections::collection_item_type(op_ty);
                self.emit_list_eq(&l, &r, elem_ref, negate)
            } else {
                self.emit_ptr_structural_eq(&l, &r, op_ty, negate)
            };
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
            let is_f32 = matches!(op, BinOp::Arith(Arith::Pow, Num::Float32));
            let (ty, intr, nan_lit, inf_lit, abs_intr) = if is_f32 {
                (
                    LlvmType::F32,
                    "llvm.pow.f32",
                    "0x7FF8000000000000",
                    "0x7FF0000000000000",
                    "llvm.fabs.f32",
                )
            } else {
                (
                    LlvmType::F64,
                    "llvm.pow.f64",
                    "0x7FF8000000000000",
                    "0x7FF0000000000000",
                    "llvm.fabs.f64",
                )
            };
            let lv = self.coerce(l, ty);
            let rv = self.coerce(r, ty);
            let ir = ty.ir_name();
            self.mw.declare_extern(
                intr,
                &format!("declare {ir} @{intr}({ir}, {ir}) nounwind willreturn"),
            );
            self.mw.declare_extern(
                abs_intr,
                &format!("declare {ir} @{abs_intr}({ir}) nounwind willreturn"),
            );
            let raw = self.fw.fresh_reg("fpow.raw");
            self.fw.emit(&format!(
                "{raw} = call {ir} @{intr}({ir} {}, {ir} {})",
                lv.repr, rv.repr
            ));
            let r_nan = self.fw.fresh_reg("fpow.rnan");
            let l_abs = self.fw.fresh_reg("fpow.labs");
            let r_abs = self.fw.fresh_reg("fpow.rabs");
            let l_one = self.fw.fresh_reg("fpow.lone");
            let r_inf = self.fw.fresh_reg("fpow.rinf");
            let one_inf = self.fw.fresh_reg("fpow.oi");
            let force_nan = self.fw.fresh_reg("fpow.fnan");
            let out = self.fw.fresh_reg("fpow");
            self.fw
                .emit(&format!("{r_nan} = fcmp uno {ir} {}, {}", rv.repr, rv.repr));
            self.fw.emit(&format!(
                "{l_abs} = call {ir} @{abs_intr}({ir} {})",
                lv.repr
            ));
            self.fw.emit(&format!(
                "{r_abs} = call {ir} @{abs_intr}({ir} {})",
                rv.repr
            ));
            self.fw
                .emit(&format!("{l_one} = fcmp oeq {ir} {l_abs}, 1.0"));
            self.fw
                .emit(&format!("{r_inf} = fcmp oeq {ir} {r_abs}, {inf_lit}"));
            self.fw
                .emit(&format!("{one_inf} = and i1 {l_one}, {r_inf}"));
            self.fw
                .emit(&format!("{force_nan} = or i1 {r_nan}, {one_inf}"));
            self.fw.emit(&format!(
                "{out} = select i1 {force_nan}, {ir} {nan_lit}, {ir} {raw}"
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

    /// Adapts boxed-ABI or differently-typed closure arguments passed to a specialized
    /// `CallDirect` callee whose parameter IR type expects concrete function ABI.
    pub(super) fn adapt_direct_call_closure_args(
        &mut self,
        target: &SymbolId,
        args: &[&SpecExpr],
        evaled: &mut [LlvmVal],
    ) {
        let Some(def) = self.specialized.definitions.get(target) else {
            return;
        };
        if target.as_str().ends_with("$boxed") {
            return;
        }
        let param_tys = def
            .ty
            .as_ref()
            .map_or_default(|t| super::types::split_fun_type(t, args.len()).0);
        if param_tys.len() < args.len() {
            return;
        }
        for (idx, arg) in args.iter().enumerate() {
            evaled[idx] =
                self.adapt_closure_arg_if_needed(evaled[idx].clone(), arg, &param_tys[idx]);
        }
    }

    /// Adapts a single closure argument value to match a concrete function parameter `dst_ty`.
    pub(super) fn adapt_closure_arg_if_needed(
        &mut self,
        val: LlvmVal,
        arg: &SpecExpr,
        dst_ty: &flick_ir::TypeRef,
    ) -> LlvmVal {
        if val.ty != LlvmType::Ptr || !self.fun_has_non_ptr_abi(dst_ty) {
            return val;
        }
        let mut stripped = arg;
        while let SpecExprKind::Lift(inner, _)
        | SpecExprKind::Box { expr: inner, .. }
        | SpecExprKind::Unbox { expr: inner, .. } = &stripped.kind
        {
            stripped = inner.as_ref();
        }
        let is_boxed_cl = match &stripped.kind {
            SpecExprKind::Lambda { params, body } => {
                params.iter().all(|p| matches!(p.rep, ValueRep::Boxed))
                    && matches!(body.rep, ValueRep::Boxed)
            }
            SpecExprKind::Local(n) => {
                !self.local_lambda_abis.contains_key(n)
                    && (self.boxed_params.contains(n) || self.is_fallback_abi())
            }
            SpecExprKind::CallFallback { .. } => true,
            SpecExprKind::CallForeign { .. } => {
                matches!(stripped.rep, ValueRep::Boxed)
                    || stripped
                        .ty
                        .as_ref()
                        .is_none_or(|t| !super::unboxed_util::is_monomorphic(t))
            }
            SpecExprKind::MethodCall { dict, name } => {
                !(super::dict_structural::resolve_structural_dict(dict).is_some_and(|(cls, _)| {
                    matches!(
                        (cls.as_str(), name.as_str()),
                        ("Show", "show") | ("Hash", "hash") | ("Eq", "eq") | ("Ord", "compare")
                    )
                }) && stripped.ty.is_some())
            }
            _ => false,
        };
        if is_boxed_cl {
            self.emit_unbox_boxed_closure_if_needed(val, dst_ty)
        } else if let Some(src_ty) = stripped.ty.as_ref()
            && self.fun_abi_differs(src_ty, dst_ty)
        {
            self.emit_closure_abi_adapter(&val, src_ty, dst_ty)
        } else {
            val
        }
    }

    pub(super) fn record_stmt_lambda_abi(&mut self, stmt: &SpecStmt) {
        let (SpecStmt::Let {
            pat: SpecPat::Bind(name),
            value,
            ..
        }
        | SpecStmt::Fun { name, value, .. }) = stmt
        else {
            return;
        };
        let mut cur = value;
        while let SpecExprKind::Lift(inner, _) = &cur.kind {
            cur = inner;
        }
        if let SpecExprKind::Lambda { params, body } = &cur.kind
            && let Some(p0) = params.first()
        {
            let pty = match &p0.rep {
                ValueRep::Unboxed(t) => {
                    super::types::llvm_type_of_ref_unboxed(self.program, self.catalog, t)
                }
                ValueRep::Boxed => LlvmType::Ptr,
            };
            let rty = if params.len() > 1 {
                LlvmType::Ptr
            } else {
                match &body.rep {
                    ValueRep::Unboxed(t) => {
                        super::types::llvm_type_of_ref_unboxed(self.program, self.catalog, t)
                    }
                    ValueRep::Boxed => LlvmType::Ptr,
                }
            };
            self.local_lambda_abis.insert(name.clone(), (pty, rty));
            self.boxed_params.remove(name);
        } else if matches!(cur.kind, SpecExprKind::CallFallback { .. }) {
            self.local_lambda_abis.remove(name);
            self.boxed_params.insert(name.clone());
        } else {
            self.local_lambda_abis.remove(name);
            self.boxed_params.remove(name);
        }
    }

    pub(super) fn emit_direct_closure_call(
        &mut self,
        dc: &DirectClosure,
        args: &[&SpecExpr],
        tag: &str,
        span: Span,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let mut arg_live = vec![BTreeSet::new(); args.len()];
        let mut acc = live_after.clone();
        for (cap_name, _) in &dc.captures {
            acc.insert(cap_name.clone());
        }
        for i in (0..args.len()).rev() {
            arg_live[i].clone_from(&acc);
            collect_used_locals(args[i], &self.direct_closures, &mut acc);
        }
        let tmark = self.wasm_temps_mark();
        let mut evaled_args = Vec::with_capacity(args.len());
        for ((a, &pty), lv) in args.iter().zip(&dc.param_tys).zip(&arg_live) {
            let v = self.lower_expr_live(a, lv)?;
            let c = self.coerce(v, pty);
            self.wasm_push_temp(&c);
            evaled_args.push(c);
        }
        let mut call_vals = Vec::with_capacity(dc.captures.len() + evaled_args.len());
        for (idx, (cap_name, cap_ty)) in dc.captures.iter().enumerate() {
            let mut cap_live = live_after.clone();
            for (later, _) in &dc.captures[idx + 1..] {
                cap_live.insert(later.clone());
            }
            let cv = self.use_local_owned(cap_name, &cap_live, span)?;
            call_vals.push(self.coerce(cv, *cap_ty));
        }
        self.wasm_truncate_temps(tmark);
        call_vals.extend(evaled_args);
        let args_str = format_call_args(&call_vals);
        let res = self.fw.fresh_reg(tag);
        self.fw.emit(&format!(
            "{res} = call {} @{}({args_str})",
            dc.ret_ty.ir_name(),
            dc.llvm_name
        ));
        self.emit_wasm_err_check(dc.may_fail);
        Ok(LlvmVal::new(dc.ret_ty, res))
    }
}
