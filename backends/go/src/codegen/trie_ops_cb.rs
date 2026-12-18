//! Typed Go lowering for `"flick:rt"` callback-taking `Trie` operations
//! (`modify`, `reduce`, `map`, and `filter`).

use std::slice;

use flick_ir::{Expr, Stage};

use super::Gen;
use super::arith::Native;
use super::closures::quiet;
use super::go_type::{GoType, Typed};
use super::hash_spec::val_unbox_fn_expr;
use super::layout::{Code, call};
use super::list_cb_emit::{cb_is_pure, has_var_assign};
use super::trie_ops::trie_val_go_type;

impl<'a> Gen<'a> {
    pub(super) fn emit_trie_modify(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
        piped_expr: Option<&Expr>,
    ) -> Option<Typed<'a>> {
        let v_go = trie_val_go_type(
            self.trie_val_type(e.ty.as_deref())
                .or_else(|| self.trie_val_type(Self::last_arg_ty(args, piped_expr)))
                .as_ref(),
        )?;
        let k_expr = args.first()?.0;
        let f_expr = args.get(1)?.0;
        if !cb_is_pure(f_expr, 1) {
            return None;
        }
        let t_opt = args.get(2).map(|(x, _)| *x);
        let k_code = self.expr_into(k_expr, Some(&GoType::Scalar(Native::String)));
        let k_doc = if !quiet(f_expr) || t_opt.is_some_and(|t| !quiet(t)) {
            self.spill_typed(Typed {
                code: k_code,
                ty: Some(GoType::Scalar(Native::String)),
            })
            .code
            .doc
        } else {
            k_code.doc
        };
        let val_opt = Some(v_go.clone());
        let (cb_doc, t_doc) =
            if self.cb_is_quiet(f_expr) && t_opt.is_none_or(|t| !has_var_assign(t)) {
                let t_doc = self.eval_value_arg(t_opt, piped);
                let cb_doc = self.compile_cb1(f_expr, val_opt.clone(), val_opt.as_ref());
                (cb_doc, t_doc)
            } else if let Some(cb_doc) =
                self.try_partial_direct_cb(f_expr, slice::from_ref(&val_opt), val_opt.as_ref())
            {
                let t_doc = self.eval_value_arg(t_opt, piped);
                (cb_doc, t_doc)
            } else {
                let cb_t = self.eval_cb_spilled(f_expr);
                let t_doc = self.eval_value_arg(t_opt, piped);
                let cb_doc = self.finish_cb1_doc(cb_t, val_opt.clone(), val_opt.as_ref());
                (cb_doc, t_doc)
            };
        let fb = self.context();
        let v_ty = v_go.go_type();
        let callee = self
            .a
            .alloc_str(&format!("flickrt.TrieModifyTyped[{v_ty}]"));
        Some(Typed {
            code: Code::call(call(self.a, callee, [fb, k_doc, cb_doc, t_doc])),
            ty: None,
        })
    }

    pub(super) fn emit_trie_reduce(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
        piped_expr: Option<&Expr>,
    ) -> Option<Typed<'a>> {
        let zero_expr = args.first()?.0;
        let f_expr = args.get(1)?.0;
        if !cb_is_pure(f_expr, 3) {
            return None;
        }
        let val_go = trie_val_go_type(
            self.trie_val_type(Self::last_arg_ty(args, piped_expr))
                .as_ref(),
        );
        let acc_ty = self.go_type_of(e.ty.as_deref());
        if let Some(ref at) = acc_ty {
            self.register_go_type(at);
        }
        let t_opt = args.get(2).map(|(x, _)| *x);
        let z_code = self.expr_into(zero_expr, acc_ty.as_ref());
        let z_doc = if !quiet(f_expr) || t_opt.is_some_and(|t| !quiet(t)) {
            self.spill_typed(Typed {
                code: z_code,
                ty: acc_ty.clone(),
            })
            .code
            .doc
        } else {
            z_code.doc
        };
        let p_tys = [
            acc_ty.clone(),
            val_go.clone(),
            Some(GoType::Scalar(Native::String)),
        ];
        let (cb_doc, t_doc) = if self.cb_is_quiet(f_expr)
            && t_opt.is_none_or(|t| !has_var_assign(t))
        {
            let t_doc = self.eval_value_arg(t_opt, piped);
            let cb_doc = self.compile_cb3(f_expr, &p_tys, acc_ty.as_ref());
            (cb_doc, t_doc)
        } else if let Some(cb_doc) = self.try_partial_direct_cb(f_expr, &p_tys, acc_ty.as_ref()) {
            let t_doc = self.eval_value_arg(t_opt, piped);
            (cb_doc, t_doc)
        } else {
            let cb_t = self.eval_cb_spilled(f_expr);
            let t_doc = self.eval_value_arg(t_opt, piped);
            let cb_doc = self.finish_cb3_doc(cb_t, &p_tys, acc_ty.as_ref());
            (cb_doc, t_doc)
        };
        let v_ty = self.go_type_name(val_go.as_ref());
        let a_ty = self.go_type_name(acc_ty.as_ref());
        let unbox = match &val_go {
            Some(gt) => self.a.text(self.a.alloc_str(&val_unbox_fn_expr(gt))),
            None => self.a.text("nil"),
        };
        let fb = self.context();
        let callee = self
            .a
            .alloc_str(&format!("flickrt.TrieReduceTyped[{v_ty}, {a_ty}]"));
        Some(Typed {
            code: Code::call(call(self.a, callee, [fb, z_doc, cb_doc, t_doc, unbox])),
            ty: acc_ty,
        })
    }

    pub(super) fn emit_trie_map(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
        piped_expr: Option<&Expr>,
    ) -> Option<Typed<'a>> {
        let f_expr = args.first()?.0;
        if !cb_is_pure(f_expr, 2) {
            return None;
        }
        let in_v = trie_val_go_type(
            self.trie_val_type(Self::last_arg_ty(args, piped_expr))
                .as_ref(),
        );
        let out_v = trie_val_go_type(self.trie_val_type(e.ty.as_deref()).as_ref());
        if in_v.is_none() && out_v.is_none() {
            return None;
        }
        let t_opt = args.get(1).map(|(x, _)| *x);
        let p_tys = [in_v.clone(), Some(GoType::Scalar(Native::String))];
        let (cb_doc, t_doc) = if self.cb_is_quiet(f_expr)
            && t_opt.is_none_or(|t| !has_var_assign(t))
        {
            let t_doc = self.eval_value_arg(t_opt, piped);
            let cb_doc =
                self.compile_cb2(f_expr, p_tys[0].clone(), p_tys[1].clone(), out_v.as_ref());
            (cb_doc, t_doc)
        } else if let Some(cb_doc) = self.try_partial_direct_cb(f_expr, &p_tys, out_v.as_ref()) {
            let t_doc = self.eval_value_arg(t_opt, piped);
            (cb_doc, t_doc)
        } else {
            let cb_t = self.eval_cb_spilled(f_expr);
            let t_doc = self.eval_value_arg(t_opt, piped);
            let cb_doc =
                self.finish_cb2_doc(cb_t, p_tys[0].clone(), p_tys[1].clone(), out_v.as_ref());
            (cb_doc, t_doc)
        };
        let in_ty = self.go_type_name(in_v.as_ref());
        let out_ty = self.go_type_name(out_v.as_ref());
        let unbox = match &in_v {
            Some(gt) => self.a.text(self.a.alloc_str(&val_unbox_fn_expr(gt))),
            None => self.a.text("nil"),
        };
        let fb = self.context();
        let callee = self
            .a
            .alloc_str(&format!("flickrt.TrieMapTyped[{in_ty}, {out_ty}]"));
        Some(Typed {
            code: Code::call(call(self.a, callee, [fb, cb_doc, t_doc, unbox])),
            ty: None,
        })
    }

    pub(super) fn emit_trie_filter(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
        piped_expr: Option<&Expr>,
    ) -> Option<Typed<'a>> {
        let f_expr = args.first()?.0;
        if !cb_is_pure(f_expr, 2) {
            return None;
        }
        let val_go = trie_val_go_type(
            self.trie_val_type(e.ty.as_deref())
                .or_else(|| self.trie_val_type(Self::last_arg_ty(args, piped_expr)))
                .as_ref(),
        )?;
        let t_opt = args.get(1).map(|(x, _)| *x);
        let p_tys = [Some(val_go.clone()), Some(GoType::Scalar(Native::String))];
        let bool_gt = GoType::Scalar(Native::Bool);
        let (cb_doc, t_doc) = if self.cb_is_quiet(f_expr)
            && t_opt.is_none_or(|t| !has_var_assign(t))
        {
            let t_doc = self.eval_value_arg(t_opt, piped);
            let cb_doc =
                self.compile_cb2(f_expr, p_tys[0].clone(), p_tys[1].clone(), Some(&bool_gt));
            (cb_doc, t_doc)
        } else if let Some(cb_doc) = self.try_partial_direct_cb(f_expr, &p_tys, Some(&bool_gt)) {
            let t_doc = self.eval_value_arg(t_opt, piped);
            (cb_doc, t_doc)
        } else {
            let cb_t = self.eval_cb_spilled(f_expr);
            let t_doc = self.eval_value_arg(t_opt, piped);
            let cb_doc =
                self.finish_cb2_doc(cb_t, p_tys[0].clone(), p_tys[1].clone(), Some(&bool_gt));
            (cb_doc, t_doc)
        };
        let v_ty = val_go.go_type();
        let unbox = self.a.text(self.a.alloc_str(&val_unbox_fn_expr(&val_go)));
        let fb = self.context();
        let callee = self
            .a
            .alloc_str(&format!("flickrt.TrieFilterTyped[{v_ty}]"));
        Some(Typed {
            code: Code::call(call(self.a, callee, [fb, cb_doc, t_doc, unbox])),
            ty: None,
        })
    }
}
