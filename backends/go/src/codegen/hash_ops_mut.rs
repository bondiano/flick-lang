//! Typed Go lowering for `HashMap.insert`, `HashMap.remove`, `HashMap.modify`,
//! and streaming typed `HashMap.reduce` (with 3-arg callback compilation).

use std::slice;

use flick_ir::{Expr, Stage};
use flick_pretty::{Document, docvec};

use super::Gen;
use super::closures::quiet;
use super::go_type::{GoType, Typed};
use super::hash_ops::key_want_for;
use super::hash_spec::{
    HashKeyKind, classify_hash_key, key_box_fn_expr, key_unbox_fn_expr, map_val_go_type,
};
use super::layout::{Code, block, call, statement};
use super::list_cb_emit::{cb_is_pure, has_var_assign, peel_pure_lambda};
use super::list_conv::ListConvDirection;

impl<'a> Gen<'a> {
    pub(super) fn emit_hashmap_insert(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
        piped_expr: Option<&Expr>,
    ) -> Option<Typed<'a>> {
        let (k_go, v_go) = self
            .hashmap_kv_types(e.ty.as_deref())
            .or_else(|| self.hashmap_kv_types(Self::last_arg_ty(args, piped_expr)))?;
        let kind = classify_hash_key(k_go.as_ref());
        if matches!(kind, HashKeyKind::Dynamic) {
            return None;
        }
        let k_want = key_want_for(&kind);
        if let Some(ref kt) = k_want {
            self.register_go_type(kt);
        }
        let val_go = map_val_go_type(v_go.as_ref());
        let v_ty = self.go_type_name(val_go.as_ref());
        let v = self.eval_list_args(args, piped, &[k_want, val_go, None]);
        let fb = self.context();
        let a = self.a;
        let doc = match kind {
            HashKeyKind::Int => {
                let callee = a.alloc_str(&format!("flickrt.HashMapInsertInt[{v_ty}]"));
                call(a, callee, [fb, v[0].doc, v[1].doc, v[2].doc])
            }
            HashKeyKind::String => {
                let callee = a.alloc_str(&format!("flickrt.HashMapInsertString[{v_ty}]"));
                call(a, callee, [fb, v[0].doc, v[1].doc, v[2].doc])
            }
            HashKeyKind::Comparable(kt) => {
                let k_ty = kt.go_type();
                let box_k = a.text(a.alloc_str(&key_box_fn_expr(&kt)));
                let callee =
                    a.alloc_str(&format!("flickrt.HashMapInsertComparable[{k_ty}, {v_ty}]"));
                call(a, callee, [fb, v[0].doc, v[1].doc, v[2].doc, box_k])
            }
            HashKeyKind::Dynamic => unreachable!(),
        };
        Some(Typed {
            code: Code::call(doc),
            ty: None,
        })
    }

    pub(super) fn emit_hashmap_remove(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
        piped_expr: Option<&Expr>,
    ) -> Option<Typed<'a>> {
        let (k_go, v_go) = self
            .hashmap_kv_types(e.ty.as_deref())
            .or_else(|| self.hashmap_kv_types(Self::last_arg_ty(args, piped_expr)))?;
        let kind = classify_hash_key(k_go.as_ref());
        if matches!(kind, HashKeyKind::Dynamic) {
            return None;
        }
        let k_want = key_want_for(&kind);
        if let Some(ref kt) = k_want {
            self.register_go_type(kt);
        }
        let val_go = map_val_go_type(v_go.as_ref());
        let v_ty = self.go_type_name(val_go.as_ref());
        let v = self.eval_list_args(args, piped, &[k_want, None]);
        let fb = self.context();
        let a = self.a;
        let doc = match kind {
            HashKeyKind::Int => {
                let callee = a.alloc_str(&format!("flickrt.HashMapRemoveInt[{v_ty}]"));
                call(a, callee, [fb, v[0].doc, v[1].doc])
            }
            HashKeyKind::String => {
                let callee = a.alloc_str(&format!("flickrt.HashMapRemoveString[{v_ty}]"));
                call(a, callee, [fb, v[0].doc, v[1].doc])
            }
            HashKeyKind::Comparable(kt) => {
                let k_ty = kt.go_type();
                let box_k = a.text(a.alloc_str(&key_box_fn_expr(&kt)));
                let callee =
                    a.alloc_str(&format!("flickrt.HashMapRemoveComparable[{k_ty}, {v_ty}]"));
                call(a, callee, [fb, v[0].doc, v[1].doc, box_k])
            }
            HashKeyKind::Dynamic => unreachable!(),
        };
        Some(Typed {
            code: Code::call(doc),
            ty: None,
        })
    }

    pub(super) fn emit_hashmap_modify(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
        piped_expr: Option<&Expr>,
    ) -> Option<Typed<'a>> {
        let (k_go, v_go) = self
            .hashmap_kv_types(e.ty.as_deref())
            .or_else(|| self.hashmap_kv_types(Self::last_arg_ty(args, piped_expr)))?;
        let kind = classify_hash_key(k_go.as_ref());
        if matches!(kind, HashKeyKind::Dynamic) {
            return None;
        }
        let k_expr = args.first()?.0;
        let f_expr = args.get(1)?.0;
        if !cb_is_pure(f_expr, 1) {
            return None;
        }
        let m_opt = args.get(2).map(|(x, _)| *x);
        let k_want = key_want_for(&kind);
        if let Some(ref kt) = k_want {
            self.register_go_type(kt);
        }
        let val_go = map_val_go_type(v_go.as_ref());
        let k_code = self.expr_into(k_expr, k_want.as_ref());
        let k_doc = if !quiet(f_expr) || m_opt.is_some_and(|m| !quiet(m)) {
            self.spill_typed(Typed {
                code: k_code,
                ty: k_want,
            })
            .code
            .doc
        } else {
            k_code.doc
        };
        let (cb_doc, m_doc) =
            if self.cb_is_quiet(f_expr) && m_opt.is_none_or(|m| !has_var_assign(m)) {
                let m_doc = self.eval_value_arg(m_opt, piped);
                let cb_doc = self.compile_cb1(f_expr, val_go.clone(), val_go.as_ref());
                (cb_doc, m_doc)
            } else if let Some(cb_doc) =
                self.try_partial_direct_cb(f_expr, slice::from_ref(&val_go), val_go.as_ref())
            {
                let m_doc = self.eval_value_arg(m_opt, piped);
                (cb_doc, m_doc)
            } else {
                let cb_v = self.expr(f_expr);
                let cb_s = self.spill(cb_v);
                let m_doc = self.eval_value_arg(m_opt, piped);
                let cb_doc = self.dynamic_cb1(cb_s.doc, val_go.as_ref(), val_go.as_ref());
                (cb_doc, m_doc)
            };
        let fb = self.context();
        let a = self.a;
        let doc = match kind {
            HashKeyKind::Int => call(a, "flickrt.HashMapModifyInt", [fb, k_doc, cb_doc, m_doc]),
            HashKeyKind::String => {
                call(a, "flickrt.HashMapModifyString", [fb, k_doc, cb_doc, m_doc])
            }
            HashKeyKind::Comparable(kt) => {
                let box_k = a.text(a.alloc_str(&key_box_fn_expr(&kt)));
                call(
                    a,
                    "flickrt.HashMapModifyComparable",
                    [fb, k_doc, cb_doc, m_doc, box_k],
                )
            }
            HashKeyKind::Dynamic => unreachable!(),
        };
        Some(Typed {
            code: Code::call(doc),
            ty: None,
        })
    }

    pub(super) fn emit_hashmap_reduce(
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
        let m_ty = Self::last_arg_ty(args, piped_expr);
        let (k_go, v_go) = self.hashmap_kv_types(m_ty)?;
        let kind = classify_hash_key(k_go.as_ref());
        if matches!(kind, HashKeyKind::Dynamic) {
            return None;
        }
        let k_want = key_want_for(&kind)?;
        self.register_go_type(&k_want);
        let val_go = map_val_go_type(v_go.as_ref());
        let acc_ty = self.go_type_of(e.ty.as_deref());
        if let Some(ref at) = acc_ty {
            self.register_go_type(at);
        }
        let m_opt = args.get(2).map(|(x, _)| *x);
        let z_code = self.expr_into(zero_expr, acc_ty.as_ref());
        let z_doc = if !quiet(f_expr) || m_opt.is_some_and(|m| !quiet(m)) {
            self.spill_typed(Typed {
                code: z_code,
                ty: acc_ty.clone(),
            })
            .code
            .doc
        } else {
            z_code.doc
        };
        let p_tys = [acc_ty.clone(), val_go.clone(), Some(k_want.clone())];
        let (cb_doc, m_doc) = if self.cb_is_quiet(f_expr)
            && m_opt.is_none_or(|m| !has_var_assign(m))
        {
            let m_doc = self.eval_value_arg(m_opt, piped);
            let cb_doc = self.compile_cb3(f_expr, &p_tys, acc_ty.as_ref());
            (cb_doc, m_doc)
        } else if let Some(cb_doc) = self.try_partial_direct_cb(f_expr, &p_tys, acc_ty.as_ref()) {
            let m_doc = self.eval_value_arg(m_opt, piped);
            (cb_doc, m_doc)
        } else {
            let cb_v = self.expr(f_expr);
            let cb_s = self.spill(cb_v);
            let m_doc = self.eval_value_arg(m_opt, piped);
            let cb_doc = self.dynamic_cb3(
                cb_s.doc,
                acc_ty.as_ref(),
                val_go.as_ref(),
                Some(&k_want),
                acc_ty.as_ref(),
            );
            (cb_doc, m_doc)
        };
        let v_ty = self.go_type_name(val_go.as_ref());
        let a_ty = self.go_type_name(acc_ty.as_ref());
        let fb = self.context();
        let a = self.a;
        let doc = match kind {
            HashKeyKind::Int => {
                let callee = a.alloc_str(&format!("flickrt.HashMapReduceInt[{v_ty}, {a_ty}]"));
                call(a, callee, [fb, z_doc, cb_doc, m_doc])
            }
            HashKeyKind::String => {
                let callee = a.alloc_str(&format!("flickrt.HashMapReduceString[{v_ty}, {a_ty}]"));
                call(a, callee, [fb, z_doc, cb_doc, m_doc])
            }
            HashKeyKind::Comparable(kt) => {
                let k_ty = kt.go_type();
                let unbox_k = a.text(a.alloc_str(&key_unbox_fn_expr(&kt)));
                let callee = a.alloc_str(&format!(
                    "flickrt.HashMapReduceComparable[{k_ty}, {v_ty}, {a_ty}]"
                ));
                call(a, callee, [fb, z_doc, cb_doc, m_doc, unbox_k])
            }
            HashKeyKind::Dynamic => unreachable!(),
        };
        Some(Typed {
            code: Code::call(doc),
            ty: acc_ty,
        })
    }

    fn compile_cb3(
        &mut self,
        cb_expr: &Expr,
        p_tys: &[Option<GoType>; 3],
        ret_ty: Option<&GoType>,
    ) -> Document<'a> {
        if let Some(direct) = self.try_direct_fn_ref(cb_expr, p_tys, ret_ty) {
            return direct;
        }
        if let Some(partial) = self.try_partial_direct_cb(cb_expr, p_tys, ret_ty) {
            return partial;
        }
        if let Some((params, body)) = peel_pure_lambda(cb_expr, 3) {
            return self.emit_lambda_cb(&[params[0], params[1], params[2]], p_tys, ret_ty, body);
        }
        let cb_v = self.expr(cb_expr);
        let cb_s = self.spill(cb_v);
        self.dynamic_cb3(
            cb_s.doc,
            p_tys[0].as_ref(),
            p_tys[1].as_ref(),
            p_tys[2].as_ref(),
            ret_ty,
        )
    }

    fn dynamic_cb3(
        &mut self,
        fn_doc: Document<'a>,
        p0_ty: Option<&GoType>,
        p1_ty: Option<&GoType>,
        p2_ty: Option<&GoType>,
        ret_ty: Option<&GoType>,
    ) -> Document<'a> {
        let a = self.a;
        let box_arg = |g: &mut Self, ty: Option<&GoType>, name: &'static str| match ty {
            Some(gt) => {
                g.record_boundary_conv(ListConvDirection::Box, gt);
                gt.box_if_needed(a, a.text(name))
            }
            None => a.text(name),
        };
        let b0 = box_arg(self, p0_ty, "p0");
        let b1 = box_arg(self, p1_ty, "p1");
        let b2 = box_arg(self, p2_ty, "p2");
        let applied = call(a, "flickrt.Apply3", [a.text("fb"), fn_doc, b0, b1, b2]);
        let res = match ret_ty {
            Some(gt) => {
                self.record_boundary_conv(ListConvDirection::Unbox, gt);
                gt.unbox_doc(a, applied)
            }
            None => applied,
        };
        let t0 = self.go_type_name(p0_ty);
        let t1 = self.go_type_name(p1_ty);
        let t2 = self.go_type_name(p2_ty);
        let tr = self.go_type_name(ret_ty);
        docvec![
            a,
            "func(fb *flickrt.Fiber, p0 ",
            t0,
            ", p1 ",
            t1,
            ", p2 ",
            t2,
            ") ",
            tr,
            " ",
            block(a, [statement(a, docvec![a, "return ", res])])
        ]
    }
}
