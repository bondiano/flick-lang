//! Typed Go slice (`[]T`) lowering for higher-order `List` transformations:
//! `map`, `map_indexed`, `filter`, `filter_map`, `flat_map`, `fold_left`,
//! `fold_right`, and `initialize`.

use flick_ir::{Expr, Stage};
use flick_pretty::docvec;

use super::Gen;
use super::arith::Native;
use super::go_type::{GoType, OptPayload, OptRepr, Typed};
use super::layout::{Code, block, call, statement};
use super::list_cb_emit::{cb_is_pure, cb_return_ty, has_var_assign};
use super::list_typed_loops::TypedBinaryCb;

impl<'a> Gen<'a> {
    pub(super) fn try_callback_list_call(
        &mut self,
        e: &Expr,
        from: &str,
        export: &str,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        match (from, export) {
            ("flick:rt", "listMap") => self.emit_list_map(e, args, piped),
            ("flick:rt", "listMapIndexed") => self.emit_list_map_indexed(e, args, piped),
            ("flick:rt", "listFilter") | ("flick:Array", "filter") => {
                self.emit_list_filter(e, args, piped)
            }
            ("flick:rt", "listFilterMap") => self.emit_list_filter_map(e, args, piped),
            ("flick:rt", "listFlatMap") => self.emit_list_flat_map(e, args, piped),
            ("flick:rt", "listFold") => self.emit_list_fold(e, false, args, piped),
            ("flick:rt", "listFoldRight") => self.emit_list_fold(e, true, args, piped),
            ("flick:rt", "listInitialize") => self.emit_list_initialize(e, args, piped),
            ("flick:Array", "mapAccum") => self.emit_list_map_accum(e, args, piped),
            _ => self.try_search_or_sort_list_call(e, from, export, args, piped),
        }
    }

    fn emit_list_map(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let GoType::List(in_elem) = self.arg_expr_or_piped_ty(1, args, piped)? else {
            return None;
        };
        let Some(GoType::List(out_elem)) = self.go_type_of(e.ty.as_deref()) else {
            return None;
        };
        let out_gt = GoType::List(out_elem.clone());
        let cb_expr = args.first()?.0;
        if !cb_is_pure(cb_expr, 1) {
            return None;
        }
        let xs_opt = args.get(1).map(|(x, _)| *x);
        if let Some(looped) = self.try_inline_typed_map(cb_expr, xs_opt, piped, &in_elem, &out_elem)
        {
            return Some(looped);
        }
        self.register_go_type(&in_elem);
        self.register_go_type(&out_gt);
        let in_list = GoType::List(in_elem.clone());
        let (xs_doc, cb_doc) = self.eval_unary_cb_and_slice(
            cb_expr,
            xs_opt,
            piped,
            &in_list,
            (Some(*in_elem), Some(*out_elem)),
        );
        Some(Typed {
            code: Code::call(call(
                self.a,
                "flickrt.ListMapSlice",
                [self.context(), xs_doc, cb_doc],
            )),
            ty: Some(out_gt),
        })
    }

    fn emit_list_map_indexed(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let GoType::List(in_elem) = self.arg_expr_or_piped_ty(1, args, piped)? else {
            return None;
        };
        let Some(GoType::List(out_elem)) = self.go_type_of(e.ty.as_deref()) else {
            return None;
        };
        let out_gt = GoType::List(out_elem.clone());
        let cb_expr = args.first()?.0;
        if !cb_is_pure(cb_expr, 2) {
            return None;
        }
        self.register_go_type(&in_elem);
        self.register_go_type(&out_gt);
        let in_list = GoType::List(in_elem.clone());
        let (xs_doc, cb_doc) = self.eval_binary_cb_and_slice(
            cb_expr,
            args.get(1).map(|(x, _)| *x),
            piped,
            &in_list,
            (Some(GoType::Scalar(Native::Int)), Some(*in_elem)),
            Some(out_elem.as_ref()),
        );
        Some(Typed {
            code: Code::call(call(
                self.a,
                "flickrt.ListMapIndexedSlice",
                [self.context(), xs_doc, cb_doc],
            )),
            ty: Some(out_gt),
        })
    }

    fn emit_list_filter(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let GoType::List(elem_box) = self
            .arg_expr_or_piped_ty(1, args, piped)
            .or_else(|| self.go_type_of(e.ty.as_deref()))?
        else {
            return None;
        };
        let elem = (*elem_box).clone();
        let list_gt = GoType::List(elem_box);
        let cb_expr = args.first()?.0;
        if !cb_is_pure(cb_expr, 1) {
            return None;
        }
        let xs_opt = args.get(1).map(|(x, _)| *x);
        if let Some(looped) = self.try_inline_typed_filter(cb_expr, xs_opt, piped, &elem) {
            return Some(looped);
        }
        self.register_go_type(&list_gt);
        let (xs_doc, cb_doc) = self.eval_unary_cb_and_slice(
            cb_expr,
            xs_opt,
            piped,
            &list_gt,
            (Some(elem), Some(GoType::Scalar(Native::Bool))),
        );
        Some(Typed {
            code: Code::call(call(
                self.a,
                "flickrt.ListFilterSlice",
                [self.context(), xs_doc, cb_doc],
            )),
            ty: Some(list_gt),
        })
    }

    fn emit_list_filter_map(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let GoType::List(in_elem) = self.arg_expr_or_piped_ty(1, args, piped)? else {
            return None;
        };
        let Some(GoType::List(out_elem)) = self.go_type_of(e.ty.as_deref()) else {
            return None;
        };
        let out_gt = GoType::List(out_elem.clone());
        let cb_expr = args.first()?.0;
        let opt_repr = cb_return_ty(cb_expr, 1).and_then(|rt| self.opt_repr_of(Some(rt)))?;
        if !cb_is_pure(cb_expr, 1) {
            return None;
        }
        self.register_go_type(&in_elem);
        self.register_go_type(&out_gt);
        let in_list = GoType::List(in_elem.clone());
        let (xs_doc, raw_cb) = self.eval_unary_cb_and_slice(
            cb_expr,
            args.get(1).map(|(x, _)| *x),
            piped,
            &in_list,
            (Some(*in_elem.clone()), Some(GoType::Opt(opt_repr.clone()))),
        );
        let a = self.a;
        let in_ty = a.alloc_str(&in_elem.go_type());
        let out_ty = a.alloc_str(&out_elem.go_type());
        let opt_call = call(a, raw_cb, [a.text("fb"), a.text("p0")]);
        let (val_doc, ok_doc) = match &opt_repr {
            OptRepr::BoolSentinel => (
                a.text("o == flickrt.OptBoolTrue"),
                a.text("o != flickrt.OptBoolNone"),
            ),
            OptRepr::Flag(OptPayload::Value) => {
                (out_elem.unbox_doc(a, a.text("o.Val")), a.text("o.Ok"))
            }
            OptRepr::Flag(_) => (a.text("o.Val"), a.text("o.Ok")),
            OptRepr::RefSentinel => (
                out_elem.unbox_doc(a, a.text("o.Unwrap()")),
                a.text("o.IsSome()"),
            ),
        };
        let adapt = docvec![
            a,
            "func(fb *flickrt.Fiber, p0 ",
            in_ty,
            ") (",
            out_ty,
            ", bool) { o := ",
            opt_call,
            "; if !(",
            ok_doc,
            ") { var z ",
            out_ty,
            "; return z, false }; return ",
            val_doc,
            ", true }"
        ];
        Some(Typed {
            code: Code::call(call(
                a,
                "flickrt.ListFilterMapSlice",
                [self.context(), xs_doc, adapt],
            )),
            ty: Some(out_gt),
        })
    }

    fn emit_list_flat_map(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let GoType::List(in_elem) = self.arg_expr_or_piped_ty(1, args, piped)? else {
            return None;
        };
        let Some(out_gt @ GoType::List(_)) = self.go_type_of(e.ty.as_deref()) else {
            return None;
        };
        let cb_expr = args.first()?.0;
        if !cb_is_pure(cb_expr, 1) {
            return None;
        }
        self.register_go_type(&in_elem);
        self.register_go_type(&out_gt);
        let in_list = GoType::List(in_elem.clone());
        let (xs_doc, cb_doc) = self.eval_unary_cb_and_slice(
            cb_expr,
            args.get(1).map(|(x, _)| *x),
            piped,
            &in_list,
            (Some(*in_elem), Some(out_gt.clone())),
        );
        Some(Typed {
            code: Code::call(call(
                self.a,
                "flickrt.ListFlatMapSlice",
                [self.context(), xs_doc, cb_doc],
            )),
            ty: Some(out_gt),
        })
    }

    fn emit_list_fold(
        &mut self,
        e: &Expr,
        right: bool,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let GoType::List(elem) = self.arg_expr_or_piped_ty(2, args, piped)? else {
            return None;
        };
        let cb_expr = args.first()?.0;
        let init_expr = args.get(1)?.0;
        if !cb_is_pure(cb_expr, 2) {
            return None;
        }
        let acc_ty = self
            .go_type_of(e.ty.as_deref())
            .or_else(|| self.go_type_of(init_expr.ty.as_deref()));
        let xs_opt = args.get(2).map(|(x, _)| *x);
        if !right
            && let Some(looped) =
                self.try_inline_typed_fold(cb_expr, init_expr, xs_opt, piped, &elem, acc_ty.clone())
        {
            return Some(looped);
        }
        self.register_go_type(&elem);
        if let Some(ref at) = acc_ty {
            self.register_go_type(at);
        }
        let list_gt = GoType::List(elem.clone());
        let can_inline = self.cb_is_quiet(cb_expr)
            && !has_var_assign(init_expr)
            && xs_opt.is_none_or(|x| !has_var_assign(x));
        let pair_tys = if right {
            (Some(*elem), acc_ty.clone())
        } else {
            (acc_ty.clone(), Some(*elem))
        };
        let (init_doc, xs_doc, cb_doc) = if can_inline {
            let init_c = self.expr_into(init_expr, acc_ty.as_ref());
            let init_s = self.spill_typed(Typed {
                code: init_c,
                ty: acc_ty.clone(),
            });
            let xs_d = self.eval_slice_arg(xs_opt, piped, &list_gt);
            let cb_d = self.compile_cb2(cb_expr, pair_tys.0, pair_tys.1, acc_ty.as_ref());
            (init_s.code.doc, xs_d, cb_d)
        } else {
            let cb_v = self.expr(cb_expr);
            let cb_s = self.spill(cb_v);
            let init_c = self.expr_into(init_expr, acc_ty.as_ref());
            let init_s = self.spill_typed(Typed {
                code: init_c,
                ty: acc_ty.clone(),
            });
            let xs_d = self.eval_slice_arg(xs_opt, piped, &list_gt);
            let cb_d = self.dynamic_cb2(
                cb_s.doc,
                pair_tys.0.as_ref(),
                pair_tys.1.as_ref(),
                acc_ty.as_ref(),
            );
            (init_s.code.doc, xs_d, cb_d)
        };
        let fn_name = if right {
            "flickrt.ListFoldRightSlice"
        } else {
            "flickrt.ListFoldSlice"
        };
        Some(Typed {
            code: Code::call(call(
                self.a,
                fn_name,
                [self.context(), init_doc, xs_doc, cb_doc],
            )),
            ty: acc_ty,
        })
    }

    fn emit_list_initialize(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let Some(GoType::List(elem)) = self.go_type_of(e.ty.as_deref()) else {
            return None;
        };
        let out_gt = GoType::List(elem.clone());
        let n_expr = args.first()?.0;
        let cb_expr = args.get(1).map(|(x, _)| *x)?;
        if piped.is_some() || !cb_is_pure(cb_expr, 1) {
            return None;
        }
        self.register_go_type(&out_gt);
        let n_c = self.expr_into(n_expr, Some(&GoType::Scalar(Native::Int)));
        let n_s = self.spill_typed(Typed {
            code: n_c,
            ty: Some(GoType::Scalar(Native::Int)),
        });
        let cb_doc = if self.cb_is_quiet(cb_expr) {
            self.compile_cb1(
                cb_expr,
                Some(GoType::Scalar(Native::Int)),
                Some(elem.as_ref()),
            )
        } else {
            let cb_v = self.expr(cb_expr);
            let cb_s = self.spill(cb_v);
            self.dynamic_cb1(
                cb_s.doc,
                Some(&GoType::Scalar(Native::Int)),
                Some(elem.as_ref()),
            )
        };
        Some(Typed {
            code: Code::call(call(
                self.a,
                "flickrt.ListInitializeSlice",
                [self.context(), n_s.code.doc, cb_doc],
            )),
            ty: Some(out_gt),
        })
    }

    pub(super) fn try_inline_typed_fold(
        &mut self,
        cb_expr: &Expr,
        init_expr: &Expr,
        xs_opt: Option<&Expr>,
        piped: Option<&(Typed<'a>, Stage)>,
        elem: &GoType,
        acc_ty: Option<GoType>,
    ) -> Option<Typed<'a>> {
        if !self.specialized || self.generator {
            return None;
        }
        if piped.is_none()
            && let Some(s_expr) = xs_opt.and_then(|xs| self.match_string_chars(xs))
            && let Some(fused) =
                self.try_inline_chars_fold(cb_expr, init_expr, s_expr, false, acc_ty.clone())
        {
            return Some(fused);
        }
        let cb = self.classify_typed_binary(cb_expr, acc_ty.as_ref(), elem)?;
        let list_gt = GoType::List(Box::new(elem.clone()));
        self.register_go_type(&list_gt);
        if let Some(ref at) = acc_ty {
            self.register_go_type(at);
        }
        let (init_code, xs_code) = match (xs_opt, piped) {
            (Some(xs_e), _) => {
                let pair =
                    self.ordered_into(&[init_expr, xs_e], &[acc_ty.clone(), Some(list_gt.clone())]);
                (pair[0], pair[1])
            }
            (None, Some((pv, _))) => {
                let xs_c = self.coerce(pv.clone(), Some(&list_gt));
                let ic = self.expr_into(init_expr, acc_ty.as_ref());
                (ic, xs_c)
            }
            (None, None) => return None,
        };
        let a = self.a;
        let (t_in, t_acc, t_el) = (self.temp(), self.temp(), self.temp());
        let list_ty = self.go_type_name(Some(&list_gt));
        let acc_ty_name = self.go_type_name(acc_ty.as_ref());
        self.emit(docvec![a, "var ", t_in, " ", list_ty, " = ", xs_code.doc]);
        self.emit(docvec![
            a,
            "var ",
            t_acc,
            " ",
            acc_ty_name,
            " = ",
            init_code.doc
        ]);
        self.emit_guard(t_acc);
        let (mut stmts, next_acc) = self.in_loop_scope(Some(t_el), |g| {
            g.emit_typed_fold_step(&cb, t_acc, t_el, acc_ty.as_ref(), elem)
        });
        stmts.push(statement(a, docvec![a, t_acc, " = ", next_acc.doc]).into());
        self.emit(docvec![
            a,
            "for _, ",
            t_el,
            " := range ",
            t_in,
            " ",
            block(a, stmts)
        ]);
        Some(Typed {
            code: self.code(t_acc),
            ty: acc_ty,
        })
    }

    pub(super) fn emit_typed_fold_step(
        &mut self,
        cb: &TypedBinaryCb<'_>,
        t_acc: &'a str,
        t_el: &'a str,
        acc_ty: Option<&GoType>,
        elem: &GoType,
    ) -> Code<'a> {
        let a = self.a;
        match cb {
            TypedBinaryCb::Lambda(p0, p1, body) => {
                self.bind_loop_param(p0, a.text(t_acc), acc_ty.cloned());
                self.bind_loop_param(p1, a.text(t_el), Some(elem.clone()));
                self.expr_into(body, acc_ty)
            }
            TypedBinaryCb::Scalar(sm) => {
                self.scalar_method_call(*sm, &[Code::leaf(a, t_acc), Code::leaf(a, t_el)])
                    .code
            }
            TypedBinaryCb::Direct(d) => {
                if let Some(m) = &d.module {
                    self.reads(m);
                }
                if let Some(gt) = &d.ret {
                    self.register_go_type(gt);
                }
                let a0 = self.coerce(
                    Typed {
                        code: self.code(t_acc),
                        ty: acc_ty.cloned(),
                    },
                    d.p0.as_ref(),
                );
                let a1 = self.coerce(
                    Typed {
                        code: self.code(t_el),
                        ty: Some(elem.clone()),
                    },
                    d.p1.as_ref(),
                );
                let c = if d.takes_fiber {
                    Code::call(call(
                        a,
                        a.alloc_str(&d.func),
                        [self.context(), a0.doc, a1.doc],
                    ))
                } else {
                    Code::call(call(a, a.alloc_str(&d.func), [a0.doc, a1.doc]))
                };
                self.coerce(
                    Typed {
                        code: c,
                        ty: d.ret.clone(),
                    },
                    acc_ty,
                )
            }
        }
    }
}
