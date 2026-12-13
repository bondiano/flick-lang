//! Typed Go slice (`[]T`) lowering for predicates, searches, partitions,
//! `zipWith`, stable `sort_by`, and `"flick:rt"` list class helpers.

use flick_ir::{BinOp, Expr, Stage};
use flick_pretty::{Document, docvec};

use super::Gen;
use super::adt::AdtOps;
use super::arith::Native;
use super::derive_ops::TypedMethod;
use super::go_type::{GoType, OptRepr, Typed};
use super::layout::{Code, call};
use super::list_cb_emit::{cb_is_pure, has_var_assign};
use super::list_ops_get::{elem_value_box_fn, slice_opt};
use super::list_typed::elem_cmp_fn_expr;
use super::scalar_ops::ScalarMethod;
use super::typed::resolve_scalar_method_head;

impl<'a> Gen<'a> {
    pub(super) fn try_search_or_sort_list_call(
        &mut self,
        e: &Expr,
        from: &str,
        export: &str,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        match (from, export) {
            ("flick:rt", "listAny" | "listAll") | ("flick:Array", "countBy") => {
                self.emit_list_pred_scalar(export, args, piped)
            }
            ("flick:rt", "listFindIndex") | ("flick:Array", "findLastIndex") => {
                self.emit_list_find_index(export, args, piped)
            }
            ("flick:rt", "listFind") | ("flick:Array", "findLast") => {
                self.emit_list_find(e, export, args, piped)
            }
            ("flick:Array", "takeWhile" | "dropWhile") => {
                self.emit_list_while(e, export, args, piped)
            }
            ("flick:rt", "listPartition") | ("flick:Array", "span") => {
                self.emit_list_partition_or_span(e, export, args, piped)
            }
            ("flick:Array", "zipWith") => self.emit_list_zip_with(e, args, piped),
            ("flick:rt", "listSortBy") => self.emit_list_sort_by(e, args, piped),
            ("flick:rt", "listEquals" | "listCompare") => {
                self.emit_list_eq_or_cmp(export, args, piped)
            }
            ("flick:rt", "listHash" | "listShow") => {
                self.emit_list_hash_or_show(export, args, piped)
            }
            _ => None,
        }
    }

    fn emit_list_pred_scalar(
        &mut self,
        export: &str,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let GoType::List(elem) = self.arg_expr_or_piped_ty(1, args, piped)? else {
            return None;
        };
        let cb_expr = args.first()?.0;
        if !cb_is_pure(cb_expr, 1) {
            return None;
        }
        let xs_opt = args.get(1).map(|(x, _)| *x);
        if let Some(looped) = self.try_inline_typed_pred(export, cb_expr, xs_opt, piped, &elem) {
            return Some(looped);
        }
        self.register_go_type(&elem);
        let list_gt = GoType::List(elem.clone());
        let (xs_doc, cb_doc) = self.eval_unary_cb_and_slice(
            cb_expr,
            xs_opt,
            piped,
            &list_gt,
            (Some(*elem), Some(GoType::Scalar(Native::Bool))),
        );
        let (fn_name, res_scalar) = match export {
            "listAny" => ("flickrt.ListAnySlice", Native::Bool),
            "listAll" => ("flickrt.ListAllSlice", Native::Bool),
            _ => ("flickrt.ListCountBySlice", Native::Int),
        };
        Some(Typed {
            code: Code::call(call(self.a, fn_name, [self.context(), xs_doc, cb_doc])),
            ty: Some(GoType::Scalar(res_scalar)),
        })
    }

    fn emit_list_find_index(
        &mut self,
        export: &str,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let GoType::List(elem) = self.arg_expr_or_piped_ty(1, args, piped)? else {
            return None;
        };
        let cb_expr = args.first()?.0;
        if !cb_is_pure(cb_expr, 1) {
            return None;
        }
        self.register_go_type(&elem);
        let list_gt = GoType::List(elem.clone());
        let (xs_doc, cb_doc) = self.eval_unary_cb_and_slice(
            cb_expr,
            args.get(1).map(|(x, _)| *x),
            piped,
            &list_gt,
            (Some(*elem), Some(GoType::Scalar(Native::Bool))),
        );
        let fn_name = if export == "listFindIndex" {
            "flickrt.ListFindIndexSlice"
        } else {
            "flickrt.ListFindLastIndexSlice"
        };
        let opt_i32 = GoType::Opt(OptRepr::Flag(super::go_type::OptPayload::Int));
        Some(Typed {
            code: Code::call(call(self.a, fn_name, [self.context(), xs_doc, cb_doc])),
            ty: Some(opt_i32),
        })
    }

    fn emit_list_find(
        &mut self,
        e: &Expr,
        export: &str,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let GoType::List(elem) = self.arg_expr_or_piped_ty(1, args, piped)? else {
            return None;
        };
        let Some(GoType::Opt(repr)) = self.go_type_of(e.ty.as_deref()) else {
            return None;
        };
        let cb_expr = args.first()?.0;
        if !cb_is_pure(cb_expr, 1) {
            return None;
        }
        self.register_go_type(&elem);
        let list_gt = GoType::List(elem.clone());
        let (xs_doc, cb_doc) = self.eval_unary_cb_and_slice(
            cb_expr,
            args.get(1).map(|(x, _)| *x),
            piped,
            &list_gt,
            (Some((*elem).clone()), Some(GoType::Scalar(Native::Bool))),
        );
        let a = self.a;
        let last = export == "findLast";
        let code = match &repr {
            OptRepr::BoolSentinel => Code::call(call(
                a,
                if last {
                    "flickrt.ListFindLastBool"
                } else {
                    "flickrt.ListFindBool"
                },
                [self.context(), xs_doc, cb_doc],
            )),
            OptRepr::Flag(_) => {
                let f = if last {
                    "flickrt.ListFindLastOpt"
                } else {
                    "flickrt.ListFindOpt"
                };
                slice_opt(
                    a,
                    call(a, f, [self.context(), xs_doc, cb_doc]),
                    &elem,
                    &repr,
                )
            }
            OptRepr::RefSentinel => {
                let box_fn = elem_value_box_fn(&elem);
                Code::call(call(
                    a,
                    if last {
                        "flickrt.ListFindLastRef"
                    } else {
                        "flickrt.ListFindRef"
                    },
                    [self.context(), xs_doc, cb_doc, a.text(a.alloc_str(&box_fn))],
                ))
            }
        };
        Some(Typed {
            code,
            ty: Some(GoType::Opt(repr)),
        })
    }

    fn emit_list_while(
        &mut self,
        e: &Expr,
        export: &str,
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
        self.register_go_type(&list_gt);
        let (xs_doc, cb_doc) = self.eval_unary_cb_and_slice(
            cb_expr,
            args.get(1).map(|(x, _)| *x),
            piped,
            &list_gt,
            (Some(elem), Some(GoType::Scalar(Native::Bool))),
        );
        let fn_name = if export == "takeWhile" {
            "flickrt.ListTakeWhileSlice"
        } else {
            "flickrt.ListDropWhileSlice"
        };
        Some(Typed {
            code: Code::call(call(self.a, fn_name, [self.context(), xs_doc, cb_doc])),
            ty: Some(list_gt),
        })
    }

    fn emit_list_partition_or_span(
        &mut self,
        e: &Expr,
        export: &str,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let GoType::List(elem) = self.arg_expr_or_piped_ty(1, args, piped)? else {
            return None;
        };
        let Some(GoType::Tuple(out_tup)) = self.go_type_of(e.ty.as_deref()) else {
            return None;
        };
        if out_tup.fields.len() != 2 {
            return None;
        }
        let cb_expr = args.first()?.0;
        if !cb_is_pure(cb_expr, 1) {
            return None;
        }
        let et = elem.go_type();
        let ot = out_tup.go_type();
        let out_gt = GoType::Tuple(out_tup);
        self.register_go_type(&out_gt);
        let list_gt = GoType::List(elem.clone());
        let (xs_doc, cb_doc) = self.eval_unary_cb_and_slice(
            cb_expr,
            args.get(1).map(|(x, _)| *x),
            piped,
            &list_gt,
            (Some(*elem), Some(GoType::Scalar(Native::Bool))),
        );
        let fn_name = if export == "listPartition" {
            "flickrt.ListPartitionSlice"
        } else {
            "flickrt.ListSpanSlice"
        };
        let f_pack = self.a.alloc_str(&format!(
            "func(l, r []{et}) {ot} {{ return {ot}{{f0: l, f1: r}} }}"
        ));
        Some(Typed {
            code: Code::call(call(
                self.a,
                fn_name,
                [self.context(), xs_doc, cb_doc, self.a.text(f_pack)],
            )),
            ty: Some(out_gt),
        })
    }

    fn emit_list_zip_with(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        // Data-last signature: `zipWith that f self` (`[0] = that: []B, [1] = f: A -> B -> C, [2] = self: []A`).
        let GoType::List(elem_b) = self.arg_expr_or_piped_ty(0, args, piped)? else {
            return None;
        };
        let GoType::List(elem_a) = self.arg_expr_or_piped_ty(2, args, piped)? else {
            return None;
        };
        let Some(GoType::List(elem_c)) = self.go_type_of(e.ty.as_deref()) else {
            return None;
        };
        let that_expr = args.first()?.0;
        let cb_expr = args.get(1)?.0;
        if !cb_is_pure(cb_expr, 2) {
            return None;
        }
        let out_gt = GoType::List(elem_c.clone());
        self.register_go_type(&elem_a);
        self.register_go_type(&elem_b);
        self.register_go_type(&out_gt);
        let list_a = GoType::List(elem_a.clone());
        let list_b = GoType::List(elem_b.clone());
        let self_opt = args.get(2).map(|(x, _)| *x);
        let that_c = self.expr_into(that_expr, Some(&list_b));
        let that_s = self.spill_typed(Typed {
            code: that_c,
            ty: Some(list_b),
        });
        let (self_doc, cb_doc) = if self.cb_is_quiet(cb_expr)
            && self_opt.is_none_or(|x| !has_var_assign(x))
        {
            let sd = self.eval_slice_arg(self_opt, piped, &list_a);
            let cd = self.compile_cb2(cb_expr, Some(*elem_a), Some(*elem_b), Some(elem_c.as_ref()));
            (sd, cd)
        } else {
            let cv = self.expr(cb_expr);
            let cs = self.spill(cv);
            let sd = self.eval_slice_arg(self_opt, piped, &list_a);
            let cd = self.dynamic_cb2(
                cs.doc,
                Some(elem_a.as_ref()),
                Some(elem_b.as_ref()),
                Some(elem_c.as_ref()),
            );
            (sd, cd)
        };
        Some(Typed {
            code: Code::call(call(
                self.a,
                "flickrt.ListZipWithSlice",
                [self.context(), self_doc, that_s.code.doc, cb_doc],
            )),
            ty: Some(out_gt),
        })
    }

    fn emit_list_sort_by(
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
        let elem = *elem_box;
        let list_gt = GoType::List(Box::new(elem.clone()));
        let cb_expr = args.first()?.0;
        if !cb_is_pure(cb_expr, 2) {
            return None;
        }
        self.register_go_type(&list_gt);
        let xs_opt = args.get(1).map(|(x, _)| *x);
        if self.is_native_int_sort(cb_expr, &elem) {
            let xs_doc = self.eval_slice_arg(xs_opt, piped, &list_gt);
            return Some(Typed {
                code: Code::call(call(self.a, "flickrt.ListSortOrdered", [xs_doc])),
                ty: Some(list_gt),
            });
        }
        if let Some(cmp_doc) = self.try_direct_sort_cmp(cb_expr, &elem) {
            let xs_doc = self.eval_slice_arg(xs_opt, piped, &list_gt);
            return Some(Typed {
                code: Code::call(call(self.a, "flickrt.ListSortSlice", [xs_doc, cmp_doc])),
                ty: Some(list_gt),
            });
        }
        let (xs_doc, ord_cb) = self.eval_binary_cb_and_slice(
            cb_expr,
            xs_opt,
            piped,
            &list_gt,
            (Some(elem.clone()), Some(elem.clone())),
            Some(&GoType::Ordering),
        );
        let a = self.a;
        let et = a.alloc_str(&elem.go_type());
        let invoke = call(a, ord_cb, [a.text("fb"), a.text("x"), a.text("y")]);
        let int_cb = docvec![
            a,
            "func(fb *flickrt.Fiber, x, y ",
            et,
            ") int { return int(",
            invoke,
            ") }"
        ];
        Some(Typed {
            code: Code::call(call(
                a,
                "flickrt.ListSortSliceFiber",
                [self.context(), xs_doc, int_cb],
            )),
            ty: Some(list_gt),
        })
    }

    fn is_native_int_sort(&self, cb_expr: &Expr, elem: &GoType) -> bool {
        match resolve_scalar_method_head(cb_expr, self.input.lang) {
            Some(ScalarMethod::Compare(n))
                if matches!(
                    n,
                    Native::Int
                        | Native::Int8
                        | Native::Int16
                        | Native::Int64
                        | Native::UInt8
                        | Native::UInt16
                        | Native::UInt32
                        | Native::UInt64
                ) =>
            {
                elem == &GoType::Scalar(n)
            }
            _ => {
                elem == &GoType::Ordering
                    && matches!(
                        self.typed_method_head(cb_expr, None, Some(elem)),
                        Some(TypedMethod::Compare(_))
                    )
            }
        }
    }

    fn try_direct_sort_cmp(&mut self, cb_expr: &Expr, elem: &GoType) -> Option<Document<'a>> {
        let is_canonical = match resolve_scalar_method_head(cb_expr, self.input.lang) {
            Some(ScalarMethod::Compare(n)) => elem == &GoType::Scalar(n),
            _ => matches!(
                self.typed_method_head(cb_expr, None, Some(elem)),
                Some(TypedMethod::Compare(_))
            ),
        };
        if !is_canonical {
            return None;
        }
        self.register_go_type_ops(elem, AdtOps::ORD);
        let cmp_fn = elem_cmp_fn_expr(elem);
        let et = elem.go_type();
        let s = format!("func(x, y {et}) int {{ return int({cmp_fn}(x, y)) }}");
        Some(self.a.text(self.a.alloc_str(&s)))
    }

    fn emit_list_eq_or_cmp(
        &mut self,
        export: &str,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let GoType::List(elem) = self
            .arg_expr_or_piped_ty(1, args, piped)
            .or_else(|| self.arg_expr_or_piped_ty(2, args, piped))?
        else {
            return None;
        };
        let cb_expr = args.first()?.0;
        let xs_expr = args.get(1)?.0;
        let ys_opt = args.get(2).map(|(x, _)| *x);
        if !cb_is_pure(cb_expr, 2) {
            return None;
        }
        self.register_go_type(&elem);
        let list_gt = GoType::List(elem.clone());
        let is_eq = export == "listEquals";
        let ret_ty = if is_eq {
            GoType::Scalar(Native::Bool)
        } else {
            GoType::Ordering
        };
        if self.cb_is_quiet(cb_expr)
            && !has_var_assign(xs_expr)
            && ys_opt.is_none_or(|y| !has_var_assign(y))
        {
            if is_eq && self.is_canonical_eq_cb(cb_expr, &elem) {
                if let Some(ys) = ys_opt
                    && let Some(r) = self.try_list_lit_eq_typed(BinOp::Eq, xs_expr, ys, Some(&elem))
                {
                    return Some(r);
                }
                let xs_c = self.expr_into(xs_expr, Some(&list_gt));
                let xs_s = self.spill_typed(Typed {
                    code: xs_c,
                    ty: Some(list_gt.clone()),
                });
                let ys_d = self.eval_slice_arg(ys_opt, piped, &list_gt);
                let code = super::list_typed::list_eq_doc(self, xs_s.code.doc, ys_d, &elem);
                return Some(Typed {
                    code,
                    ty: Some(ret_ty),
                });
            }
            if !is_eq && self.try_direct_sort_cmp(cb_expr, &elem).is_some() {
                if let Some(ys) = ys_opt
                    && let Some(r) = self.try_list_lit_cmp(xs_expr, ys, &elem)
                {
                    return Some(r);
                }
                let xs_c = self.expr_into(xs_expr, Some(&list_gt));
                let xs_s = self.spill_typed(Typed {
                    code: xs_c,
                    ty: Some(list_gt.clone()),
                });
                let ys_d = self.eval_slice_arg(ys_opt, piped, &list_gt);
                let code = super::list_typed::list_cmp_doc(self, xs_s.code.doc, ys_d, &elem);
                return Some(Typed {
                    code,
                    ty: Some(ret_ty),
                });
            }
        }
        let cv = self.expr(cb_expr);
        let cs = self.spill(cv);
        let xs_c = self.expr_into(xs_expr, Some(&list_gt));
        let xs_s = self.spill_typed(Typed {
            code: xs_c,
            ty: Some(list_gt.clone()),
        });
        let ys_d = self.eval_slice_arg(ys_opt, piped, &list_gt);
        let cb_d = self.dynamic_cb2(cs.doc, Some(&elem), Some(&elem), Some(&ret_ty));
        let a = self.a;
        let et = a.alloc_str(&elem.go_type());
        let fb = self.context();
        let inv = call(a, cb_d, [fb, a.text("x"), a.text("y")]);
        let code = if is_eq {
            let f = docvec![a, "func(x, y ", et, ") bool { return ", inv, " }"];
            Code::call(call(a, "flickrt.EqList", [xs_s.code.doc, ys_d, f]))
        } else {
            let f = docvec![a, "func(x, y ", et, ") int8 { return ", inv, " }"];
            Code::call(call(a, "flickrt.CmpList", [xs_s.code.doc, ys_d, f]))
        };
        Some(Typed {
            code,
            ty: Some(ret_ty),
        })
    }

    fn is_canonical_eq_cb(&self, cb_expr: &Expr, elem: &GoType) -> bool {
        if elem.contains_value() {
            return false;
        }
        if let Some(ScalarMethod::Eq(n)) = resolve_scalar_method_head(cb_expr, self.input.lang) {
            elem == &GoType::Scalar(n)
        } else {
            matches!(
                self.typed_method_head(cb_expr, None, Some(elem)),
                Some(TypedMethod::Eq(_))
            )
        }
    }
}
