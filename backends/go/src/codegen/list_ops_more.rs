//! Indexing, slicing, `"flick:Array"`, and tuple-paired (`zip`/`unzip`/`splitAt`)
//! typed Go slice operations.

use flick_ir::{Expr, Stage};
use flick_pretty::docvec;

use super::Gen;
use super::arith::Native;
use super::go_type::{GoType, Typed};
use super::layout::{Code, call};
use super::list_cb_emit::{cb_is_pure, cb_return_ty};
use super::list_conv::ListConvDirection;
use super::list_ops_get::{emit_get_opt, emit_get_value_opt};

impl<'a> Gen<'a> {
    pub(super) fn try_more_plain_list_op(
        &mut self,
        e: &Expr,
        from: &str,
        export: &str,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let a = self.a;
        let res_gt = self.go_type_of(e.ty.as_deref());
        match (from, export) {
            ("flick:rt", "listGet") => {
                let Some(GoType::Opt(repr)) = res_gt else {
                    return None;
                };
                self.register_go_type(&GoType::Opt(repr.clone()));
                if let Some(GoType::List(elem)) = self.actual_arg_or_piped_ty(1, args, piped) {
                    self.register_go_type(&elem);
                    let v = self.eval_list_args(
                        args,
                        piped,
                        &[
                            Some(GoType::Scalar(Native::Int)),
                            Some(GoType::List(elem.clone())),
                        ],
                    );
                    let code = emit_get_opt(a, v[0].doc, v[1].doc, &elem, &repr);
                    return Some(Typed {
                        code,
                        ty: Some(GoType::Opt(repr)),
                    });
                }
                self.record_boundary_conv(ListConvDirection::Unbox, &GoType::Opt(repr.clone()));
                let v =
                    self.eval_list_args(args, piped, &[Some(GoType::Scalar(Native::Int)), None]);
                let code = emit_get_value_opt(a, v[0].doc, v[1].doc, &repr);
                Some(Typed {
                    code,
                    ty: Some(GoType::Opt(repr)),
                })
            }
            ("flick:rt", "listSet") | ("flick:Array", "pad") => {
                let Some(GoType::List(elem)) = res_gt else {
                    return None;
                };
                let list_gt = GoType::List(elem.clone());
                self.register_go_type(&list_gt);
                let v = self.eval_list_args(
                    args,
                    piped,
                    &[
                        Some(GoType::Scalar(Native::Int)),
                        Some((*elem).clone()),
                        Some(list_gt.clone()),
                    ],
                );
                let fn_name = if export == "listSet" {
                    "flickrt.ListSetSlice"
                } else {
                    "flickrt.ListPadSlice"
                };
                Some(Typed {
                    code: Code::call(call(a, fn_name, [v[0].doc, v[1].doc, v[2].doc])),
                    ty: Some(list_gt),
                })
            }
            ("flick:rt", "listTake" | "listDrop" | "listSlice")
            | ("flick:Array", "takeRight" | "dropRight" | "remove" | "rotate") => {
                self.emit_list_slice_op(export, res_gt, args, piped)
            }
            _ => self.try_array_or_tuple_list_op(from, export, res_gt, args, piped),
        }
    }

    fn emit_list_slice_op(
        &mut self,
        export: &str,
        res_gt: Option<GoType>,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let a = self.a;
        let Some(list_gt @ GoType::List(_)) = res_gt else {
            return None;
        };
        self.register_go_type(&list_gt);
        if export == "listSlice" {
            let int_gt = Some(GoType::Scalar(Native::Int));
            let v = self.eval_list_args(
                args,
                piped,
                &[int_gt.clone(), int_gt, Some(list_gt.clone())],
            );
            return Some(Typed {
                code: Code::call(call(
                    a,
                    "flickrt.ListSliceRange",
                    [v[0].doc, v[1].doc, v[2].doc],
                )),
                ty: Some(list_gt),
            });
        }
        let v = self.eval_list_args(
            args,
            piped,
            &[Some(GoType::Scalar(Native::Int)), Some(list_gt.clone())],
        );
        let fn_name = match export {
            "listTake" => "flickrt.ListTakeSlice",
            "listDrop" => "flickrt.ListDropSlice",
            "takeRight" => "flickrt.ListTakeRightSlice",
            "dropRight" => "flickrt.ListDropRightSlice",
            "remove" => "flickrt.ListRemoveSlice",
            _ => "flickrt.ListRotateSlice",
        };
        Some(Typed {
            code: Code::call(call(a, fn_name, [v[0].doc, v[1].doc])),
            ty: Some(list_gt),
        })
    }

    fn try_array_or_tuple_list_op(
        &mut self,
        from: &str,
        export: &str,
        res_gt: Option<GoType>,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let a = self.a;
        match (from, export) {
            ("flick:Array", "append" | "intersperse") => {
                let Some(GoType::List(elem)) = res_gt else {
                    return None;
                };
                let list_gt = GoType::List(elem.clone());
                self.register_go_type(&list_gt);
                let v = self.eval_list_args(
                    args,
                    piped,
                    &[Some((*elem).clone()), Some(list_gt.clone())],
                );
                let fn_name = if export == "append" {
                    "flickrt.ListAppendSlice"
                } else {
                    "flickrt.ListIntersperseSlice"
                };
                Some(Typed {
                    code: Code::call(call(a, fn_name, [v[0].doc, v[1].doc])),
                    ty: Some(list_gt),
                })
            }
            ("flick:Array", "appendAll") => {
                let Some(list_gt @ GoType::List(_)) = res_gt else {
                    return None;
                };
                self.register_go_type(&list_gt);
                let v = self.eval_list_args(
                    args,
                    piped,
                    &[Some(list_gt.clone()), Some(list_gt.clone())],
                );
                Some(Typed {
                    code: Code::call(call(a, "flickrt.ListConcatSlice", [v[1].doc, v[0].doc])),
                    ty: Some(list_gt),
                })
            }
            ("flick:Array", "tail" | "init") => {
                let GoType::List(elem) = self.arg_expr_or_piped_ty(0, args, piped)? else {
                    return None;
                };
                let Some(opt_gt @ GoType::Opt(_)) = res_gt else {
                    return None;
                };
                self.register_go_type(&opt_gt);
                let v = self.eval_list_args(args, piped, &[Some(GoType::List(elem))]);
                let fn_name = if export == "tail" {
                    "flickrt.ListTailSlice"
                } else {
                    "flickrt.ListInitSlice"
                };
                Some(Typed {
                    code: Code::call(call(a, fn_name, [v[0].doc])),
                    ty: Some(opt_gt),
                })
            }
            ("flick:Array", "chunksOf" | "split" | "window") => {
                self.emit_list_group_op(export, res_gt, args, piped)
            }
            ("flick:Array", "join") | ("flick:rt", "stringJoin") => {
                let str_gt = GoType::Scalar(Native::String);
                let list_str = GoType::List(Box::new(str_gt.clone()));
                let v = self.eval_list_args(args, piped, &[Some(str_gt.clone()), Some(list_str)]);
                Some(Typed {
                    code: Code::call(call(a, "flickrt.StringJoinSlice", [v[0].doc, v[1].doc])),
                    ty: Some(str_gt),
                })
            }
            ("flick:rt", "listZip") => self.emit_list_zip(res_gt, args, piped),
            ("flick:rt", "listUnzip") => self.emit_list_unzip(res_gt, args, piped),
            ("flick:Array", "splitAt") => self.emit_list_split_at(res_gt, args, piped),
            _ => None,
        }
    }

    fn emit_list_group_op(
        &mut self,
        export: &str,
        res_gt: Option<GoType>,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let GoType::List(elem) = self.arg_expr_or_piped_ty(1, args, piped)? else {
            return None;
        };
        let Some(out_gt @ GoType::List(_)) = res_gt else {
            return None;
        };
        self.register_go_type(&out_gt);
        let v = self.eval_list_args(
            args,
            piped,
            &[Some(GoType::Scalar(Native::Int)), Some(GoType::List(elem))],
        );
        let fn_name = match export {
            "chunksOf" => "flickrt.ListChunksOfSlice",
            "split" => "flickrt.ListSplitGroupsSlice",
            _ => "flickrt.ListWindowSlice",
        };
        Some(Typed {
            code: Code::call(call(self.a, fn_name, [v[0].doc, v[1].doc])),
            ty: Some(out_gt),
        })
    }

    fn emit_list_zip(
        &mut self,
        res_gt: Option<GoType>,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let a = self.a;
        let Some(GoType::List(pair_box)) = res_gt else {
            return None;
        };
        let GoType::Tuple(pair_tup) = pair_box.as_ref().clone() else {
            return None;
        };
        if pair_tup.fields.len() != 2 {
            return None;
        }
        let out_gt = GoType::List(pair_box);
        self.register_go_type(&out_gt);
        let ta = pair_tup.fields[0].to_go_type()?;
        let tb = pair_tup.fields[1].to_go_type()?;
        let v = self.eval_list_args(
            args,
            piped,
            &[
                Some(GoType::List(Box::new(ta.clone()))),
                Some(GoType::List(Box::new(tb.clone()))),
            ],
        );
        let pt = pair_tup.go_type();
        let pair_fn = format!(
            "func(x {}, y {}) {pt} {{ return {pt}{{f0: x, f1: y}} }}",
            ta.go_type(),
            tb.go_type()
        );
        Some(Typed {
            code: Code::call(call(
                a,
                "flickrt.ListZipSlice",
                [v[0].doc, v[1].doc, a.text(a.alloc_str(&pair_fn))],
            )),
            ty: Some(out_gt),
        })
    }

    fn emit_list_unzip(
        &mut self,
        res_gt: Option<GoType>,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let a = self.a;
        let GoType::List(pair_box) = self.arg_expr_or_piped_ty(0, args, piped)? else {
            return None;
        };
        let GoType::Tuple(pair_tup) = *pair_box else {
            return None;
        };
        let Some(GoType::Tuple(out_tup)) = res_gt else {
            return None;
        };
        if pair_tup.fields.len() != 2 || out_tup.fields.len() != 2 {
            return None;
        }
        let out_gt = GoType::Tuple(out_tup.clone());
        self.register_tuple(&pair_tup);
        self.register_go_type(&out_gt);
        let ta = pair_tup.fields[0].go_type();
        let tb = pair_tup.fields[1].go_type();
        let pt = pair_tup.go_type();
        let ot = out_tup.go_type();
        let v = self.eval_list_args(
            args,
            piped,
            &[Some(GoType::List(Box::new(GoType::Tuple(pair_tup))))],
        );
        let f_left = format!("func(p {pt}) {ta} {{ return p.f0 }}");
        let f_right = format!("func(p {pt}) {tb} {{ return p.f1 }}");
        let f_pack = format!("func(xs []{ta}, ys []{tb}) {ot} {{ return {ot}{{f0: xs, f1: ys}} }}");
        Some(Typed {
            code: Code::call(call(
                a,
                "flickrt.ListUnzipSlice",
                [
                    v[0].doc,
                    a.text(a.alloc_str(&f_left)),
                    a.text(a.alloc_str(&f_right)),
                    a.text(a.alloc_str(&f_pack)),
                ],
            )),
            ty: Some(out_gt),
        })
    }

    fn emit_list_split_at(
        &mut self,
        res_gt: Option<GoType>,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let a = self.a;
        let GoType::List(elem) = self.arg_expr_or_piped_ty(1, args, piped)? else {
            return None;
        };
        let Some(GoType::Tuple(out_tup)) = res_gt else {
            return None;
        };
        if out_tup.fields.len() != 2 {
            return None;
        }
        let out_gt = GoType::Tuple(out_tup.clone());
        self.register_go_type(&out_gt);
        let et = elem.go_type();
        let ot = out_tup.go_type();
        let v = self.eval_list_args(
            args,
            piped,
            &[Some(GoType::Scalar(Native::Int)), Some(GoType::List(elem))],
        );
        let f_pack = format!("func(l, r []{et}) {ot} {{ return {ot}{{f0: l, f1: r}} }}");
        Some(Typed {
            code: Code::call(call(
                a,
                "flickrt.ListSplitAtSlice",
                [v[0].doc, v[1].doc, a.text(a.alloc_str(&f_pack))],
            )),
            ty: Some(out_gt),
        })
    }

    pub(super) fn emit_list_hash_or_show(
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
        let is_hash = export == "listHash";
        let ret_ty = GoType::Scalar(if is_hash { Native::Int } else { Native::String });
        let (xs_doc, cb_doc) = self.eval_unary_cb_and_slice(
            cb_expr,
            args.get(1).map(|(x, _)| *x),
            piped,
            &list_gt,
            (Some((*elem).clone()), Some(ret_ty.clone())),
        );
        let a = self.a;
        let et = a.alloc_str(&elem.go_type());
        let rt = if is_hash { "int32" } else { "string" };
        let fn_name = if is_hash {
            "flickrt.HashList"
        } else {
            "flickrt.ShowList"
        };
        let inv = call(a, cb_doc, [self.context(), a.text("x")]);
        let wrap = docvec![a, "func(x ", et, ") ", rt, " { return ", inv, " }"];
        Some(Typed {
            code: Code::call(call(a, fn_name, [xs_doc, wrap])),
            ty: Some(ret_ty),
        })
    }

    pub(super) fn emit_list_map_accum(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let GoType::List(elem_a) = self.arg_expr_or_piped_ty(2, args, piped)? else {
            return None;
        };
        let Some(GoType::Tuple(out_tup)) = self.go_type_of(e.ty.as_deref()) else {
            return None;
        };
        if out_tup.fields.len() != 2 {
            return None;
        }
        let s_ty = out_tup.fields[0].to_go_type()?;
        let Some(GoType::List(elem_b)) = out_tup.fields[1].to_go_type() else {
            return None;
        };
        let (init_expr, _) = *args.first()?;
        let (cb_expr, _) = *args.get(1)?;
        if !cb_is_pure(cb_expr, 2) {
            return None;
        }
        let step_tup = self.tuple_shape_of(cb_return_ty(cb_expr, 2))?;
        if step_tup.fields.len() != 2
            || step_tup.fields[0].to_go_type().as_ref() != Some(&s_ty)
            || step_tup.fields[1].to_go_type().as_ref() != Some(elem_b.as_ref())
        {
            return None;
        }
        let out_gt = GoType::Tuple(out_tup.clone());
        let step_gt = GoType::Tuple(step_tup.clone());
        self.register_go_type(&elem_a);
        self.register_go_type(&out_gt);
        self.register_tuple(&step_tup);
        let a = self.a;
        let t_init = self.temp();
        let state_ty_name = a.alloc_str(&s_ty.go_type());
        let init_c = self.expr_into(init_expr, Some(&s_ty));
        self.emit(docvec![
            a,
            "var ",
            t_init,
            " ",
            state_ty_name,
            " = ",
            init_c
        ]);
        self.emit_guard(t_init);
        let cb_doc = self.compile_cb2(
            cb_expr,
            Some(s_ty.clone()),
            Some((*elem_a).clone()),
            Some(&step_gt),
        );
        let xs_doc =
            self.eval_slice_arg(args.get(2).map(|(x, _)| *x), piped, &GoType::List(elem_a));
        let step_ty_name = step_tup.go_type();
        let mapped_ty_name = elem_b.go_type();
        let pair_ty_name = out_tup.go_type();
        let f_unpack = format!(
            "func(p {step_ty_name}) ({state_ty_name}, {mapped_ty_name}) {{ return p.f0, p.f1 }}"
        );
        let f_pack = format!(
            "func(s {state_ty_name}, ys []{mapped_ty_name}) {pair_ty_name} {{ return {pair_ty_name}{{f0: s, f1: ys}} }}"
        );
        Some(Typed {
            code: Code::call(call(
                a,
                "flickrt.ListMapAccumSlice",
                [
                    self.context(),
                    a.text(t_init),
                    xs_doc,
                    cb_doc,
                    a.text(a.alloc_str(&f_unpack)),
                    a.text(a.alloc_str(&f_pack)),
                ],
            )),
            ty: Some(out_gt),
        })
    }
}
