//! Fast-path Go runtime call lowerings (`Queue.offer_all` for `List.range` and
//! typed slices, typed `Ref Int` get/set, and fused `Stream` pipeline entry).

use flick_ir::{Expr, ExprKind, Stage};
use flick_pretty::Document;

use super::Gen;
use super::arith::Native;
use super::go_type::{GoType, Typed, Want};
use super::layout::{Code, call};
use super::stream_fuse::{StreamSink, peel_call};

fn is_queue_slice_direct(elem: &GoType) -> bool {
    matches!(elem, GoType::Scalar(_) | GoType::Record(_))
}

impl<'a> Gen<'a> {
    pub(super) fn stream_or_runtime_result_ty(
        &self,
        e: &Expr,
        extra: &[(&str, Option<GoType>)],
    ) -> Option<GoType> {
        if self.generator || self.fiber.is_none() {
            return None;
        }
        let (head, args) = peel_call(e);
        if let ExprKind::Global { module, name, .. } = &head.kind {
            if module == "Queue"
                && self.input.own_module("Queue").is_none()
                && args.len() == 2
                && self.foreign_module_export("Queue", name, 0) == Some(("flick:Queue", "offerAll"))
            {
                let xs = args[0].0;
                if self.match_list_range(xs).is_some() {
                    return Some(GoType::List(Box::new(GoType::Scalar(Native::Int))));
                }
                if let Some(GoType::List(elem)) = self.predict_go_type(xs, extra)
                    && is_queue_slice_direct(&elem)
                {
                    return Some(GoType::List(elem));
                }
            }
            if self.specialized
                && module == "Ref"
                && self.input.own_module("Ref").is_none()
                && args.len() == 1
                && self.foreign_module_export("Ref", name, 0) == Some(("flick:rt", "refGet"))
                && self.go_type_of(e.ty.as_deref()) == Some(GoType::Scalar(Native::Int))
            {
                return Some(GoType::Scalar(Native::Int));
            }
        }
        if !self.specialized {
            return None;
        }
        let pipe = self.match_stream_pipeline(e)?;
        match pipe.sink {
            StreamSink::Fold { acc_ty, .. } => acc_ty,
            StreamSink::Collect { elem_ty } => elem_ty.map(|el| GoType::List(Box::new(el))),
            StreamSink::Drain => None,
            StreamSink::Sum => Some(GoType::Scalar(Native::Float)),
            StreamSink::Count => Some(GoType::Scalar(Native::Int)),
        }
    }

    pub(super) fn try_stream_or_runtime_call(&mut self, e: &Expr) -> Option<Typed<'a>> {
        if self.generator || self.fiber.is_none() {
            return None;
        }
        if let Some(q) = self.try_typed_queue_offer_all(e) {
            return Some(q);
        }
        if self.specialized {
            if let Some(r) = self.try_typed_ref_call(e) {
                return Some(r);
            }
            if let Some(pipe) = self.match_stream_pipeline(e) {
                return Some(self.emit_stream_pipeline(&pipe));
            }
        }
        None
    }

    fn match_list_range<'e>(&self, xs: &'e Expr) -> Option<(&'e Expr, &'e Expr, bool)> {
        let (head, args) = peel_call(xs);
        let ExprKind::Global { module, name, .. } = &head.kind else {
            return None;
        };
        if self.builtin_list_foreign(module, name, 0) != Some(("flick:rt", "listRange")) {
            return None;
        }
        match args.as_slice() {
            [(lo, Stage::Pure, false), (hi, Stage::Pure, af)] => Some((*lo, *hi, *af)),
            _ => None,
        }
    }

    fn try_typed_queue_offer_all(&mut self, e: &Expr) -> Option<Typed<'a>> {
        let (head, args) = peel_call(e);
        let ExprKind::Global { module, name, .. } = &head.kind else {
            return None;
        };
        if module != "Queue"
            || self.input.own_module("Queue").is_some()
            || args.len() != 2
            || self.foreign_module_export("Queue", name, 0) != Some(("flick:Queue", "offerAll"))
        {
            return None;
        }
        let (xs_expr, _, _) = args[0];
        let (q_expr, _, q_first) = args[1];
        let a = self.a;
        let fb = self.fiber?;
        let int_gt = GoType::Scalar(Native::Int);

        if let Some((lo_e, hi_e, hi_first)) = self.match_list_range(xs_expr) {
            let (lo_d, hi_d, q_d): (Document<'a>, Document<'a>, Document<'a>);
            if q_first {
                let q_raw = self.expr(q_expr);
                let qv = self.spill(q_raw);
                let (lv, hv) = self.eval_int_pair(lo_e, hi_e, hi_first);
                (lo_d, hi_d, q_d) = (lv.doc, hv.doc, qv.doc);
            } else {
                let (lv, hv) = self.eval_int_pair(lo_e, hi_e, hi_first);
                let l_sp = self.spill_typed(Typed {
                    code: lv,
                    ty: Some(int_gt.clone()),
                });
                let h_sp = self.spill_typed(Typed {
                    code: hv,
                    ty: Some(int_gt.clone()),
                });
                let qv = self.expr(q_expr);
                (lo_d, hi_d, q_d) = (l_sp.code.doc, h_sp.code.doc, qv.doc);
            }
            let list_gt = GoType::List(Box::new(int_gt));
            self.register_go_type(&list_gt);
            return Some(Typed {
                code: Code::call(call(
                    a,
                    "flickrt.QueueOfferAllRange",
                    [a.text(fb), lo_d, hi_d, q_d],
                )),
                ty: Some(list_gt),
            });
        }

        let Some(GoType::List(elem)) = self.predict_go_type(xs_expr, &[]) else {
            return None;
        };
        if !is_queue_slice_direct(&elem) {
            return None;
        }
        let list_gt = GoType::List(elem);
        self.register_go_type(&list_gt);
        let (xs_d, q_d) = if q_first {
            let q_raw = self.expr(q_expr);
            let qv = self.spill(q_raw);
            let xv = self.expr_into(xs_expr, Some(&list_gt));
            (xv.doc, qv.doc)
        } else {
            let x_raw = self.eval(xs_expr, Want::Exact(&list_gt));
            let xv = self.spill_typed(x_raw);
            let qv = self.expr(q_expr);
            (xv.code.doc, qv.doc)
        };
        Some(Typed {
            code: Code::call(call(
                a,
                "flickrt.QueueOfferAllSlice",
                [a.text(fb), xs_d, q_d],
            )),
            ty: Some(list_gt),
        })
    }

    fn eval_int_pair(&mut self, lo: &Expr, hi: &Expr, hi_first: bool) -> (Code<'a>, Code<'a>) {
        let int_gt = GoType::Scalar(Native::Int);
        if hi_first {
            let h_raw = self.eval(hi, Want::Exact(&int_gt));
            let hv = self.spill_typed(h_raw);
            let lv = self.expr_into(lo, Some(&int_gt));
            (lv, hv.code)
        } else {
            let l_raw = self.eval(lo, Want::Exact(&int_gt));
            let lv = self.spill_typed(l_raw);
            let hv = self.expr_into(hi, Some(&int_gt));
            (lv.code, hv)
        }
    }

    fn try_typed_ref_call(&mut self, e: &Expr) -> Option<Typed<'a>> {
        let (head, args) = peel_call(e);
        let ExprKind::Global { module, name, .. } = &head.kind else {
            return None;
        };
        if module != "Ref" || self.input.own_module("Ref").is_some() {
            return None;
        }
        let (_, export) = self.foreign_module_export("Ref", name, 0)?;
        let a = self.a;
        let int_gt = GoType::Scalar(Native::Int);
        match (export, args.as_slice()) {
            ("refGet", [(r, _, _)]) if self.go_type_of(e.ty.as_deref()) == Some(int_gt.clone()) => {
                let rv = self.expr(r);
                Some(Typed {
                    code: Code::call(call(a, "flickrt.RefGetInt", [rv.doc])),
                    ty: Some(int_gt),
                })
            }
            ("refSet", [(r, Stage::Pure, _), (v, _, v_first)])
                if self.go_type_of(v.ty.as_deref()) == Some(int_gt.clone())
                    || self.predict_go_type(v, &[]) == Some(int_gt.clone()) =>
            {
                let (r_d, v_d) = if *v_first {
                    let v_raw = self.eval(v, Want::Exact(&int_gt));
                    let vv = self.spill_typed(v_raw);
                    let rv = self.expr(r);
                    (rv.doc, vv.code.doc)
                } else {
                    let r_raw = self.expr(r);
                    let rv = self.spill(r_raw);
                    let vv = self.expr_into(v, Some(&int_gt));
                    (rv.doc, vv.doc)
                };
                Some(Typed {
                    code: Code::call(call(a, "flickrt.RefSetInt", [r_d, v_d])),
                    ty: None,
                })
            }
            _ => None,
        }
    }
}
