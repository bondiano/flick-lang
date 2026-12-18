//! Fast-path Go runtime call lowerings (`Queue.offer_all` for `List.range` and
//! typed slices, typed `Ref Int` get/set, and fused `Stream` pipeline entry).

use flick_ir::{Expr, ExprKind, IrType, Lang, Stage};
use flick_pretty::Document;

use super::arith::Native;
use super::go_type::{GoType, Typed, Want, unfold_head};
use super::layout::{Code, call};
use super::stream_fuse::{StreamSink, peel_call};
use super::{Gen, RefSync};

fn is_queue_slice_direct(elem: &GoType) -> bool {
    matches!(elem, GoType::Scalar(_) | GoType::Record(_))
}

fn ref_scalar_names(n: Native, local: bool) -> Option<(&'static str, &'static str, &'static str)> {
    match (n, local) {
        (Native::Int, false) => Some((
            "flickrt.RefMakeInt",
            "flickrt.RefGetInt",
            "flickrt.RefSetInt",
        )),
        (Native::Int, true) => Some((
            "flickrt.RefMakeIntLocal",
            "flickrt.RefGetIntLocal",
            "flickrt.RefSetIntLocal",
        )),
        (Native::Int64, false) => Some((
            "flickrt.RefMakeInt64",
            "flickrt.RefGetInt64",
            "flickrt.RefSetInt64",
        )),
        (Native::Int64, true) => Some((
            "flickrt.RefMakeInt64Local",
            "flickrt.RefGetInt64Local",
            "flickrt.RefSetInt64Local",
        )),
        (Native::Float, false) => Some((
            "flickrt.RefMakeFloat",
            "flickrt.RefGetFloat",
            "flickrt.RefSetFloat",
        )),
        (Native::Float, true) => Some((
            "flickrt.RefMakeFloatLocal",
            "flickrt.RefGetFloatLocal",
            "flickrt.RefSetFloatLocal",
        )),
        (Native::Bool, false) => Some((
            "flickrt.RefMakeBool",
            "flickrt.RefGetBool",
            "flickrt.RefSetBool",
        )),
        (Native::Bool, true) => Some((
            "flickrt.RefMakeBoolLocal",
            "flickrt.RefGetBoolLocal",
            "flickrt.RefSetBoolLocal",
        )),
        _ => None,
    }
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
                && let Some(n) = self.ref_get_scalar(args[0].0, e)
            {
                return Some(GoType::Scalar(n));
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

    pub(super) fn ref_elem_scalar(&self, ty: Option<&IrType>) -> Option<Native> {
        let decls = self.decls?;
        let unfolded = unfold_head(decls, ty?).ok()?;
        let IrType::Named { module, name, args } = unfolded.as_ref() else {
            return None;
        };
        if !self.input.lang.is(Lang::Ref, module, name) || args.len() != 1 {
            return None;
        }
        match self.go_type_of(Some(&args[0]))? {
            GoType::Scalar(n) if ref_scalar_names(n, false).is_some() => Some(n),
            _ => None,
        }
    }

    fn ref_get_scalar(&self, r: &Expr, e: &Expr) -> Option<Native> {
        if let Some(n) = self.ref_elem_scalar(r.ty.as_deref()) {
            return Some(n);
        }
        match self.go_type_of(e.ty.as_deref())? {
            GoType::Scalar(n) if ref_scalar_names(n, false).is_some() => Some(n),
            _ => None,
        }
    }

    fn try_typed_ref_call(&mut self, expr: &Expr) -> Option<Typed<'a>> {
        let (head, args) = peel_call(expr);
        let ExprKind::Global { module, name, .. } = &head.kind else {
            return None;
        };
        if module != "Ref" || self.input.own_module("Ref").is_some() {
            return None;
        }
        let (_, export) = self.foreign_module_export("Ref", name, 0)?;
        if let Some(hit) = self.try_scalar_local_ref_op(export, &args) {
            return Some(hit);
        }
        let local = self.ref_sync == RefSync::SingleFiber;
        match (export, args.as_slice()) {
            ("refMake", [(val_expr, _, _)]) => self.try_typed_ref_make(expr, val_expr, local),
            ("refGet", [(cell_expr, _, _)]) => self.try_typed_ref_get(expr, cell_expr, local),
            ("refSet", [(cell_expr, Stage::Pure, _), (val_expr, _, val_first)]) => {
                self.try_typed_ref_set(cell_expr, val_expr, *val_first, local)
            }
            _ => None,
        }
    }

    fn try_typed_ref_make(
        &mut self,
        call_expr: &Expr,
        val_expr: &Expr,
        local: bool,
    ) -> Option<Typed<'a>> {
        let arena = self.a;
        if let Some(native) = self.ref_elem_scalar(call_expr.ty.as_deref()) {
            let (make_fn, _, _) = ref_scalar_names(native, local)?;
            let gt = GoType::Scalar(native);
            let val_doc = self.expr_into(val_expr, Some(&gt));
            return Some(Typed {
                code: Code::call(call(arena, make_fn, [val_doc.doc])),
                ty: None,
            });
        }
        if local {
            let val_doc = self.expr(val_expr);
            return Some(Typed {
                code: Code::call(call(arena, "flickrt.RefMakeLocal", [val_doc.doc])),
                ty: None,
            });
        }
        None
    }

    fn try_typed_ref_get(
        &mut self,
        call_expr: &Expr,
        ref_expr: &Expr,
        local: bool,
    ) -> Option<Typed<'a>> {
        let arena = self.a;
        if let Some(native) = self.ref_get_scalar(ref_expr, call_expr) {
            let (_, get_fn, _) = ref_scalar_names(native, local)?;
            let ref_doc = self.expr(ref_expr);
            return Some(Typed {
                code: Code::call(call(arena, get_fn, [ref_doc.doc])),
                ty: Some(GoType::Scalar(native)),
            });
        }
        if local {
            let ref_doc = self.expr(ref_expr);
            return Some(Typed {
                code: Code::call(call(arena, "flickrt.RefGetLocal", [ref_doc.doc])),
                ty: None,
            });
        }
        None
    }

    fn try_typed_ref_set(
        &mut self,
        cell_expr: &Expr,
        val_expr: &Expr,
        val_first: bool,
        local: bool,
    ) -> Option<Typed<'a>> {
        let arena = self.a;
        let scalar = self.ref_elem_scalar(cell_expr.ty.as_deref()).or_else(|| {
            if cell_expr.ty.is_some() {
                return None;
            }
            match self
                .go_type_of(val_expr.ty.as_deref())
                .or_else(|| self.predict_go_type(val_expr, &[]))?
            {
                GoType::Scalar(native) if ref_scalar_names(native, false).is_some() => Some(native),
                _ => None,
            }
        });
        if let Some(native) = scalar {
            let (_, _, set_fn) = ref_scalar_names(native, local)?;
            let gt = GoType::Scalar(native);
            let (cell_doc, val_doc) = if val_first {
                let val_raw = self.eval(val_expr, Want::Exact(&gt));
                let val_sp = self.spill_typed(val_raw);
                let cell_raw = self.expr(cell_expr);
                (cell_raw.doc, val_sp.code.doc)
            } else {
                let cell_raw = self.expr(cell_expr);
                let cell_sp = self.spill(cell_raw);
                let val_raw = self.expr_into(val_expr, Some(&gt));
                (cell_sp.doc, val_raw.doc)
            };
            return Some(Typed {
                code: Code::call(call(arena, set_fn, [cell_doc, val_doc])),
                ty: None,
            });
        }
        if local {
            let (cell_doc, val_doc) = if val_first {
                let val_raw = self.expr(val_expr);
                let val_sp = self.spill(val_raw);
                let cell_raw = self.expr(cell_expr);
                (cell_raw.doc, val_sp.doc)
            } else {
                let cell_raw = self.expr(cell_expr);
                let cell_sp = self.spill(cell_raw);
                let val_raw = self.expr(val_expr);
                (cell_sp.doc, val_raw.doc)
            };
            return Some(Typed {
                code: Code::call(call(arena, "flickrt.RefSetLocal", [cell_doc, val_doc])),
                ty: None,
            });
        }
        None
    }
}
