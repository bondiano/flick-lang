//! Expression emission and shape registration for closed record structs.

use flick_ir::{Expr, ExprKind, IrType};
use flick_pretty::docvec;

use super::Gen;
use super::adt::AdtOps;
use super::arith::Native;
use super::go_type::{GoType, Typed, Want};
use super::layout::{Code, call, list};
use super::record::RecordShape;
use super::shape::Types;

impl<'a> Gen<'a> {
    pub(super) fn record_shape_of(&self, ty: Option<&IrType>) -> Option<RecordShape> {
        let decls = self.decls?;
        RecordShape::of(self.input.lang, decls, ty)
    }

    pub(super) fn register_shape(&mut self, shape: &RecordShape) {
        self.record_shapes.entry(shape.clone()).or_default();
    }

    pub(super) fn register_record_ops(&mut self, shape: &RecordShape, ops: AdtOps) {
        self.record_shapes
            .entry(shape.clone())
            .or_default()
            .merge(ops);
    }

    pub(super) fn register_go_type(&mut self, ty: &GoType) {
        match ty {
            GoType::Record(shape) => {
                self.register_shape(shape);
            }
            GoType::Adt(shape) => {
                self.register_adt(shape);
            }
            GoType::Tuple(shape) => {
                self.register_tuple(shape);
            }
            GoType::Opt(repr) => {
                let mut children = Vec::new();
                repr.visit_go_types(&mut |gt| children.push(gt.clone()));
                for child in children {
                    self.register_go_type(&child);
                }
            }
            GoType::List(elem) => {
                self.register_go_type(elem);
            }
            GoType::Fun(fun) => {
                let mut children = Vec::new();
                fun.visit_go_types(&mut |gt| children.push(gt.clone()));
                for child in children {
                    self.register_go_type(&child);
                }
            }
            GoType::Scalar(_) | GoType::Ordering => {}
        }
    }

    pub(super) fn register_types(&mut self, types: &Types) {
        if let Some(gt) = types.result() {
            self.register_go_type(gt);
        }
        for i in 0..types.param_len() {
            if let Some(gt) = types.param(i) {
                self.register_go_type(gt);
            }
        }
    }

    /// Emits a record literal: a closed record struct when the shape is known,
    /// preserving exact source-order evaluation of field expressions.
    pub(super) fn record_typed(
        &mut self,
        e: &Expr,
        fields: &[(String, Expr)],
        want: Want<'_>,
    ) -> Typed<'a> {
        let a = self.a;
        let target = match want {
            Want::Exact(GoType::Record(shape)) if shape.matches_literal(fields) => {
                Some(shape.clone())
            }
            _ => self
                .record_shape_of(e.ty.as_deref())
                .filter(|shape| shape.matches_literal(fields)),
        };
        let Some(shape) = target else {
            return Typed {
                code: self.record_erased(None, fields),
                ty: None,
            };
        };
        self.register_shape(&shape);
        let ty = a.alloc_str(&shape.go_type());
        if fields.is_empty() {
            return Typed {
                code: Code {
                    doc: docvec![a, ty, "{}"],
                    atomic: true,
                    call_stmt: false,
                },
                ty: Some(GoType::Record(shape)),
            };
        }
        let places: Vec<usize> = fields
            .iter()
            .map(|(label, _)| shape.index_of(label).expect("checked by matches_literal"))
            .collect();
        let wants: Vec<Option<GoType>> = places.iter().map(|&p| shape.field_go_type(p)).collect();
        let exprs: Vec<&Expr> = fields.iter().map(|(_, v)| v).collect();
        let go = self.ordered_into(&exprs, &wants);
        // Keyed composite literal in source order: Go evaluates elements left-to-right,
        // and `ordered_into` has already spilled around statements and `Var` hazards.
        let items = places
            .into_iter()
            .zip(go)
            .map(|(place, v)| docvec![a, "f", place, ": ", v.doc]);
        Typed {
            code: list(a, docvec![a, ty, "{"], items, "}").into(),
            ty: Some(GoType::Record(shape)),
        }
    }

    /// Emits an internal same-shape update: stack copy and direct field assignments when
    /// the record's closed shape is known, preserving source evaluation order.
    pub(super) fn update_typed(
        &mut self,
        e: &Expr,
        base: &Expr,
        fields: &[(String, Expr)],
        want: Want<'_>,
    ) -> Typed<'a> {
        let a = self.a;
        let target = match want {
            Want::Exact(GoType::Record(shape)) if shape.matches_update(fields) => {
                Some(shape.clone())
            }
            _ => self
                .record_shape_of(e.ty.as_deref())
                .or_else(|| match self.predict_go_type(base, &[]) {
                    Some(GoType::Record(shape)) => Some(shape),
                    _ => None,
                })
                .filter(|shape| shape.matches_update(fields)),
        };
        let Some(shape) = target else {
            return Typed {
                code: self.record_erased(Some(base), fields),
                ty: None,
            };
        };
        self.register_shape(&shape);
        let places: Vec<usize> = fields
            .iter()
            .map(|(label, _)| shape.index_of(label).expect("checked by matches_update"))
            .collect();
        let mut all: Vec<&Expr> = Vec::with_capacity(fields.len() + 1);
        all.push(base);
        all.extend(fields.iter().map(|(_, v)| v));
        let mut wants: Vec<Option<GoType>> = Vec::with_capacity(fields.len() + 1);
        wants.push(Some(GoType::Record(shape.clone())));
        wants.extend(places.iter().map(|&p| shape.field_go_type(p)));
        let mut go = self.ordered_into(&all, &wants).into_iter();
        let base_code = go.next().expect("base expression");
        if fields.is_empty() {
            return Typed {
                code: base_code,
                ty: Some(GoType::Record(shape)),
            };
        }
        // Proven-exclusive local struct update (`#1678`): mutate the dead local
        // struct directly without emitting a full struct copy (`var t = base`).
        if self.specialized
            && self.ownership_plan.exclusive_update(e).is_some()
            && base_code.atomic
            && !base_code.call_stmt
            && let ExprKind::Local(local_name) | ExprKind::Var(local_name) = &base.kind
            && self.go_types.get(local_name) == Some(&GoType::Record(shape.clone()))
        {
            let mut vals: Vec<Code<'a>> = go.collect();
            if vals.len() > 1 {
                for (((_, rhs_expr), val), &place) in
                    fields.iter().zip(vals.iter_mut()).zip(&places)
                {
                    if !matches!(&rhs_expr.kind, ExprKind::Lit(_)) {
                        let ty = shape.field_go_type(place);
                        // a field read is atomic text, but this update changes the field
                        let code = Code {
                            atomic: false,
                            ..*val
                        };
                        *val = self.spill_typed(Typed { code, ty }).code;
                    }
                }
            }
            for (place, v) in places.into_iter().zip(vals) {
                self.emit(docvec![a, base_code, ".f", place, " = ", v]);
            }
            return Typed {
                code: base_code,
                ty: Some(GoType::Record(shape)),
            };
        }
        let t = self.temp();
        let ty = a.alloc_str(&shape.go_type());
        self.emit(docvec![a, "var ", t, " ", ty, " = ", base_code]);
        self.emit_guard(t);
        for (place, v) in places.into_iter().zip(go) {
            self.emit(docvec![a, t, ".f", place, " = ", v]);
        }
        Typed {
            code: self.code(t),
            ty: Some(GoType::Record(shape)),
        }
    }

    /// Emits a right-biased record union, preserving closed Go record layouts.
    pub(super) fn record_overlay(&mut self, expr: &Expr, left: &Expr, right: &Expr) -> Typed<'a> {
        if self.specialized
            && self.ownership_plan.exclusive_update(expr).is_some()
            && let ExprKind::Record(fields) = &right.kind
        {
            return self.update_typed(expr, left, fields, Want::Any);
        }
        let shapes = (
            self.record_shape_of(expr.ty.as_deref()),
            self.record_shape_of(left.ty.as_deref()).or_else(|| {
                match self.predict_go_type(left, &[]) {
                    Some(GoType::Record(shape)) => Some(shape),
                    _ => None,
                }
            }),
            self.record_shape_of(right.ty.as_deref()).or_else(|| {
                match self.predict_go_type(right, &[]) {
                    Some(GoType::Record(shape)) => Some(shape),
                    _ => None,
                }
            }),
        );
        let (Some(result), Some(left_shape), Some(right_shape)) = shapes else {
            let values = self.ordered(&[left, right]);
            return Typed {
                code: call(
                    self.a,
                    "flickrt.RecordOverlay",
                    values.into_iter().map(|v| v.doc),
                )
                .into(),
                ty: None,
            };
        };
        self.register_shape(&result);
        let wants = [
            Some(GoType::Record(left_shape.clone())),
            Some(GoType::Record(right_shape.clone())),
        ];
        let values = self.ordered_into(&[left, right], &wants);
        // Output labels may reorder fields across operands, so save both operands first.
        let values: Vec<_> = values
            .into_iter()
            .zip(wants)
            .map(|(code, ty)| self.spill_typed(Typed { code, ty }).code)
            .collect();
        let a = self.a;
        let mut fields = Vec::with_capacity(result.fields.len());
        let mut selected = [false; 2];
        for (index, (label, _)) in result.fields.iter().enumerate() {
            let (operand, shape, position) = match right_shape.index_of(label) {
                Some(position) => (1, &right_shape, position),
                None => (
                    0,
                    &left_shape,
                    left_shape
                        .index_of(label)
                        .expect("checked record union contains field"),
                ),
            };
            selected[operand] = true;
            let code = Code {
                doc: docvec![a, values[operand].doc, ".f", position],
                atomic: true,
                call_stmt: false,
            };
            let value = self.coerce(
                Typed {
                    code,
                    ty: shape.field_go_type(position),
                },
                result.field_go_type(index).as_ref(),
            );
            fields.push(docvec![a, "f", index, ": ", value.doc]);
        }
        // Even a fully overwritten operand must run; consume its saved value explicitly.
        for (operand, value) in values.iter().enumerate() {
            if !selected[operand] {
                self.emit(docvec![a, "_ = ", value.doc]);
            }
        }
        let name = a.alloc_str(&result.go_type());
        Typed {
            code: list(a, docvec![a, name, "{"], fields, "}").into(),
            ty: Some(GoType::Record(result)),
        }
    }

    /// Emits `record.label`: direct struct field access when `record` has a known
    /// closed record Go type; `flickrt.Field` / `flickrt.TagField` otherwise.
    pub(super) fn field_typed(&mut self, record: &Expr, label: &str) -> Typed<'a> {
        let a = self.a;
        let r = self.expr_typed(record);
        if let Some(GoType::Record(ref shape)) = r.ty
            && let Some(place) = shape.index_of(label)
        {
            self.register_shape(shape);
            let recv = if yields_composite_literal(record) {
                docvec![a, "(", r.code.doc, ")"]
            } else {
                r.code.doc
            };
            return Typed {
                code: Code {
                    doc: docvec![a, recv, ".f", place],
                    atomic: r.code.atomic,
                    call_stmt: false,
                },
                ty: shape.field_go_type(place),
            };
        }
        if label != "_tag"
            && self.specialized
            && r.ty.is_none()
            && let Some(shape) = self.record_shape_of(record.ty.as_deref())
            && let Some(place) = shape.index_of(label)
        {
            self.register_shape(&shape);
            let recv = shape.unbox_doc(a, r.code.doc);
            return Typed {
                code: Code {
                    doc: docvec![a, recv, ".f", place],
                    atomic: false,
                    call_stmt: false,
                },
                ty: shape.field_go_type(place),
            };
        }
        if label == "_tag"
            && let Some(GoType::Ordering) = r.ty
        {
            return Typed {
                code: Code::call(call(a, "flickrt.OrderingTag", [r.code.doc])),
                ty: Some(GoType::Scalar(Native::String)),
            };
        }
        if label == "_tag"
            && let Some(GoType::Adt(ref shape)) = r.ty
        {
            self.register_adt_ops(shape, AdtOps::TAG);
            return Typed {
                code: Code::call(call(a, a.alloc_str(&shape.tag_fn()), [r.code.doc])),
                ty: Some(GoType::Scalar(Native::String)),
            };
        }
        let v = self.to_value(r);
        let code = if label == "_tag" {
            Code::call(call(a, "flickrt.TagField", [v.doc]))
        } else {
            Code::call(call(a, "flickrt.Field", [v.doc, self.string(label)]))
        };
        Typed { code, ty: None }
    }
}

/// Whether `e` can evaluate directly to a Go composite literal `R_...{...}`
/// without being spilled into a temporary variable.
fn yields_composite_literal(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Record(_) => true,
        ExprKind::Block(_, result) => yields_composite_literal(result),
        ExprKind::Update(base, fields) if fields.is_empty() => yields_composite_literal(base),
        _ => false,
    }
}
