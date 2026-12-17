//! Typed Go lowering for `"flick:rt"` `HashRing` operations (`make`, `add`,
//! `add_many`, `remove`, `has`, `get`, and `get_shards`).

use std::slice;

use flick_ir::{Binding as IrBinding, Expr, ExprKind, IrType, ItemKind, Stage};
use flick_pretty::{Document, docvec};

use super::Gen;
use super::arith::Native;
use super::closures::quiet;
use super::go_type::{GoType, OptPayload, OptRepr, Typed, unfold_head};
use super::hash_spec::val_unbox_fn_expr;
use super::layout::{Code, call};
use super::list_cb_emit::{cb_is_pure, has_var_assign};

/// Value types eligible for typed `*flickrt.typedHashRing[V]` specialization.
/// Scalars and closed records are already valid `flickrt.Value` as-is (`boxV = nil`).
pub(super) fn hashring_val_go_type(v: Option<&GoType>) -> Option<GoType> {
    match v {
        Some(gt @ (GoType::Scalar(_) | GoType::Record(_))) => Some(gt.clone()),
        _ => None,
    }
}

impl<'a> Gen<'a> {
    pub(super) fn builtin_hashring_foreign(
        &self,
        module: &str,
        name: &str,
        depth: usize,
    ) -> Option<&'a str> {
        if depth > 3 || module != "HashRing" || self.input.own_module(module).is_some() {
            return None;
        }
        let m = self
            .input
            .builtins
            .iter()
            .copied()
            .find(|m| m.name == module)?;
        for item in &m.items {
            match &item.kind {
                ItemKind::Foreign(f) if f.name == name && f.dicts == 0 => {
                    if let IrBinding::Module { from, name: export } = &f.binding
                        && from == "flick:rt"
                        && export.starts_with("hashRing")
                    {
                        return Some(export.as_str());
                    }
                    return None;
                }
                ItemKind::Value {
                    name: item_name,
                    dicts,
                    body,
                    ..
                } if item_name == name && dicts.is_empty() => {
                    if let ExprKind::Global {
                        module: m2,
                        name: n2,
                        ..
                    } = &body.kind
                    {
                        return self.builtin_hashring_foreign(m2, n2, depth + 1);
                    }
                    return None;
                }
                _ => {}
            }
        }
        None
    }

    /// Extracts node Go type `a` from `HashRing a`.
    pub(super) fn hashring_elem_type(&self, ty: Option<&IrType>) -> Option<GoType> {
        let decls = self.decls?;
        let unfolded = unfold_head(decls, ty?).ok()?;
        let IrType::Named { args, .. } = unfolded.as_ref() else {
            return None;
        };
        if args.len() != 1 {
            return None;
        }
        hashring_val_go_type(self.go_type_of(Some(&args[0])).as_ref())
    }

    pub(super) fn hashring_call_result_ty(
        &self,
        e: &Expr,
        head: &Expr,
        total_args: usize,
    ) -> Option<GoType> {
        let ExprKind::Global { module, name, .. } = &head.kind else {
            return None;
        };
        let export = self.builtin_hashring_foreign(module, name, 0)?;
        if hashring_op_arity(export)? != total_args || !ring_stages_pure(e) {
            return None;
        }
        match export {
            "hashRingHas" => Some(GoType::Scalar(Native::Bool)),
            "hashRingGet" => self.opt_repr_of(e.ty.as_deref()).map(GoType::Opt),
            "hashRingGetShards" => {
                let repr = self.opt_repr_of(e.ty.as_deref())?;
                if matches!(repr, OptRepr::Flag(OptPayload::List(ref elem)) if hashring_val_go_type(Some(elem)).is_some())
                {
                    Some(GoType::Opt(repr))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    pub(super) fn try_typed_hashring_call(
        &mut self,
        e: &Expr,
        head: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
        piped_expr: Option<&Expr>,
    ) -> Option<Typed<'a>> {
        let ExprKind::Global { module, name, .. } = &head.kind else {
            return None;
        };
        if args.iter().any(|(_, s)| *s != Stage::Pure)
            || piped.is_some_and(|(_, s)| *s != Stage::Pure)
        {
            return None;
        }
        let export = self.builtin_hashring_foreign(module, name, 0)?;
        if hashring_op_arity(export)? != args.len() + usize::from(piped.is_some()) {
            return None;
        }
        match export {
            "hashRingMake" => self.emit_hashring_make(e, args, piped),
            "hashRingAdd" => self.emit_hashring_add(e, args, piped, piped_expr),
            "hashRingAddMany" => self.emit_hashring_add_many(e, args, piped, piped_expr),
            "hashRingRemove" => self.emit_hashring_remove(e, args, piped, piped_expr),
            "hashRingHas" => self.emit_hashring_has(args, piped, piped_expr),
            "hashRingGet" => self.emit_hashring_get(e, args, piped),
            "hashRingGetShards" => self.emit_hashring_get_shards(e, args, piped),
            _ => None,
        }
    }

    /// Evaluates `{ baseWeight : Option Int }` into a typed `flickrt.Opt[int32]`.
    pub(super) fn eval_ring_base_weight(&mut self, opts_expr: &Expr) -> Code<'a> {
        let opt_int = GoType::Opt(OptRepr::Flag(OptPayload::Int));
        if let ExprKind::Record(fields) = &opts_expr.kind
            && fields.len() == 1
            && fields[0].0 == "baseWeight"
        {
            return self.expr_into(&fields[0].1, Some(&opt_int));
        }
        let t = self.expr_typed(opts_expr);
        if let Some(GoType::Record(ref shape)) = t.ty
            && let Some(idx) = shape.index_of("baseWeight")
            && shape.field_go_type(idx) == Some(opt_int)
        {
            let spilled = self.spill_typed(t);
            let field = self.a.alloc_str(&format!(".f{idx}"));
            return Code::from(docvec![self.a, spilled.code.doc, field]);
        }
        let val = self.to_value(t);
        Code::call(call(self.a, "flickrt.HashRingBaseWeight", [val.doc]))
    }

    /// Evaluates `{ weight : Option Float }` into a typed `flickrt.Opt[float64]`.
    pub(super) fn eval_ring_weight_opt(&mut self, opts_expr: &Expr) -> Code<'a> {
        let opt_float = GoType::Opt(OptRepr::Flag(OptPayload::Float));
        if let ExprKind::Record(fields) = &opts_expr.kind
            && fields.len() == 1
            && fields[0].0 == "weight"
        {
            return self.expr_into(&fields[0].1, Some(&opt_float));
        }
        let t = self.expr_typed(opts_expr);
        if let Some(GoType::Record(ref shape)) = t.ty
            && let Some(idx) = shape.index_of("weight")
            && shape.field_go_type(idx) == Some(opt_float)
        {
            let spilled = self.spill_typed(t);
            let field = self.a.alloc_str(&format!(".f{idx}"));
            return Code::from(docvec![self.a, spilled.code.doc, field]);
        }
        let val = self.to_value(t);
        Code::call(call(self.a, "flickrt.HashRingWeightOpt", [val.doc]))
    }

    fn emit_hashring_make(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        if piped.is_some() {
            return None;
        }
        let v_go = self.hashring_elem_type(e.ty.as_deref())?;
        let opts_expr = args.first()?.0;
        let key_expr = args.get(1)?.0;
        if !cb_is_pure(key_expr, 1) {
            return None;
        }
        self.register_go_type(&v_go);
        let opt_int = GoType::Opt(OptRepr::Flag(OptPayload::Int));
        let bw_code = self.eval_ring_base_weight(opts_expr);
        let bw_doc = if quiet(key_expr) {
            bw_code.doc
        } else {
            self.spill_typed(Typed {
                code: bw_code,
                ty: Some(opt_int),
            })
            .code
            .doc
        };
        let str_gt = GoType::Scalar(Native::String);
        let p_opt = Some(v_go.clone());
        let key_doc = if self.cb_is_quiet(key_expr) {
            self.compile_cb1(key_expr, p_opt, Some(&str_gt))
        } else if let Some(cb) =
            self.try_partial_direct_cb(key_expr, slice::from_ref(&p_opt), Some(&str_gt))
        {
            cb
        } else {
            let cb_t = self.eval_cb_spilled(key_expr);
            self.finish_cb1_doc(cb_t, p_opt, Some(&str_gt))
        };
        let v_ty = v_go.go_type();
        let unbox = self.a.text(self.a.alloc_str(&val_unbox_fn_expr(&v_go)));
        let callee = self
            .a
            .alloc_str(&format!("flickrt.HashRingMakeTyped[{v_ty}]"));
        Some(Typed {
            code: Code::call(call(
                self.a,
                callee,
                [bw_doc, key_doc, self.a.text("nil"), unbox],
            )),
            ty: None,
        })
    }

    fn emit_hashring_add(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
        piped_expr: Option<&Expr>,
    ) -> Option<Typed<'a>> {
        let v_go = self
            .hashring_elem_type(e.ty.as_deref())
            .or_else(|| self.hashring_elem_type(Self::last_arg_ty(args, piped_expr)))?;
        self.register_go_type(&v_go);
        let opts_expr = args.first()?.0;
        let node_expr = args.get(1)?.0;
        let ring_opt = args.get(2).map(|(x, _)| *x);
        let w_code = self.eval_ring_weight_opt(opts_expr);
        let w_doc = if !quiet(node_expr) || ring_opt.is_some_and(|r| !quiet(r)) {
            self.spill_typed(Typed {
                code: w_code,
                ty: Some(GoType::Opt(OptRepr::Flag(OptPayload::Float))),
            })
            .code
            .doc
        } else {
            w_code.doc
        };
        let n_code = self.expr_into(node_expr, Some(&v_go));
        let n_doc = if ring_opt.is_some_and(|r| !quiet(r) || has_var_assign(r)) {
            self.spill_typed(Typed {
                code: n_code,
                ty: Some(v_go.clone()),
            })
            .code
            .doc
        } else {
            n_code.doc
        };
        let r_doc = self.eval_value_arg(ring_opt, piped);
        let fb = self.context();
        let v_ty = v_go.go_type();
        let callee = self
            .a
            .alloc_str(&format!("flickrt.HashRingAddTyped[{v_ty}]"));
        Some(Typed {
            code: Code::call(call(self.a, callee, [fb, w_doc, n_doc, r_doc])),
            ty: None,
        })
    }

    fn emit_hashring_add_many(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
        piped_expr: Option<&Expr>,
    ) -> Option<Typed<'a>> {
        let v_go = self
            .hashring_elem_type(e.ty.as_deref())
            .or_else(|| self.hashring_elem_type(Self::last_arg_ty(args, piped_expr)))?;
        self.register_go_type(&v_go);
        let list_gt = GoType::List(Box::new(v_go.clone()));
        let opts_expr = args.first()?.0;
        let nodes_expr = args.get(1)?.0;
        let ring_opt = args.get(2).map(|(x, _)| *x);
        let w_code = self.eval_ring_weight_opt(opts_expr);
        let w_doc = if !quiet(nodes_expr) || ring_opt.is_some_and(|r| !quiet(r)) {
            self.spill_typed(Typed {
                code: w_code,
                ty: Some(GoType::Opt(OptRepr::Flag(OptPayload::Float))),
            })
            .code
            .doc
        } else {
            w_code.doc
        };
        let ns_code = self.expr_into(nodes_expr, Some(&list_gt));
        let ns_doc = if ring_opt.is_some_and(|r| !quiet(r) || has_var_assign(r)) {
            self.spill_typed(Typed {
                code: ns_code,
                ty: Some(list_gt),
            })
            .code
            .doc
        } else {
            ns_code.doc
        };
        let r_doc = self.eval_value_arg(ring_opt, piped);
        let fb = self.context();
        let v_ty = v_go.go_type();
        let callee = self
            .a
            .alloc_str(&format!("flickrt.HashRingAddManyTyped[{v_ty}]"));
        Some(Typed {
            code: Code::call(call(self.a, callee, [fb, w_doc, ns_doc, r_doc])),
            ty: None,
        })
    }

    fn emit_hashring_remove(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
        piped_expr: Option<&Expr>,
    ) -> Option<Typed<'a>> {
        let v_go = self
            .hashring_elem_type(e.ty.as_deref())
            .or_else(|| self.hashring_elem_type(Self::last_arg_ty(args, piped_expr)))?;
        self.register_go_type(&v_go);
        let v_ty = v_go.go_type();
        let v = self.eval_list_args(args, piped, &[Some(v_go), None]);
        let fb = self.context();
        let callee = self
            .a
            .alloc_str(&format!("flickrt.HashRingRemoveTyped[{v_ty}]"));
        Some(Typed {
            code: Code::call(call(self.a, callee, [fb, v[0].doc, v[1].doc])),
            ty: None,
        })
    }

    fn emit_hashring_has(
        &mut self,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
        piped_expr: Option<&Expr>,
    ) -> Option<Typed<'a>> {
        let v_go = self.hashring_elem_type(Self::last_arg_ty(args, piped_expr))?;
        self.register_go_type(&v_go);
        let v_ty = v_go.go_type();
        let v = self.eval_list_args(args, piped, &[Some(v_go), None]);
        let fb = self.context();
        let callee = self
            .a
            .alloc_str(&format!("flickrt.HashRingHasTyped[{v_ty}]"));
        Some(Typed {
            code: Code::call(call(self.a, callee, [fb, v[0].doc, v[1].doc])),
            ty: Some(GoType::Scalar(Native::Bool)),
        })
    }

    fn emit_hashring_get(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let repr = self.opt_repr_of(e.ty.as_deref())?;
        repr.visit_go_types(&mut |gt| self.register_go_type(gt));
        let v = self.eval_list_args(args, piped, &[Some(GoType::Scalar(Native::String)), None]);
        let a = self.a;
        let doc = match &repr {
            OptRepr::BoolSentinel => call(a, "flickrt.HashRingGetBool", [v[0].doc, v[1].doc]),
            OptRepr::RefSentinel => call(a, "flickrt.HashRingGetRef", [v[0].doc, v[1].doc]),
            OptRepr::Flag(_) => {
                let pay_gt = repr.payload_go_type();
                let v_ty = self.go_type_name(pay_gt.as_ref());
                let unbox = match &pay_gt {
                    Some(gt) => a.text(a.alloc_str(&val_unbox_fn_expr(gt))),
                    None => a.text("nil"),
                };
                let callee = a.alloc_str(&format!("flickrt.HashRingGetTyped[{v_ty}]"));
                call(a, callee, [v[0].doc, v[1].doc, unbox])
            }
        };
        Some(Typed {
            code: Code::call(doc),
            ty: Some(GoType::Opt(repr)),
        })
    }

    fn emit_hashring_get_shards(
        &mut self,
        e: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let repr = self.opt_repr_of(e.ty.as_deref())?;
        let OptRepr::Flag(OptPayload::List(ref elem)) = repr else {
            return None;
        };
        let v_go = hashring_val_go_type(Some(elem))?;
        repr.visit_go_types(&mut |gt| self.register_go_type(gt));
        let v_ty = v_go.go_type();
        let unbox = self.a.text(self.a.alloc_str(&val_unbox_fn_expr(&v_go)));
        let v = self.eval_list_args(args, piped, &[Some(GoType::Scalar(Native::Int)), None]);
        let callee = self
            .a
            .alloc_str(&format!("flickrt.HashRingGetShardsTyped[{v_ty}]"));
        Some(Typed {
            code: Code::call(call(self.a, callee, [v[0].doc, v[1].doc, unbox])),
            ty: Some(GoType::Opt(repr)),
        })
    }
}

fn hashring_op_arity(export: &str) -> Option<usize> {
    match export {
        "hashRingMake" | "hashRingRemove" | "hashRingHas" | "hashRingGet" | "hashRingGetShards" => {
            Some(2)
        }
        "hashRingAdd" | "hashRingAddMany" => Some(3),
        _ => None,
    }
}

fn ring_stages_pure(mut e: &Expr) -> bool {
    if let ExprKind::App {
        func,
        arg_first: true,
        stage,
        ..
    } = &e.kind
    {
        if *stage != Stage::Pure {
            return false;
        }
        e = func;
    }
    while let ExprKind::App {
        func,
        arg_first: false,
        stage,
        ..
    } = &e.kind
    {
        if *stage != Stage::Pure {
            return false;
        }
        e = func;
    }
    true
}

#[allow(dead_code)]
fn _keep_doc(_: Document<'_>) {}
