//! Calls of functions that take or return Go's own typed representations,
//! plus typed `Option` constructor emission and boundary coercions.

use flick_backend_support::names as js_names;
use flick_pretty::docvec;

use super::go_type::{GoType, OptCon, OptRepr, Typed, Want};
use super::layout::{Code, call};
use super::list_conv::ListConvDirection;
use super::list_typed::list_box_doc;
pub(super) use super::scalar_ops::{ScalarMethod, resolve_scalar_method_head};
use super::shape::Types;
use super::{Gen, names, own};
use flick_ir::{Constructor, Expr, ExprKind, IrType, Stage};

/// Resolved direct-call head metadata for typed call emission.
pub(super) struct TypedHead<'a> {
    pub(super) func: &'a str,
    pub(super) types: Types,
    pub(super) params: usize,
    pub(super) takes_fiber: bool,
}

impl<'a> Gen<'a> {
    pub(super) fn opt_con(&self, c: &Constructor) -> Option<OptCon> {
        match js_names::native(self.input.lang, c) {
            Some(js_names::Native::Some) => Some(OptCon::Some),
            Some(js_names::Native::None) => Some(OptCon::None),
            _ => None,
        }
    }

    pub(super) fn go_type_of(&self, ty: Option<&IrType>) -> Option<GoType> {
        let decls = self.decls?;
        if self.specialized {
            GoType::of_specialized(self.input.lang, decls, ty)
        } else {
            GoType::of(self.input.lang, decls, ty)
        }
    }

    pub(super) fn opt_repr_of(&self, ty: Option<&IrType>) -> Option<OptRepr> {
        let decls = self.decls?;
        OptRepr::of(self.input.lang, decls, ty)
    }

    pub(super) fn go_type_name(&self, ty: Option<&GoType>) -> &'a str {
        match ty {
            Some(gt) => self.a.alloc_str(&gt.go_type()),
            None => "flickrt.Value",
        }
    }

    /// Converts `t` into an erased `flickrt.Value`-compatible expression.
    #[allow(
        clippy::wrong_self_convention,
        reason = "records boundary conversion sites on Gen"
    )]
    pub(super) fn to_value(&mut self, t: Typed<'a>) -> Code<'a> {
        if let Some(ref gt) = t.ty {
            self.register_go_type(gt);
            self.record_boundary_conv(ListConvDirection::Box, gt);
        }
        match t.ty {
            Some(GoType::Ordering) => call(self.a, "flickrt.BoxOrdering", [t.code.doc]).into(),
            Some(GoType::Opt(r)) => r.box_doc(self.a, t.code.doc).into(),
            Some(GoType::Adt(s)) => s.box_doc(self.a, t.code.doc).into(),
            Some(GoType::Tuple(s)) => s.box_doc(self.a, t.code.doc).into(),
            Some(GoType::List(elem)) => list_box_doc(self.a, t.code.doc, &elem),
            Some(GoType::Fun(fun)) => fun.box_doc(self.a, t.code.doc).into(),
            Some(GoType::Scalar(_) | GoType::Record(_)) | None => t.code,
        }
    }

    /// Converts `t` into the exact requested representation (`None` means erased
    /// `flickrt.Value`).
    pub(super) fn coerce(&mut self, t: Typed<'a>, want: Option<&GoType>) -> Code<'a> {
        if t.ty.as_ref() == want {
            return t.code;
        }
        if let (Some(GoType::Fun(actual)), Some(GoType::Fun(expected))) = (&t.ty, want)
            && actual.params.len() == expected.params.len()
            && actual.effectful == expected.effectful
        {
            self.register_go_type(&GoType::Fun(actual.clone()));
            self.register_go_type(&GoType::Fun(expected.clone()));
            return expected.adapt_doc(self.a, t.code.doc, actual).into();
        }
        let val = self.to_value(t);
        match want {
            Some(gt) => {
                self.register_go_type(gt);
                self.record_boundary_conv(ListConvDirection::Unbox, gt);
                gt.unbox_doc(self.a, val.doc).into()
            }
            None => val,
        }
    }

    /// Spills `t` into a temporary variable of its exact Go type unless atomic.
    pub(super) fn spill_typed(&mut self, t: Typed<'a>) -> Typed<'a> {
        if t.code.atomic {
            return t;
        }
        if let Some(gt) = &t.ty {
            self.register_go_type(gt);
        }
        let temp = self.temp();
        let go_ty = self.go_type_name(t.ty.as_ref());
        self.emit(docvec![self.a, "var ", temp, " ", go_ty, " = ", t.code]);
        self.emit_guard(temp);
        Typed {
            code: self.code(temp),
            ty: t.ty,
        }
    }

    /// Declares the local `name` with `value` and its optional typed Go type.
    pub(super) fn bind_typed(&mut self, name: &str, value: Code<'a>, ty: Option<GoType>) {
        if let Some(gt) = &ty {
            self.register_go_type(gt);
        }
        let l = self.a.alloc_str(&names::local(name));
        let go_ty = self.go_type_name(ty.as_ref());
        self.emit(docvec![self.a, "var ", l, " ", go_ty, " = ", value]);
        self.emit_guard(l);
        self.raw_origins.remove(name);
        self.forget_schema_local(name);
        self.local_funcs.remove(name);
        self.scalar_refs.remove(name);
        match ty {
            Some(gt) => {
                self.go_types.insert(name.to_owned(), gt);
            }
            None => {
                self.go_types.remove(name);
            }
        }
    }

    fn want_opt_repr(&self, e: &Expr, want: Want<'_>) -> Option<OptRepr> {
        match want {
            Want::Exact(GoType::Opt(r)) => Some(r.clone()),
            Want::Any => self.opt_repr_of(e.ty.as_deref()),
            Want::Value | Want::Exact(_) => None,
        }
    }

    pub(super) fn try_opt_con(&mut self, e: &Expr, want: Want<'_>) -> Option<Typed<'a>> {
        let a = self.a;
        match &e.kind {
            ExprKind::Con(c) if self.opt_con(c) == Some(OptCon::None) => {
                Some(if let Some(r) = self.want_opt_repr(e, want) {
                    r.visit_go_types(&mut |gt| self.register_go_type(gt));
                    Typed {
                        code: r.none_code(a),
                        ty: Some(GoType::Opt(r)),
                    }
                } else if self.specialized {
                    Typed {
                        code: self.code("flickrt.None"),
                        ty: None,
                    }
                } else {
                    Typed {
                        code: a.text(self.once("flickrt.Nullary(\"None\")")).into(),
                        ty: None,
                    }
                })
            }
            ExprKind::App { func, arg, .. } if matches!(&func.kind, ExprKind::Con(c) if self.opt_con(c) == Some(OptCon::Some)) => {
                Some(if let Some(r) = self.want_opt_repr(e, want) {
                    r.visit_go_types(&mut |gt| self.register_go_type(gt));
                    let payload = self.expr_into(arg, r.payload_go_type().as_ref());
                    Typed {
                        code: r.some_code(a, payload.doc),
                        ty: Some(GoType::Opt(r)),
                    }
                } else {
                    let payload = self.expr(arg);
                    let code = if self.specialized {
                        call(a, "flickrt.Some", [payload.doc])
                    } else {
                        call(a, "flickrt.NewData", [a.text("\"Some\""), payload.doc])
                    };
                    Typed {
                        code: code.into(),
                        ty: None,
                    }
                })
            }
            _ => None,
        }
    }

    pub(super) fn piped_arg_want(
        &self,
        func: &Expr,
        arg: &Expr,
        e_ty: Option<&IrType>,
        want: Want<'_>,
    ) -> Option<GoType> {
        let (head, args) = func.spine();
        let total = args.len() + 1;
        let last = total - 1;
        if let ExprKind::Con(c) = &head.kind
            && c.arity == total
        {
            if let Some((shape, vi)) = self.adt_con_target(c, e_ty, want) {
                return shape.field_go_type(vi, last);
            }
            match self.own_held(c) {
                Some(own::Held::Fields(slots)) if slots.iter().any(Option::is_some) => {
                    return slots.get(last).copied().flatten().map(GoType::Scalar);
                }
                Some(own::Held::Record(shape)) if last == 0 => {
                    return Some(GoType::Record(shape));
                }
                _ => {}
            }
        }
        if let Some(m) = self.scalar_method_head(head)
            && total == m.arity()
        {
            return Some(GoType::Scalar(m.scalar()));
        }
        let first_op = args.first().map(|(a, _)| *a).or(Some(arg));
        if let Some(m) = self.typed_method_head(head, first_op, None)
            && total == m.arity()
        {
            return Some(m.operand_go_type());
        }
        if let Some(ob) = self.opt_builtin_head(head, total, |idx| {
            if idx == last {
                Some(arg)
            } else {
                args.get(idx).map(|(a, _)| *a)
            }
        }) {
            return ob.arg_want(last);
        }
        if let Some(lw) = self
            .list_piped_arg_want(head, total, arg)
            .or_else(|| self.hash_piped_arg_want(head, total, arg))
            .or_else(|| self.trie_piped_arg_want(head, total, arg))
            .or_else(|| self.array_piped_arg_want(head, total))
        {
            return Some(lw);
        }
        if let Some(th) = self.typed_head(head) {
            if total >= th.params && last < th.params {
                return th.types.param(last).cloned();
            }
            if total > th.params
                && let Some(GoType::Fun(fun)) = th.types.result()
            {
                return fun.param_at(last - th.params).cloned();
            }
            return None;
        }
        if self.specialized
            && let Some(GoType::Fun(fun)) = self.predict_go_type(head, &[])
        {
            return fun.param_at(last).cloned();
        }
        None
    }

    pub(super) fn typed_con_call(&self, make: &'a str, all: &[Code<'a>]) -> Typed<'a> {
        Typed {
            code: Code::call(call(self.a, make, all.iter().map(|arg| arg.doc))),
            ty: None,
        }
    }

    pub(super) fn typed_head(&self, head: &Expr) -> Option<TypedHead<'a>> {
        let method;
        let (module, name, dicts) = match &head.kind {
            ExprKind::Local(name) => {
                let lf = self.local_direct_shape(name)?;
                return Some(TypedHead {
                    func: lf.var,
                    types: lf.types,
                    params: lf.params,
                    takes_fiber: lf.takes_fiber,
                });
            }
            ExprKind::Global { module, name, .. } => (module, name, 0),
            ExprKind::Dicts(inner, dicts) => match &inner.kind {
                ExprKind::Global { module, name, .. } => (module, name, dicts.len()),
                _ => return None,
            },
            ExprKind::Method { dict, name, .. } => {
                method = self.direct_method(dict, name)?;
                let flick_ir::Dict::Instance { args, .. } = dict else {
                    return None;
                };
                (&method.0, &method.1, args.len())
            }
            _ => return None,
        };
        let t = self.direct_shape(module, name, dicts)?;
        Some(TypedHead {
            func: self.a.alloc_str(&names::func(&t.module, &t.name)),
            types: t.types,
            params: t.params,
            takes_fiber: true,
        })
    }

    pub(super) fn typed_result_with(
        &self,
        e: &Expr,
        extra: &[(&str, Option<GoType>)],
    ) -> Option<GoType> {
        let mut head = e;
        let mut given = 0;
        let mut piped_arg = None;
        if let ExprKind::App {
            func,
            arg,
            arg_first: true,
            ..
        } = &e.kind
        {
            head = func;
            given = 1;
            piped_arg = Some(arg.as_ref());
        }
        let mut spine_first = None;
        let mut spine_last = None;
        while let ExprKind::App {
            func,
            arg,
            arg_first: false,
            ..
        } = &head.kind
        {
            if spine_last.is_none() {
                spine_last = Some(arg.as_ref());
            }
            spine_first = Some(arg.as_ref());
            head = func;
            given += 1;
        }
        let first_arg = spine_first.or(piped_arg);
        let last_arg = piped_arg.or(spine_last);
        if let ExprKind::Con(c) = &head.kind
            && c.arity == given
        {
            if self.ord_con(c).is_some() {
                return Some(GoType::Ordering);
            }
            if let Some((shape, _)) = self.adt_con_target(c, e.ty.as_deref(), Want::Any) {
                return Some(GoType::Adt(shape));
            }
        }
        if let Some(method) = self.scalar_method_head(head)
            && given == method.arity()
        {
            return Some(method.result());
        }
        let first_ty = first_arg.and_then(|a| self.predict_go_type(a, extra));
        if let Some(method) = self.typed_method_head(head, first_arg, first_ty.as_ref())
            && given == method.arity()
        {
            return Some(method.result());
        }
        if let Some(ob) =
            self.opt_builtin_head(head, given, |idx| (idx + 1 == given).then_some(last_arg)?)
            && given == ob.arity()
        {
            return ob.result_ty();
        }
        if let Some(lt) = self
            .list_call_result_ty(e, head, given, last_arg, extra)
            .or_else(|| self.hash_call_result_ty(e, head, given))
            .or_else(|| self.trie_call_result_ty(e, head, given))
            .or_else(|| self.hashring_call_result_ty(e, head, given))
            .or_else(|| self.array_call_result_ty(e, head, given))
            .or_else(|| self.slot_call_result_ty(head, given))
        {
            return Some(lt);
        }
        if let Some(st) = self.stream_or_runtime_result_ty(e, extra) {
            return Some(st);
        }
        let shadowed_local =
            matches!(&head.kind, ExprKind::Local(name) if extra.iter().any(|(k, _)| k == name));
        if !shadowed_local && let Some(th) = self.typed_head(head) {
            if given == th.params {
                return th.types.result().cloned();
            }
            if given > th.params
                && let Some(GoType::Fun(fun)) = th.types.result()
            {
                return fun.result_after(given - th.params).cloned();
            }
            return None;
        }
        if self.specialized
            && let Some(GoType::Fun(fun)) = self.predict_go_type(head, extra)
        {
            return fun.result_after(given).cloned();
        }
        None
    }

    pub(super) fn typed_call(
        &mut self,
        head: TypedHead<'a>,
        all: &[Code<'a>],
        exprs: &[&Expr],
        result_expr: Option<&Expr>,
    ) -> Typed<'a> {
        let a = self.a;
        let TypedHead {
            func: f,
            types,
            params,
            takes_fiber,
        } = head;
        self.register_types(&types);
        let dicts = all.len() - params;
        let differs = |go: Option<&GoType>, of: &Expr| {
            go.zip(self.go_type_of(of.ty.as_deref()).as_ref())
                .is_some_and(|(go, flick)| go != flick)
        };
        let mut wrong = result_expr.is_some_and(|e| differs(types.result(), e));
        let mut args = Vec::with_capacity(usize::from(takes_fiber) + all.len());
        if takes_fiber {
            args.push(self.context());
        }
        for (i, arg) in all
            .iter()
            .enumerate()
            .take(if types.nullary { dicts } else { all.len() })
        {
            if let Some(p) = i.checked_sub(dicts)
                && let (Some(go_ty), Some(of)) = (types.param(p), exprs.get(p))
            {
                wrong |= differs(Some(go_ty), of);
            }
            args.push(arg.doc);
        }
        if wrong {
            let span = result_expr
                .or_else(|| exprs.first().copied())
                .map(|e| e.span);
            let message = format!("the Go types of `{f}` are not those of its Flick type");
            self.errors.push((message, span));
        }
        Typed {
            code: Code::call(call(a, f, args)),
            ty: types.result().cloned(),
        }
    }

    /// A computed Unit still runs before its nullary callee. A piped
    /// argument has already been evaluated and spilled by the caller.
    pub(super) fn call_arguments(
        &mut self,
        args: &[(&Expr, Stage)],
        exprs: &[&Expr],
        wants: &[Option<GoType>],
        nullary: bool,
        given: &mut [Code<'a>],
    ) -> Vec<(Code<'a>, Stage)> {
        let mut values = Vec::with_capacity(args.len());
        let start = if nullary && let Some((arg, stage)) = args.first() {
            for dict in given {
                *dict = self.spill(*dict);
            }
            self.discard(arg);
            values.push((self.code("flickrt.Unit"), *stage));
            1
        } else {
            0
        };
        values.extend(
            self.ordered_into(&exprs[start..], &wants[start..])
                .into_iter()
                .zip(args[start..].iter().map(|(_, stage)| *stage)),
        );
        values
    }
}
