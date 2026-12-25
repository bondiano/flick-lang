//! Inline Go slice loops (`for i, el := range xs`) over concrete `[]T` slices
//! in `Profile::Release` (`self.expand_loops() && !self.generator`), eliminating
//! per-element closure allocations and indirect calls for `map`, `zip`+`map`,
//! `filter`, `fold_left`, `any`, `all`, and `count_by`.

use flick_ir::{Expr, ExprKind, Param, Pat, Stage};
use flick_pretty::{Document, docvec};

use super::Gen;
use super::arith::Native;
use super::derive_ops::TypedMethod;
use super::go_type::{GoType, Typed};
use super::layout::{Code, block, call, statement};
use super::list_cb_emit::peel_pure_lambda;
use super::list_loops::is_irrefutable_pat;
use super::names;
use super::scalar_ops::ScalarMethod;
use super::typed::resolve_scalar_method_head;

struct TypedZipMap<'e> {
    pats: [Pat; 2],
    body: &'e Expr,
    left: (&'e Expr, GoType),
    right: (&'e Expr, GoType),
}

pub(super) struct TypedDirectUnary {
    module: Option<String>,
    func: String,
    param: Option<GoType>,
    ret: Option<GoType>,
    takes_fiber: bool,
}

pub(super) struct TypedDirectBin {
    pub(super) module: Option<String>,
    pub(super) func: String,
    pub(super) p0: Option<GoType>,
    pub(super) p1: Option<GoType>,
    pub(super) ret: Option<GoType>,
    pub(super) takes_fiber: bool,
}

pub(super) enum TypedUnaryCb<'e> {
    Lambda(&'e Param, &'e Expr),
    Direct(Box<TypedDirectUnary>),
    Scalar(ScalarMethod),
    Derived(Box<TypedMethod>),
}

pub(super) enum TypedBinaryCb<'e> {
    Lambda(&'e Param, &'e Param, &'e Expr),
    Direct(Box<TypedDirectBin>),
    Scalar(ScalarMethod),
}

impl<'a> Gen<'a> {
    pub(super) fn classify_typed_unary<'e>(
        &self,
        cb: &'e Expr,
        elem: &GoType,
        ret: &GoType,
    ) -> Option<TypedUnaryCb<'e>> {
        if let Some((params, body)) = peel_pure_lambda(cb, 1)
            && is_irrefutable_pat(&params[0].pat)
        {
            return Some(TypedUnaryCb::Lambda(params[0], body));
        }
        if let Some(sm) = resolve_scalar_method_head(cb, self.input.lang)
            && sm.arity() == 1
            && elem == &GoType::Scalar(sm.scalar())
            && ret == &sm.result()
        {
            return Some(TypedUnaryCb::Scalar(sm));
        }
        if let Some(tm) = self.typed_method_head(cb, None, Some(elem))
            && tm.arity() == 1
            && ret == &tm.result()
        {
            return Some(TypedUnaryCb::Derived(Box::new(tm)));
        }
        if let ExprKind::Local(name) = &cb.kind {
            let lf = self.local_direct_shape(name)?;
            if lf.params != 1 || lf.effects != 0 || lf.types.nullary {
                return None;
            }
            return Some(TypedUnaryCb::Direct(Box::new(TypedDirectUnary {
                module: None,
                func: lf.var.to_owned(),
                param: lf.types.param(0).cloned(),
                ret: lf.types.result().cloned(),
                takes_fiber: lf.takes_fiber,
            })));
        }
        let (module, name) = match &cb.kind {
            ExprKind::Global { module, name, .. } => (module.as_str(), name.as_str()),
            ExprKind::Dicts(inner, dicts) if dicts.is_empty() => match &inner.kind {
                ExprKind::Global { module, name, .. } => (module.as_str(), name.as_str()),
                _ => return None,
            },
            _ => return None,
        };
        let t = self.direct_shape(module, name, 0)?;
        if t.params != 1 || t.effects != 0 {
            return None;
        }
        Some(TypedUnaryCb::Direct(Box::new(TypedDirectUnary {
            func: names::func(&t.module, &t.name),
            module: Some(t.module),
            param: t.types.param(0).cloned(),
            ret: t.types.result().cloned(),
            takes_fiber: true,
        })))
    }

    pub(super) fn classify_typed_binary<'e>(
        &self,
        cb: &'e Expr,
        acc_ty: Option<&GoType>,
        elem: &GoType,
    ) -> Option<TypedBinaryCb<'e>> {
        if let Some((params, body)) = peel_pure_lambda(cb, 2)
            && is_irrefutable_pat(&params[0].pat)
            && is_irrefutable_pat(&params[1].pat)
        {
            return Some(TypedBinaryCb::Lambda(params[0], params[1], body));
        }
        if let Some(sm) = resolve_scalar_method_head(cb, self.input.lang)
            && sm.arity() == 2
            && acc_ty == Some(&GoType::Scalar(sm.scalar()))
            && elem == &GoType::Scalar(sm.scalar())
            && acc_ty == Some(&sm.result())
        {
            return Some(TypedBinaryCb::Scalar(sm));
        }
        if let ExprKind::Local(name) = &cb.kind {
            let lf = self.local_direct_shape(name)?;
            if lf.params != 2 || lf.effects != 0 {
                return None;
            }
            return Some(TypedBinaryCb::Direct(Box::new(TypedDirectBin {
                module: None,
                func: lf.var.to_owned(),
                p0: lf.types.param(0).cloned(),
                p1: lf.types.param(1).cloned(),
                ret: lf.types.result().cloned(),
                takes_fiber: lf.takes_fiber,
            })));
        }
        let (module, name) = match &cb.kind {
            ExprKind::Global { module, name, .. } => (module.as_str(), name.as_str()),
            ExprKind::Dicts(inner, dicts) if dicts.is_empty() => match &inner.kind {
                ExprKind::Global { module, name, .. } => (module.as_str(), name.as_str()),
                _ => return None,
            },
            _ => return None,
        };
        let t = self.direct_shape(module, name, 0)?;
        if t.params != 2 || t.effects != 0 {
            return None;
        }
        Some(TypedBinaryCb::Direct(Box::new(TypedDirectBin {
            func: names::func(&t.module, &t.name),
            module: Some(t.module),
            p0: t.types.param(0).cloned(),
            p1: t.types.param(1).cloned(),
            ret: t.types.result().cloned(),
            takes_fiber: true,
        })))
    }

    pub(super) fn emit_typed_unary_step(
        &mut self,
        cb: &TypedUnaryCb<'_>,
        t_el: &'a str,
        in_elem: &GoType,
        out_elem: &GoType,
    ) -> Code<'a> {
        let a = self.a;
        match cb {
            TypedUnaryCb::Lambda(param, body) => {
                self.bind_loop_param(param, a.text(t_el), Some(in_elem.clone()));
                self.expr_into(body, Some(out_elem))
            }
            TypedUnaryCb::Scalar(sm) => self.scalar_method_call(*sm, &[Code::leaf(a, t_el)]).code,
            TypedUnaryCb::Derived(tm) => self.typed_method_call(tm, &[Code::leaf(a, t_el)]).code,
            TypedUnaryCb::Direct(d) => {
                if let Some(m) = &d.module {
                    self.reads(m);
                }
                if let Some(gt) = &d.ret {
                    self.register_go_type(gt);
                }
                let arg = self.coerce(
                    Typed {
                        code: self.code(t_el),
                        ty: Some(in_elem.clone()),
                    },
                    d.param.as_ref(),
                );
                let c = if d.takes_fiber {
                    Code::call(call(a, a.alloc_str(&d.func), [self.context(), arg.doc]))
                } else {
                    Code::call(call(a, a.alloc_str(&d.func), [arg.doc]))
                };
                self.coerce(
                    Typed {
                        code: c,
                        ty: d.ret.clone(),
                    },
                    Some(out_elem),
                )
            }
        }
    }

    pub(super) fn try_inline_typed_map(
        &mut self,
        cb_expr: &Expr,
        xs_opt: Option<&Expr>,
        piped: Option<&(Typed<'a>, Stage)>,
        in_elem: &GoType,
        out_elem: &GoType,
    ) -> Option<Typed<'a>> {
        if !self.expand_loops() || self.generator {
            return None;
        }
        if piped.is_none()
            && let Some(xs_e) = xs_opt
        {
            if let Some(fused) = self.try_inline_typed_zip_map(cb_expr, xs_e, out_elem) {
                return Some(fused);
            }
            if let Some(fused) = self.try_inline_typed_range_map(cb_expr, xs_e, in_elem, out_elem) {
                return Some(fused);
            }
        }
        let cb = self.classify_typed_unary(cb_expr, in_elem, out_elem)?;
        let in_list = GoType::List(Box::new(in_elem.clone()));
        let out_list = GoType::List(Box::new(out_elem.clone()));
        self.register_go_type(&in_list);
        self.register_go_type(&out_list);
        let xs_doc = self.eval_slice_arg(xs_opt, piped, &in_list);
        let a = self.a;
        let (t_in, t_out, t_i, t_el) = (self.temp(), self.temp(), self.temp(), self.temp());
        let in_ty = self.go_type_name(Some(&in_list));
        let out_ty = self.go_type_name(Some(&out_list));
        self.emit(docvec![a, "var ", t_in, " ", in_ty, " = ", xs_doc]);
        self.emit(docvec![
            a, "var ", t_out, " ", out_ty, " = make(", out_ty, ", len(", t_in, "))"
        ]);
        self.emit_guard(t_out);
        let (mut stmts, mapped) = self.in_loop_scope(Some(t_el), |g| {
            g.emit_typed_unary_step(&cb, t_el, in_elem, out_elem)
        });
        stmts.push(statement(a, docvec![a, t_out, "[", t_i, "] = ", mapped.doc]).into());
        self.emit(docvec![
            a,
            "for ",
            t_i,
            ", ",
            t_el,
            " := range ",
            t_in,
            " ",
            block(a, stmts)
        ]);
        Some(Typed {
            code: self.code(t_out),
            ty: Some(out_list),
        })
    }

    fn match_typed_zip_map<'e>(
        &self,
        cb_expr: &'e Expr,
        xs_expr: &'e Expr,
    ) -> Option<TypedZipMap<'e>> {
        let (params, body) = peel_pure_lambda(cb_expr, 1)?;
        let Pat::Tuple(pats) = &params[0].pat else {
            return None;
        };
        if pats.len() != 2 || !is_irrefutable_pat(&pats[0]) || !is_irrefutable_pat(&pats[1]) {
            return None;
        }
        let (zhead, zargs) = xs_expr.spine();
        let [(as_expr, Stage::Pure), (bs_expr, Stage::Pure)] = zargs.as_slice() else {
            return None;
        };
        let ExprKind::Global { module, name, .. } = &zhead.kind else {
            return None;
        };
        if self.builtin_list_foreign(module, name, 0) != Some(("flick:rt", "listZip")) {
            return None;
        }
        let GoType::List(elem_a) = self
            .predict_go_type(as_expr, &[])
            .or_else(|| self.go_type_of(as_expr.ty.as_deref()))?
        else {
            return None;
        };
        let GoType::List(elem_b) = self
            .predict_go_type(bs_expr, &[])
            .or_else(|| self.go_type_of(bs_expr.ty.as_deref()))?
        else {
            return None;
        };
        Some(TypedZipMap {
            pats: [pats[0].clone(), pats[1].clone()],
            body,
            left: (*as_expr, *elem_a),
            right: (*bs_expr, *elem_b),
        })
    }

    fn try_inline_typed_zip_map(
        &mut self,
        cb_expr: &Expr,
        xs_expr: &Expr,
        out_elem: &GoType,
    ) -> Option<Typed<'a>> {
        let TypedZipMap {
            pats: [pat_a, pat_b],
            body,
            left: (as_expr, elem_a),
            right: (bs_expr, elem_b),
        } = self.match_typed_zip_map(cb_expr, xs_expr)?;
        let list_a = GoType::List(Box::new(elem_a.clone()));
        let list_b = GoType::List(Box::new(elem_b.clone()));
        let out_list = GoType::List(Box::new(out_elem.clone()));
        self.register_go_type(&list_a);
        self.register_go_type(&list_b);
        self.register_go_type(&out_list);
        let pair = self.ordered_into(
            &[as_expr, bs_expr],
            &[Some(list_a.clone()), Some(list_b.clone())],
        );
        let a = self.a;
        let (left_var, right_var, len_var, out_var, idx_var) = (
            self.temp(),
            self.temp(),
            self.temp(),
            self.temp(),
            self.temp(),
        );
        let (left_ty, right_ty, res_ty) = (
            self.go_type_name(Some(&list_a)),
            self.go_type_name(Some(&list_b)),
            self.go_type_name(Some(&out_list)),
        );
        self.emit(docvec![
            a,
            "var ",
            left_var,
            " ",
            left_ty,
            " = ",
            pair[0].doc
        ]);
        self.emit(docvec![
            a,
            "var ",
            right_var,
            " ",
            right_ty,
            " = ",
            pair[1].doc
        ]);
        self.emit(docvec![
            a,
            "var ",
            len_var,
            " int = min(len(",
            left_var,
            "), len(",
            right_var,
            "))"
        ]);
        self.emit(docvec![
            a, "var ", out_var, " ", res_ty, " = make(", res_ty, ", ", len_var, ")"
        ]);
        self.emit_guard(out_var);
        let p_a = Param {
            pat: pat_a,
            stage: Stage::Pure,
            ty: None,
            binder_types: Vec::new(),
        };
        let p_b = Param {
            pat: pat_b,
            stage: Stage::Pure,
            ty: None,
            binder_types: Vec::new(),
        };
        let (mut stmts, mapped) = self.in_loop_scope(None, |g| {
            g.bind_loop_param(&p_a, docvec![a, left_var, "[", idx_var, "]"], Some(elem_a));
            g.bind_loop_param(&p_b, docvec![a, right_var, "[", idx_var, "]"], Some(elem_b));
            g.expr_into(body, Some(out_elem))
        });
        stmts.push(statement(a, docvec![a, out_var, "[", idx_var, "] = ", mapped.doc]).into());
        self.emit(docvec![
            a,
            "for ",
            idx_var,
            " := 0; ",
            idx_var,
            " < ",
            len_var,
            "; ",
            idx_var,
            "++ ",
            block(a, stmts)
        ]);
        Some(Typed {
            code: self.code(out_var),
            ty: Some(out_list),
        })
    }

    pub(super) fn try_inline_typed_filter(
        &mut self,
        cb_expr: &Expr,
        xs_opt: Option<&Expr>,
        piped: Option<&(Typed<'a>, Stage)>,
        elem: &GoType,
    ) -> Option<Typed<'a>> {
        if !self.expand_loops() || self.generator {
            return None;
        }
        let bool_gt = GoType::Scalar(Native::Bool);
        let cb = self.classify_typed_unary(cb_expr, elem, &bool_gt)?;
        let list_gt = GoType::List(Box::new(elem.clone()));
        self.register_go_type(&list_gt);
        let xs_doc = self.eval_slice_arg(xs_opt, piped, &list_gt);
        let a = self.a;
        let (t_in, t_out, t_el) = (self.temp(), self.temp(), self.temp());
        let list_ty = self.go_type_name(Some(&list_gt));
        self.emit(docvec![a, "var ", t_in, " ", list_ty, " = ", xs_doc]);
        self.emit(docvec![
            a, "var ", t_out, " ", list_ty, " = ", list_ty, "{}"
        ]);
        self.emit_guard(t_out);
        let (mut stmts, cond) = self.in_loop_scope(Some(t_el), |g| {
            g.emit_typed_unary_step(&cb, t_el, elem, &bool_gt).doc
        });
        let push = statement(a, docvec![a, t_out, " = append(", t_out, ", ", t_el, ")"]);
        stmts.push(statement(a, docvec![a, "if ", cond, " ", block(a, [push])]).into());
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
            code: self.code(t_out),
            ty: Some(list_gt),
        })
    }

    pub(super) fn try_inline_typed_pred(
        &mut self,
        export: &str,
        cb_expr: &Expr,
        xs_opt: Option<&Expr>,
        piped: Option<&(Typed<'a>, Stage)>,
        elem: &GoType,
    ) -> Option<Typed<'a>> {
        if !self.expand_loops() || self.generator {
            return None;
        }
        if piped.is_none()
            && let Some(s_expr) = xs_opt.and_then(|xs| self.match_string_chars(xs))
            && let Some(fused) = self.try_inline_chars_pred(export, cb_expr, s_expr)
        {
            return Some(fused);
        }
        let bool_gt = GoType::Scalar(Native::Bool);
        let cb = self.classify_typed_unary(cb_expr, elem, &bool_gt)?;
        let list_gt = GoType::List(Box::new(elem.clone()));
        self.register_go_type(&list_gt);
        let xs_doc = self.eval_slice_arg(xs_opt, piped, &list_gt);
        let a = self.a;
        let (t_in, t_res, t_el) = (self.temp(), self.temp(), self.temp());
        let list_ty = self.go_type_name(Some(&list_gt));
        self.emit(docvec![a, "var ", t_in, " ", list_ty, " = ", xs_doc]);
        let res_scalar = if export == "countBy" {
            self.emit(docvec![a, "var ", t_res, " int32 = int32(0)"]);
            self.emit_guard(t_res);
            let (mut stmts, cond) = self.in_loop_scope(Some(t_el), |g| {
                g.emit_typed_unary_step(&cb, t_el, elem, &bool_gt).doc
            });
            let inc = statement(a, docvec![a, t_res, "++"]);
            stmts.push(statement(a, docvec![a, "if ", cond, " ", block(a, [inc])]).into());
            self.emit(docvec![
                a,
                "for _, ",
                t_el,
                " := range ",
                t_in,
                " ",
                block(a, stmts)
            ]);
            Native::Int
        } else {
            let is_any = export == "listAny";
            let (init_lit, hit_lit) = if is_any {
                ("false", "true")
            } else {
                ("true", "false")
            };
            self.emit(docvec![a, "var ", t_res, " bool = ", init_lit]);
            self.emit_guard(t_res);
            let (mut stmts, cond) = self.in_loop_scope(Some(t_el), |g| {
                g.emit_typed_unary_step(&cb, t_el, elem, &bool_gt).doc
            });
            let test: Document<'a> = if is_any { cond } else { docvec![a, "!", cond] };
            let hit = [
                statement(a, docvec![a, t_res, " = ", hit_lit]),
                statement(a, "break"),
            ];
            stmts.push(statement(a, docvec![a, "if ", test, " ", block(a, hit)]).into());
            self.emit(docvec![
                a,
                "for _, ",
                t_el,
                " := range ",
                t_in,
                " ",
                block(a, stmts)
            ]);
            Native::Bool
        };
        Some(Typed {
            code: self.code(t_res),
            ty: Some(GoType::Scalar(res_scalar)),
        })
    }
}
