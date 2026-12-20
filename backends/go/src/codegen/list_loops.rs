//! Specialized direct Go slice loops for pure unary higher-order list
//! combinators (`map`, `filter`, `filter_map`, `find`, `any`, `all`, `count_by`)
//! in `Profile::Release` (`#1049`).

use flick_ir::{Binding as IrBinding, Expr, ExprKind, IrType, ItemKind, Lit, Param, Pat, Stage};
use flick_pretty::{Document, docvec};

use super::Gen;
use super::arith::Native;
use super::go_type::{GoType, Typed};
use super::layout::{Code, block, call, statement};
use super::list_fold::expr_binds_name;
use super::names;

struct DirectUnary {
    module: String,
    func: String,
    param: Option<GoType>,
    ret: Option<GoType>,
}

enum UnaryCb<'e> {
    Lambda(&'e Param, &'e Expr),
    Direct(Box<DirectUnary>),
}

pub(super) fn is_irrefutable_pat(pat: &Pat) -> bool {
    match pat {
        Pat::Wild | Pat::Bind(_) | Pat::Lit(Lit::Unit) => true,
        Pat::Tuple(items) => items.iter().all(is_irrefutable_pat),
        Pat::Record(fields) => fields.iter().all(|(_, p)| is_irrefutable_pat(p)),
        Pat::As(inner, _) => is_irrefutable_pat(inner),
        Pat::Lit(_) | Pat::List(..) | Pat::Con(..) | Pat::Or(_) => false,
    }
}

impl<'a> Gen<'a> {
    pub(super) fn foreign_module_export(
        &self,
        module: &str,
        name: &str,
        expected_dicts: usize,
    ) -> Option<(&'a str, &'a str)> {
        let m = self
            .input
            .builtins
            .iter()
            .copied()
            .find(|m| m.name == module)?;
        for item in &m.items {
            if let ItemKind::Foreign(f) = &item.kind
                && f.name == name
                && f.dicts == expected_dicts
                && let IrBinding::Module { from, name: export } = &f.binding
            {
                return Some((from.as_str(), export.as_str()));
            }
        }
        None
    }

    pub(super) fn try_specialized_list_loop(
        &mut self,
        (from, export): (&str, &str),
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
        e_ty: Option<&IrType>,
    ) -> Option<Typed<'a>> {
        if self.generator {
            return None;
        }
        match (from, export) {
            ("flick:rt", "listMap") => self.try_loop_map(args, piped),
            ("flick:rt", "listFold") => self.try_loop_fold(args, piped, e_ty),
            ("flick:rt", "listFilter") => self.try_loop_filter(args, piped),
            ("flick:rt", "listFilterMap") => self.try_loop_filter_map(args, piped),
            ("flick:rt", "listFind") => self.try_loop_find(args, piped),
            ("flick:rt", "listAny") => self.try_loop_any_all(args, piped, true),
            ("flick:rt", "listAll") => self.try_loop_any_all(args, piped, false),
            ("flick:Array", "countBy") => self.try_loop_count_by(args, piped),
            _ => None,
        }
    }

    fn classify_unary_cb<'e>(&self, cb: &'e Expr) -> Option<UnaryCb<'e>> {
        match &cb.kind {
            ExprKind::Lambda { params, body }
                if params.len() == 1
                    && params[0].stage == Stage::Pure
                    && is_irrefutable_pat(&params[0].pat) =>
            {
                Some(UnaryCb::Lambda(&params[0], body))
            }
            ExprKind::Global { module, name, .. } => {
                let t = self.direct_shape(module, name, 0)?;
                if t.params != 1 || t.effects != 0 {
                    return None;
                }
                Some(UnaryCb::Direct(Box::new(DirectUnary {
                    func: names::func(&t.module, &t.name),
                    module: t.module,
                    param: t.types.param(0).cloned(),
                    ret: t.types.result().cloned(),
                })))
            }
            _ => None,
        }
    }

    fn eval_unary_list_args<'e>(
        &mut self,
        args: &[(&'e Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<(UnaryCb<'e>, Code<'a>)> {
        let (cb_expr, xs_expr) = match (args, piped) {
            ([(c, _), (x, _)], None) => (*c, Some(*x)),
            ([(c, _)], Some(_)) => (*c, None),
            _ => return None,
        };
        let cb = self.classify_unary_cb(cb_expr)?;
        let xs = match (xs_expr, piped) {
            (Some(ex), _) => self.expr(ex),
            (None, Some((v, _))) => self.to_value(v.clone()),
            (None, None) => unreachable!(),
        };
        Some((cb, xs))
    }

    pub(super) fn bind_loop_param(
        &mut self,
        param: &Param,
        raw_doc: Document<'a>,
        pty: Option<GoType>,
    ) {
        self.bind_loop_param_raw(param, raw_doc, pty, None);
    }

    pub(super) fn bind_loop_param_raw(
        &mut self,
        param: &Param,
        raw_doc: Document<'a>,
        pty: Option<GoType>,
        origin: Option<(&'a str, &Expr)>,
    ) {
        let a = self.a;
        match &param.pat {
            Pat::Wild | Pat::Lit(Lit::Unit) => {}
            Pat::Bind(name) => {
                let has_pty = pty.is_some();
                self.bind_typed(name, raw_doc.into(), pty);
                if has_pty
                    && let Some((t_raw, body)) = origin
                    && !expr_binds_name(body, name)
                {
                    self.raw_origins.insert(name.clone(), t_raw);
                }
            }
            pat => match pty {
                Some(gt) => {
                    self.register_go_type(&gt);
                    let t = self.temp();
                    let go_ty = self.go_type_name(Some(&gt));
                    self.emit(docvec![a, "var ", t, " ", go_ty, " = ", raw_doc]);
                    self.emit_guard(t);
                    self.destructure(pat, a.text(t), Some(gt));
                }
                None => self.destructure(pat, raw_doc, None),
            },
        }
    }

    pub(super) fn unbox_elem(&mut self, raw: &'a str, pty: Option<&GoType>) -> Document<'a> {
        let a = self.a;
        match pty {
            Some(gt) => {
                self.register_go_type(gt);
                gt.unbox_doc(a, a.text(raw))
            }
            None => a.text(raw),
        }
    }

    fn emit_unary_body_val(&mut self, cb: &UnaryCb<'_>, raw: &'a str) -> Code<'a> {
        let a = self.a;
        match cb {
            UnaryCb::Lambda(param, body) => {
                let pty = self.go_type_of(param.ty.as_deref());
                let elem = self.unbox_elem(raw, pty.as_ref());
                self.bind_loop_param_raw(param, elem, pty, Some((raw, body)));
                self.expr(body)
            }
            UnaryCb::Direct(d) => {
                self.reads(&d.module);
                if let Some(gt) = &d.ret {
                    self.register_go_type(gt);
                }
                let elem = self.unbox_elem(raw, d.param.as_ref());
                let c = Code::call(call(a, a.alloc_str(&d.func), [self.context(), elem]));
                self.to_value(Typed {
                    code: c,
                    ty: d.ret.clone(),
                })
            }
        }
    }

    fn emit_unary_body_bool(&mut self, cb: &UnaryCb<'_>, raw: &'a str) -> Document<'a> {
        let a = self.a;
        match cb {
            UnaryCb::Lambda(param, body) => {
                let pty = self.go_type_of(param.ty.as_deref());
                let elem = self.unbox_elem(raw, pty.as_ref());
                self.bind_loop_param_raw(param, elem, pty, Some((raw, body)));
                self.expr_bool(body).doc
            }
            UnaryCb::Direct(d) => {
                if d.module == "Option"
                    && matches!(d.param, Some(GoType::Opt(_)))
                    && self.input.own_module("Option").is_none()
                {
                    if d.func == "F_Option__is_some"
                        || d.func.starts_with("F_Option__is_some_x24_s_")
                    {
                        return call(a, "flickrt.IsSome", [a.text(raw)]);
                    }
                    if d.func == "F_Option__is_none"
                        || d.func.starts_with("F_Option__is_none_x24_s_")
                    {
                        return call(a, "flickrt.IsNone", [a.text(raw)]);
                    }
                }
                self.reads(&d.module);
                if let Some(gt) = &d.ret {
                    self.register_go_type(gt);
                }
                let elem = self.unbox_elem(raw, d.param.as_ref());
                let c = Code::call(call(a, a.alloc_str(&d.func), [self.context(), elem]));
                self.coerce(
                    Typed {
                        code: c,
                        ty: d.ret.clone(),
                    },
                    Some(&GoType::Scalar(Native::Bool)),
                )
                .doc
            }
        }
    }

    pub(super) fn in_loop_scope<T>(
        &mut self,
        t_raw: Option<&'a str>,
        f: impl FnOnce(&mut Self) -> T,
    ) -> (Vec<super::layout::StmtItem<'a>>, T) {
        let saved = (
            self.tail.take(),
            self.go_types.clone(),
            self.local_funcs.clone(),
            self.raw_origins.clone(),
        );
        let out = self.block(|g| {
            if let Some(raw) = t_raw {
                g.emit_guard(raw);
            }
            f(g)
        });
        (self.tail, self.go_types, self.local_funcs, self.raw_origins) = saved;
        out
    }

    fn try_loop_map(
        &mut self,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        if let Some(zipped) = self.try_loop_zip_map(args, piped) {
            return Some(zipped);
        }
        let (cb, xs) = self.eval_unary_list_args(args, piped)?;
        let a = self.a;
        let t_in = self.temp();
        let t_out = self.temp();
        let t_idx = self.temp();
        let t_raw = self.temp();
        self.emit(docvec![
            a,
            "var ",
            t_in,
            " []flickrt.Value = ",
            call(a, "flickrt.List", [xs.doc])
        ]);
        self.emit(docvec![
            a,
            "var ",
            t_out,
            " []flickrt.Value = make([]flickrt.Value, len(",
            t_in,
            "))"
        ]);
        self.emit_guard(t_out);
        let (mut stmts, mapped) =
            self.in_loop_scope(Some(t_raw), |g| g.emit_unary_body_val(&cb, t_raw));
        stmts.push(statement(a, docvec![a, t_out, "[", t_idx, "] = ", mapped.doc]).into());
        self.emit(docvec![
            a,
            "for ",
            t_idx,
            ", ",
            t_raw,
            " := range ",
            t_in,
            " ",
            block(a, stmts)
        ]);
        Some(Typed {
            code: call(a, "flickrt.Value", [a.text(t_out)]).into(),
            ty: None,
        })
    }

    fn try_loop_filter(
        &mut self,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let (cb, xs) = self.eval_unary_list_args(args, piped)?;
        let a = self.a;
        let t_in = self.temp();
        let t_out = self.temp();
        let t_raw = self.temp();
        self.emit(docvec![
            a,
            "var ",
            t_in,
            " []flickrt.Value = ",
            call(a, "flickrt.List", [xs.doc])
        ]);
        self.emit(docvec![
            a,
            "var ",
            t_out,
            " []flickrt.Value = []flickrt.Value{}"
        ]);
        self.emit_guard(t_out);
        let (mut stmts, cond) =
            self.in_loop_scope(Some(t_raw), |g| g.emit_unary_body_bool(&cb, t_raw));
        let push = statement(a, docvec![a, t_out, " = append(", t_out, ", ", t_raw, ")"]);
        stmts.push(statement(a, docvec![a, "if ", cond, " ", block(a, [push])]).into());
        self.emit(docvec![
            a,
            "for _, ",
            t_raw,
            " := range ",
            t_in,
            " ",
            block(a, stmts)
        ]);
        Some(Typed {
            code: call(a, "flickrt.Value", [a.text(t_out)]).into(),
            ty: None,
        })
    }

    fn try_loop_filter_map(
        &mut self,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let (cb_expr, xs_expr) = match (args, piped) {
            ([(c, _), (x, _)], None) => (*c, Some(*x)),
            ([(c, _)], Some(_)) => (*c, None),
            _ => return None,
        };
        let ExprKind::Lambda { params, body } = &cb_expr.kind else {
            return None;
        };
        if params.len() != 1
            || params[0].stage != Stage::Pure
            || !is_irrefutable_pat(&params[0].pat)
        {
            return None;
        }
        let is_id = matches!(
            (&params[0].pat, &body.kind),
            (Pat::Bind(v), ExprKind::Local(l)) if v == l
        );
        let repr = if is_id {
            None
        } else {
            Some(self.opt_repr_of(body.ty.as_deref())?)
        };
        let xs = match (xs_expr, piped) {
            (Some(ex), _) => self.expr(ex),
            (None, Some((v, _))) => self.to_value(v.clone()),
            (None, None) => unreachable!(),
        };
        let Some(repr) = repr else {
            return Some(self.emit_id_filter_map(xs));
        };
        let a = self.a;
        let opt_gt = GoType::Opt(repr.clone());
        self.register_go_type(&opt_gt);
        let t_in = self.temp();
        let t_out = self.temp();
        let t_raw = self.temp();
        let opt_var = self.temp();
        let opt_ty_name = self.go_type_name(Some(&opt_gt));
        self.emit(docvec![
            a,
            "var ",
            t_in,
            " []flickrt.Value = ",
            call(a, "flickrt.List", [xs.doc])
        ]);
        self.emit(docvec![
            a,
            "var ",
            t_out,
            " []flickrt.Value = []flickrt.Value{}"
        ]);
        self.emit_guard(t_out);
        let (mut stmts, (opt_code, boxed_payload)) = self.in_loop_scope(Some(t_raw), |g| {
            let pty = g.go_type_of(params[0].ty.as_deref());
            let elem = g.unbox_elem(t_raw, pty.as_ref());
            g.bind_loop_param_raw(&params[0], elem, pty, Some((t_raw, body)));
            let oc = g.expr_into(body, Some(&opt_gt));
            let payload = Typed {
                code: repr.unwrap_doc(a, a.text(opt_var)).into(),
                ty: repr.payload_go_type(),
            };
            (oc, g.to_value(payload))
        });
        stmts.push(
            statement(
                a,
                docvec![a, "var ", opt_var, " ", opt_ty_name, " = ", opt_code.doc],
            )
            .into(),
        );
        let push = statement(
            a,
            docvec![a, t_out, " = append(", t_out, ", ", boxed_payload.doc, ")"],
        );
        let check = repr.is_some_doc(a, a.text(opt_var));
        stmts.push(statement(a, docvec![a, "if ", check, " ", block(a, [push])]).into());
        self.emit(docvec![
            a,
            "for _, ",
            t_raw,
            " := range ",
            t_in,
            " ",
            block(a, stmts)
        ]);
        Some(Typed {
            code: call(a, "flickrt.Value", [a.text(t_out)]).into(),
            ty: None,
        })
    }

    fn try_loop_count_by(
        &mut self,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let (cb, xs) = self.eval_unary_list_args(args, piped)?;
        let a = self.a;
        let t_in = self.temp();
        let t_cnt = self.temp();
        let t_raw = self.temp();
        self.emit(docvec![
            a,
            "var ",
            t_in,
            " []flickrt.Value = ",
            call(a, "flickrt.List", [xs.doc])
        ]);
        self.emit(docvec![a, "var ", t_cnt, " int32 = int32(0)"]);
        self.emit_guard(t_cnt);
        let (mut stmts, cond) =
            self.in_loop_scope(Some(t_raw), |g| g.emit_unary_body_bool(&cb, t_raw));
        let inc = statement(a, docvec![a, t_cnt, "++"]);
        stmts.push(statement(a, docvec![a, "if ", cond, " ", block(a, [inc])]).into());
        self.emit(docvec![
            a,
            "for _, ",
            t_raw,
            " := range ",
            t_in,
            " ",
            block(a, stmts)
        ]);
        Some(Typed {
            code: self.code(t_cnt),
            ty: Some(GoType::Scalar(Native::Int)),
        })
    }

    fn try_loop_find(
        &mut self,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let (cb, xs) = self.eval_unary_list_args(args, piped)?;
        let a = self.a;
        let t_in = self.temp();
        let t_res = self.temp();
        let t_raw = self.temp();
        self.emit(docvec![
            a,
            "var ",
            t_in,
            " []flickrt.Value = ",
            call(a, "flickrt.List", [xs.doc])
        ]);
        self.emit(docvec![a, "var ", t_res, " flickrt.Value = flickrt.None"]);
        self.emit_guard(t_res);
        let (mut stmts, cond) =
            self.in_loop_scope(Some(t_raw), |g| g.emit_unary_body_bool(&cb, t_raw));
        let hit = [
            statement(a, docvec![a, t_res, " = flickrt.Some(", t_raw, ")"]),
            statement(a, "break"),
        ];
        stmts.push(statement(a, docvec![a, "if ", cond, " ", block(a, hit)]).into());
        self.emit(docvec![
            a,
            "for _, ",
            t_raw,
            " := range ",
            t_in,
            " ",
            block(a, stmts)
        ]);
        Some(Typed {
            code: self.code(t_res),
            ty: None,
        })
    }

    fn try_loop_any_all(
        &mut self,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
        is_any: bool,
    ) -> Option<Typed<'a>> {
        let (cb, xs) = self.eval_unary_list_args(args, piped)?;
        let a = self.a;
        let t_in = self.temp();
        let t_res = self.temp();
        let t_raw = self.temp();
        let init_lit = if is_any { "false" } else { "true" };
        let short_lit = if is_any { "true" } else { "false" };
        self.emit(docvec![
            a,
            "var ",
            t_in,
            " []flickrt.Value = ",
            call(a, "flickrt.List", [xs.doc])
        ]);
        self.emit(docvec![a, "var ", t_res, " bool = ", init_lit]);
        self.emit_guard(t_res);
        let (mut stmts, cond) =
            self.in_loop_scope(Some(t_raw), |g| g.emit_unary_body_bool(&cb, t_raw));
        let test = if is_any { cond } else { docvec![a, "!", cond] };
        let hit = [
            statement(a, docvec![a, t_res, " = ", short_lit]),
            statement(a, "break"),
        ];
        stmts.push(statement(a, docvec![a, "if ", test, " ", block(a, hit)]).into());
        self.emit(docvec![
            a,
            "for _, ",
            t_raw,
            " := range ",
            t_in,
            " ",
            block(a, stmts)
        ]);
        Some(Typed {
            code: self.code(t_res),
            ty: Some(GoType::Scalar(Native::Bool)),
        })
    }
}
