//! Specialized direct `List.fold_left` loop and typed `List T` structural
//! equality (`==` / `!=`) lowerings in `Profile::Release` (`#1049`).

use flick_ir::{BinOp, Expr, ExprKind, IrType, Lang, Param, Pat, Stage, Stmt};
use flick_pretty::docvec;

use super::Gen;
use super::arith::Native;
use super::closures::returning;
use super::go_type::{GoType, Typed, unfold_head};
use super::layout::{Code, block, call, closure, statement};
use super::list_loops::is_irrefutable_pat;
use super::names;
use super::scalar_ops::ScalarMethod;

fn pat_binds(pat: &Pat, target: &str) -> bool {
    let mut bs = Vec::new();
    pat.binders(&mut bs);
    bs.contains(&target)
}

pub(super) fn expr_binds_name(e: &Expr, target: &str) -> bool {
    let bound = match &e.kind {
        ExprKind::Lambda { params, .. } => params.iter().any(|p| pat_binds(&p.pat, target)),
        ExprKind::Match(_, arms) => arms.iter().any(|a| pat_binds(&a.pat, target)),
        ExprKind::Each { pat, .. } => pat_binds(pat, target),
        ExprKind::Handle(h) => h.errors.iter().any(|a| pat_binds(&a.pat, target)),
        ExprKind::Block(stmts, _) => stmts.iter().any(|s| match s {
            Stmt::Let { pat, .. } => pat_binds(pat, target),
            Stmt::Var { name, .. } | Stmt::Assign(name, _) | Stmt::Fun { name, .. } => {
                name == target
            }
            Stmt::Expr(_) => false,
        }),
        _ => false,
    };
    if bound {
        return true;
    }
    let mut found = false;
    e.each_child(&mut |c| found |= expr_binds_name(c, target));
    found
}

struct DirectBinary {
    module: String,
    func: String,
    p0: Option<GoType>,
    p1: Option<GoType>,
    ret: Option<GoType>,
}

enum BinaryCb<'e> {
    Lambda(&'e Param, &'e Param, &'e Expr),
    Direct(Box<DirectBinary>),
}

impl<'a> Gen<'a> {
    fn classify_binary_cb<'e>(&self, cb: &'e Expr) -> Option<BinaryCb<'e>> {
        match &cb.kind {
            ExprKind::Lambda { params, body }
                if params.len() == 2
                    && params[0].stage == Stage::Pure
                    && params[1].stage == Stage::Pure
                    && is_irrefutable_pat(&params[0].pat)
                    && is_irrefutable_pat(&params[1].pat) =>
            {
                Some(BinaryCb::Lambda(&params[0], &params[1], body))
            }
            ExprKind::Global { module, name, .. } => {
                let t = self.direct_shape(module, name, 0)?;
                if t.params != 2 || t.effects != 0 {
                    return None;
                }
                Some(BinaryCb::Direct(Box::new(DirectBinary {
                    func: names::func(&t.module, &t.name),
                    module: t.module,
                    p0: t.types.param(0).cloned(),
                    p1: t.types.param(1).cloned(),
                    ret: t.types.result().cloned(),
                })))
            }
            _ => None,
        }
    }

    pub(super) fn try_loop_fold(
        &mut self,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
        e_ty: Option<&IrType>,
    ) -> Option<Typed<'a>> {
        let (cb_expr, init_expr, xs_expr) = match (args, piped) {
            ([(c, _), (init, _), (xs, _)], None) => (*c, *init, Some(*xs)),
            ([(c, _), (init, _)], Some(_)) => (*c, *init, None),
            _ => return None,
        };
        let cb = self.classify_binary_cb(cb_expr)?;
        let res_ty = self.go_type_of(e_ty);
        let acc_ty = match &cb {
            BinaryCb::Lambda(p0, _, _) => {
                let p0_ty = self.go_type_of(p0.ty.as_deref());
                if res_ty == p0_ty { res_ty } else { None }
            }
            BinaryCb::Direct(d) => {
                if res_ty == d.p0 && res_ty == d.ret {
                    res_ty
                } else {
                    None
                }
            }
        };
        if let Some(gt) = &acc_ty {
            self.register_go_type(gt);
        }
        let (init_code, xs_code) = match (xs_expr, piped) {
            (Some(xs_e), _) => {
                let pair = self.ordered_into_spilled(&[init_expr, xs_e], &[acc_ty.clone(), None]);
                (pair[0], pair[1])
            }
            (None, Some((xs_v, _))) => {
                let ic = self.expr_into(init_expr, acc_ty.as_ref());
                (ic, self.to_value(xs_v.clone()))
            }
            (None, None) => unreachable!(),
        };
        let a = self.a;
        let t_in = self.temp();
        let t_acc = self.temp();
        let t_raw = self.temp();
        let acc_ty_name = self.go_type_name(acc_ty.as_ref());
        self.emit(docvec![
            a,
            "var ",
            t_in,
            " []flickrt.Value = ",
            call(a, "flickrt.List", [xs_code.doc])
        ]);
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
        let (mut stmts, next_acc) = self.in_loop_scope(Some(t_raw), |g| {
            g.emit_fold_step(&cb, t_acc, t_raw, acc_ty.as_ref())
        });
        stmts.push(statement(a, docvec![a, t_acc, " = ", next_acc.doc]).into());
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
            code: self.code(t_acc),
            ty: acc_ty,
        })
    }

    pub(super) fn emit_id_filter_map(&mut self, xs: Code<'a>) -> Typed<'a> {
        let a = self.a;
        let (t_in, t_out, t_raw) = (self.temp(), self.temp(), self.temp());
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
            " []flickrt.Value = make([]flickrt.Value, 0, len(",
            t_in,
            "))"
        ]);
        self.emit_guard(t_out);
        let push = statement(
            a,
            docvec![
                a,
                t_out,
                " = append(",
                t_out,
                ", ",
                call(a, "flickrt.UnwrapSome", [a.text(t_raw)]),
                ")"
            ],
        );
        let check = call(a, "flickrt.IsSome", [a.text(t_raw)]);
        let stmts = [statement(
            a,
            docvec![a, "if ", check, " ", block(a, [push])],
        )];
        self.emit(docvec![
            a,
            "for _, ",
            t_raw,
            " := range ",
            t_in,
            " ",
            block(a, stmts)
        ]);
        Typed {
            code: call(a, "flickrt.Value", [a.text(t_out)]).into(),
            ty: None,
        }
    }

    fn match_zip_map<'e>(
        &self,
        args: &[(&'e Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<(Param, Param, &'e Expr, &'e Expr, &'e Expr)> {
        let ([(cb_expr, Stage::Pure), (xs_expr, Stage::Pure)], None) = (args, piped) else {
            return None;
        };
        let ExprKind::Lambda { params, body } = &cb_expr.kind else {
            return None;
        };
        if params.len() != 1 || params[0].stage != Stage::Pure {
            return None;
        }
        let Pat::Tuple(pats) = &params[0].pat else {
            return None;
        };
        if pats.len() != 2 || !is_irrefutable_pat(&pats[0]) || !is_irrefutable_pat(&pats[1]) {
            return None;
        }
        let unfolded = unfold_head(self.decls?, params[0].ty.as_deref()?).ok()?;
        let IrType::Tuple(item_tys) = &*unfolded else {
            return None;
        };
        if item_tys.len() != 2 {
            return None;
        }
        let (zhead, zargs) = xs_expr.spine();
        let [(as_expr, Stage::Pure), (bs_expr, Stage::Pure)] = zargs.as_slice() else {
            return None;
        };
        let ExprKind::Global { module, name, .. } = &zhead.kind else {
            return None;
        };
        if self.foreign_module_export(module, name, 0) != Some(("flick:rt", "listZip")) {
            return None;
        }
        let mk = |pat: &Pat, ty: &flick_ir::TypeRef| Param {
            pat: pat.clone(),
            stage: Stage::Pure,
            ty: Some(ty.clone()),
            binder_types: Vec::new(),
        };
        Some((
            mk(&pats[0], &item_tys[0]),
            mk(&pats[1], &item_tys[1]),
            body,
            *as_expr,
            *bs_expr,
        ))
    }

    pub(super) fn try_loop_zip_map(
        &mut self,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let (p_a, p_b, body, as_expr, bs_expr) = self.match_zip_map(args, piped)?;
        let pty_a = self.go_type_of(p_a.ty.as_deref());
        let pty_b = self.go_type_of(p_b.ty.as_deref());
        let pair = self.ordered(&[as_expr, bs_expr]);
        let a = self.a;
        let (xs_slice, ys_slice, t_len, t_out, t_idx) = (
            self.temp(),
            self.temp(),
            self.temp(),
            self.temp(),
            self.temp(),
        );
        let (raw_left, raw_right) = (self.temp(), self.temp());
        self.emit(docvec![
            a,
            "var ",
            xs_slice,
            " []flickrt.Value = ",
            call(a, "flickrt.List", [pair[0].doc])
        ]);
        self.emit(docvec![
            a,
            "var ",
            ys_slice,
            " []flickrt.Value = ",
            call(a, "flickrt.List", [pair[1].doc])
        ]);
        self.emit(docvec![
            a,
            "var ",
            t_len,
            " int = min(len(",
            xs_slice,
            "), len(",
            ys_slice,
            "))"
        ]);
        self.emit(docvec![
            a,
            "var ",
            t_out,
            " []flickrt.Value = make([]flickrt.Value, ",
            t_len,
            ")"
        ]);
        self.emit_guard(t_out);
        let (mut stmts, mapped) = self.in_loop_scope(None, |g| {
            g.emit(docvec![
                a,
                "var ",
                raw_left,
                " flickrt.Value = ",
                xs_slice,
                "[",
                t_idx,
                "]"
            ]);
            g.emit_guard(raw_left);
            g.emit(docvec![
                a,
                "var ",
                raw_right,
                " flickrt.Value = ",
                ys_slice,
                "[",
                t_idx,
                "]"
            ]);
            g.emit_guard(raw_right);
            let elem_left = g.unbox_elem(raw_left, pty_a.as_ref());
            let elem_right = g.unbox_elem(raw_right, pty_b.as_ref());
            g.bind_loop_param_raw(&p_a, elem_left, pty_a, Some((raw_left, body)));
            g.bind_loop_param_raw(&p_b, elem_right, pty_b, Some((raw_right, body)));
            g.expr(body)
        });
        stmts.push(statement(a, docvec![a, t_out, "[", t_idx, "] = ", mapped.doc]).into());
        self.emit(docvec![
            a,
            "for ",
            t_idx,
            " := 0; ",
            t_idx,
            " < ",
            t_len,
            "; ",
            t_idx,
            "++ ",
            block(a, stmts)
        ]);
        Some(Typed {
            code: call(a, "flickrt.Value", [a.text(t_out)]).into(),
            ty: None,
        })
    }

    fn emit_fold_step(
        &mut self,
        cb: &BinaryCb<'_>,
        t_acc: &'a str,
        t_raw: &'a str,
        acc_ty: Option<&GoType>,
    ) -> Code<'a> {
        let a = self.a;
        match cb {
            BinaryCb::Lambda(p0, p1, body) => {
                let p1_ty = self.go_type_of(p1.ty.as_deref());
                let elem = self.unbox_elem(t_raw, p1_ty.as_ref());
                self.bind_loop_param(p0, a.text(t_acc), acc_ty.cloned());
                self.bind_loop_param(p1, elem, p1_ty);
                self.expr_into(body, acc_ty)
            }
            BinaryCb::Direct(d) => {
                self.reads(&d.module);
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
                let elem = self.unbox_elem(t_raw, d.p1.as_ref());
                let c = Code::call(call(
                    a,
                    a.alloc_str(&d.func),
                    [self.context(), a0.doc, elem],
                ));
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

    pub(super) fn try_specialized_list_eq(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
    ) -> Option<Typed<'a>> {
        let elem_gt = self
            .list_elem_go_type(lhs.ty.as_deref())
            .filter(|gt| self.list_elem_go_type(rhs.ty.as_deref()).as_ref() == Some(gt))?;
        self.register_go_type(&elem_gt);
        let go = self.ordered(&[lhs, rhs]);
        let a = self.a;
        let pa = self.temp();
        let pb = self.temp();
        let ul = elem_gt.unbox_doc(a, a.text(pa));
        let ur = elem_gt.unbox_doc(a, a.text(pb));
        let eq_doc = match &elem_gt {
            GoType::Scalar(n) => {
                self.scalar_method_call(ScalarMethod::Eq(*n), &[ul.into(), ur.into()])
                    .code
                    .doc
            }
            GoType::Ordering => docvec![a, "(", ul, " == ", ur, ")"],
            GoType::Opt(r) => {
                r.visit_go_types(&mut |gt| self.register_go_type(gt));
                r.eq_doc(a, ul, ur)
            }
            GoType::Record(s) => {
                self.register_shape(s);
                s.eq_doc(a, ul, ur)
            }
            GoType::Adt(s) => {
                self.register_adt(s);
                s.eq_doc(a, ul, ur)
            }
            GoType::Tuple(t) => {
                self.register_tuple(t);
                t.eq_doc(a, ul, ur)
            }
            GoType::List(inner) => super::list_typed::list_eq_doc(self, ul, ur, inner).doc,
            GoType::Fun(_) => unreachable!("functions are not specialized list elements"),
        };
        let eq_fn = closure(
            a,
            format!("func({pa}, {pb} flickrt.Value) bool"),
            returning(a, eq_doc),
        );
        let fn_name = if op == BinOp::NotEq {
            "!flickrt.ListEqualsWith"
        } else {
            "flickrt.ListEqualsWith"
        };
        Some(Typed {
            code: Code::call(call(a, fn_name, [go[0].doc, go[1].doc, eq_fn])),
            ty: Some(GoType::Scalar(Native::Bool)),
        })
    }

    pub(super) fn list_elem_go_type(&self, ty: Option<&IrType>) -> Option<GoType> {
        let decls = self.decls?;
        let unfolded = unfold_head(decls, ty?).ok()?;
        let IrType::Named { module, name, args } = &*unfolded else {
            return None;
        };
        if !self.input.lang.is(Lang::List, module, name) || args.len() != 1 {
            return None;
        }
        GoType::of(self.input.lang, decls, Some(&args[0]))
    }
}
