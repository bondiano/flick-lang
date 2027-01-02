//! Direct bounds-checked slice reads for `match List.get i xs with | Some x -> ... | None -> ...`
//! and the same match on `Local.Array.get_option a i` in specialized Go release
//! builds, avoiding `flickrt.Opt[T]` construction and element boxing.

use flick_ir::{Arm, Expr, ExprKind, Lang, Lit, Pat, Stage};
use flick_pretty::{Document, docvec};

use super::Gen;
use super::arith::Native;
use super::go_type::{GoType, Typed, Want};
use super::layout::{block, call, if_else, statement};
use super::list_loops::is_irrefutable_pat;

#[derive(Clone, Copy)]
struct DirectListGet<'e> {
    idx: &'e Expr,
    xs: &'e Expr,
    piped: bool,
}

/// A checked read whose two outcomes are the two arms of a match.
pub(super) struct DirectRead<'a> {
    /// Whether there is an element, in parentheses.
    pub(super) cond: Document<'a>,
    /// The element, where there is one.
    pub(super) read: Document<'a>,
    pub(super) elem_ty: Option<GoType>,
    /// What runs first where there is none.
    pub(super) absent: Option<Document<'a>>,
}

struct SomeArm<'e> {
    pat: &'e Pat,
    bt: &'e [(String, flick_ir::TypeRef)],
    body: &'e Expr,
}

struct SomeNoneArms<'e> {
    some_pat: &'e Pat,
    some_bt: &'e [(String, flick_ir::TypeRef)],
    some_body: &'e Expr,
    none_body: &'e Expr,
}

impl<'a> Gen<'a> {
    fn match_direct_list_get<'e>(&self, scrutinee: &'e Expr) -> Option<DirectListGet<'e>> {
        let ExprKind::App {
            func: inner,
            arg: xs,
            stage: Stage::Pure,
            arg_first: piped,
        } = &scrutinee.kind
        else {
            return None;
        };
        let ExprKind::App {
            func: head,
            arg: idx,
            stage: Stage::Pure,
            arg_first: false,
        } = &inner.kind
        else {
            return None;
        };
        let (module, name) = match &head.kind {
            ExprKind::Global { module, name, .. } => (module.as_str(), name.as_str()),
            ExprKind::Dicts(g, dicts) if dicts.is_empty() => match &g.kind {
                ExprKind::Global { module, name, .. } => (module.as_str(), name.as_str()),
                _ => return None,
            },
            _ => return None,
        };
        if self.builtin_list_foreign(module, name, 0) != Some(("flick:rt", "listGet")) {
            return None;
        }
        Some(DirectListGet {
            idx,
            xs,
            piped: *piped,
        })
    }

    fn extract_some_none_arms<'e>(&self, arms: &'e [Arm]) -> Option<SomeNoneArms<'e>> {
        let [a0, a1] = arms else {
            return None;
        };
        if a0.guard.is_some() || a1.guard.is_some() {
            return None;
        }
        let lang = self.input.lang;
        let as_some = |arm: &'e Arm| -> Option<SomeArm<'e>> {
            let Pat::Con(con, args) = &arm.pat else {
                return None;
            };
            let [inner] = args.as_slice() else {
                return None;
            };
            (lang.is(Lang::Some, &con.module, &con.name) && is_irrefutable_pat(inner)).then_some(
                SomeArm {
                    pat: inner,
                    bt: arm.binder_types.as_slice(),
                    body: &arm.body,
                },
            )
        };
        let is_none_or_wild = |arm: &Arm| match &arm.pat {
            Pat::Wild => true,
            Pat::Con(con, args) => args.is_empty() && lang.is(Lang::None, &con.module, &con.name),
            _ => false,
        };
        if let Some(some) = as_some(a0)
            && is_none_or_wild(a1)
        {
            return Some(SomeNoneArms {
                some_pat: some.pat,
                some_bt: some.bt,
                some_body: some.body,
                none_body: &a1.body,
            });
        }
        if is_none_or_wild(a0)
            && !matches!(a0.pat, Pat::Wild)
            && let Some(some) = as_some(a1)
        {
            return Some(SomeNoneArms {
                some_pat: some.pat,
                some_bt: some.bt,
                some_body: some.body,
                none_body: &a0.body,
            });
        }
        None
    }

    fn direct_read(&mut self, scrutinee: &Expr) -> Option<DirectRead<'a>> {
        if let Some(get) = self.match_direct_list_get(scrutinee) {
            return Some(self.eval_direct_list_get(get));
        }
        self.direct_array_read(scrutinee)
    }

    fn eval_direct_list_get(&mut self, get: DirectListGet<'_>) -> DirectRead<'a> {
        let a = self.a;
        let int_gt = GoType::Scalar(Native::Int);
        let list_want = self
            .predict_go_type(get.xs, &[])
            .or_else(|| self.go_type_of(get.xs.ty.as_deref()))
            .filter(|gt| matches!(gt, GoType::List(_)));
        if let Some(ref gt) = list_want {
            self.register_go_type(gt);
        }
        let (idx_t, xs_t) = if get.piped {
            let xs_c = self.expr_into(get.xs, list_want.as_ref());
            let xs_s = self.spill_typed(Typed {
                code: xs_c,
                ty: list_want.clone(),
            });
            let idx_c = self.expr_into(get.idx, Some(&int_gt));
            let idx_s = self.spill_typed(Typed {
                code: idx_c,
                ty: Some(int_gt),
            });
            (idx_s, xs_s)
        } else {
            let vals = self.ordered_into(
                &[get.idx, get.xs],
                &[Some(int_gt.clone()), list_want.clone()],
            );
            let idx_s = self.spill_typed(Typed {
                code: vals[0],
                ty: Some(int_gt),
            });
            let xs_s = self.spill_typed(Typed {
                code: vals[1],
                ty: list_want,
            });
            (idx_s, xs_s)
        };
        let (src_doc, elem_ty) = if let Some(GoType::List(elem)) = xs_t.ty {
            (xs_t.code.doc, Some(*elem))
        } else {
            let t_slice = self.temp();
            self.emit(docvec![
                a,
                "var ",
                t_slice,
                " []flickrt.Value = ",
                call(a, "flickrt.List", [xs_t.code.doc])
            ]);
            (a.text(t_slice), None)
        };
        let idx_doc = idx_t.code.doc;
        DirectRead {
            cond: docvec![
                a,
                "(",
                idx_doc,
                " >= int32(0) && int(",
                idx_doc,
                ") < len(",
                src_doc,
                "))"
            ],
            read: docvec![a, src_doc, "[", idx_doc, "]"],
            elem_ty,
            absent: None,
        }
    }

    fn emit_absent(&mut self, absent: Option<Document<'a>>) {
        if let Some(absent) = absent {
            self.emit(absent);
        }
    }

    fn bind_direct_get_pat(
        &mut self,
        pat: &Pat,
        bt: &[(String, flick_ir::TypeRef)],
        read: Document<'a>,
        elem_ty: Option<GoType>,
    ) {
        match pat {
            Pat::Wild | Pat::Lit(Lit::Unit) => {}
            Pat::Bind(name) => {
                self.bind_typed(name, read.into(), elem_ty);
            }
            _ => {
                let t = self.temp();
                let go_ty = self.go_type_name(elem_ty.as_ref());
                self.emit(docvec![self.a, "var ", t, " ", go_ty, " = ", read]);
                self.emit_guard(t);
                self.destructure_with_types(pat, self.a.text(t), elem_ty, bt);
            }
        }
    }

    pub(super) fn try_match_direct_list_get_discard(
        &mut self,
        scrutinee: &Expr,
        arms: &[Arm],
    ) -> bool {
        let Some(sn) = self.extract_some_none_arms(arms) else {
            return false;
        };
        let Some(get) = self.direct_read(scrutinee) else {
            return false;
        };
        let a = self.a;
        let saved_funcs = self.local_funcs.clone();
        let (then_stmts, ()) = self.block(|g| {
            g.bind_direct_get_pat(sn.some_pat, sn.some_bt, get.read, get.elem_ty);
            g.discard(sn.some_body);
        });
        self.local_funcs = saved_funcs.clone();
        let (other_stmts, ()) = self.block(|g| {
            g.emit_absent(get.absent);
            g.discard(sn.none_body);
        });
        self.local_funcs = saved_funcs;
        match (then_stmts.is_empty(), other_stmts.is_empty()) {
            (true, true) => {}
            (false, true) => self.emit(docvec![a, "if ", get.cond, " ", block(a, then_stmts)]),
            (true, false) => self.emit(docvec![a, "if !", get.cond, " ", block(a, other_stmts)]),
            (false, false) => self.emit(if_else(a, get.cond, then_stmts, other_stmts)),
        }
        true
    }

    pub(super) fn try_match_direct_list_get_expr(
        &mut self,
        e: &Expr,
        scrutinee: &Expr,
        arms: &[Arm],
        want: Want<'_>,
    ) -> Option<Typed<'a>> {
        let sn = self.extract_some_none_arms(arms)?;
        let get = self.direct_read(scrutinee)?;
        let a = self.a;
        let r_ty = match want {
            Want::Exact(gt) => Some(gt.clone()),
            Want::Value => match self.go_type_of(e.ty.as_deref()) {
                Some(gt @ (GoType::Scalar(_) | GoType::Record(_))) => Some(gt),
                _ => None,
            },
            Want::Any => self.go_type_of(e.ty.as_deref()),
        };
        if let Some(gt) = &r_ty {
            self.register_go_type(gt);
        }
        let r = self.temp();
        let go_ty = self.go_type_name(r_ty.as_ref());
        self.emit(docvec![a, "var ", r, " ", go_ty]);
        self.emit_guard(r);
        let saved_funcs = self.local_funcs.clone();
        let (mut then_stmts, tv) = self.block(|g| {
            g.bind_direct_get_pat(sn.some_pat, sn.some_bt, get.read, get.elem_ty);
            g.expr_into(sn.some_body, r_ty.as_ref())
        });
        then_stmts.push(statement(a, docvec![a, r, " = ", tv.doc]).into());
        self.local_funcs = saved_funcs.clone();
        let (mut other_stmts, fv) = self.block(|g| {
            g.emit_absent(get.absent);
            g.expr_into(sn.none_body, r_ty.as_ref())
        });
        other_stmts.push(statement(a, docvec![a, r, " = ", fv.doc]).into());
        self.local_funcs = saved_funcs;
        self.emit(if_else(a, get.cond, then_stmts, other_stmts));
        Some(Typed {
            code: self.code(r),
            ty: r_ty,
        })
    }

    pub(super) fn try_match_direct_list_get_tail(
        &mut self,
        scrutinee: &Expr,
        arms: &[Arm],
    ) -> bool {
        let Some(sn) = self.extract_some_none_arms(arms) else {
            return false;
        };
        let Some(get) = self.direct_read(scrutinee) else {
            return false;
        };
        let a = self.a;
        let saved_funcs = self.local_funcs.clone();
        let (then_stmts, ()) = self.block(|g| {
            g.bind_direct_get_pat(sn.some_pat, sn.some_bt, get.read, get.elem_ty);
            g.tail_expr(sn.some_body);
        });
        self.local_funcs = saved_funcs.clone();
        let (other_stmts, ()) = self.block(|g| {
            g.emit_absent(get.absent);
            g.tail_expr(sn.none_body);
        });
        self.local_funcs = saved_funcs;
        self.emit(if_else(a, get.cond, then_stmts, other_stmts));
        true
    }

    pub(super) fn try_special_match_expr(
        &mut self,
        e: &Expr,
        scrutinee: &Expr,
        arms: &[Arm],
        want: Want<'_>,
    ) -> Option<Typed<'a>> {
        if !self.optimize_body() {
            return None;
        }
        self.try_schema_json_match(e, scrutinee, arms, want)
            .or_else(|| self.try_match_direct_list_get_expr(e, scrutinee, arms, want))
    }

    pub(super) fn try_special_match_tail(&mut self, scrutinee: &Expr, arms: &[Arm]) -> bool {
        self.optimize_body()
            && (self.try_schema_json_match_tail(scrutinee, arms)
                || self.try_match_direct_list_get_tail(scrutinee, arms))
    }
}
