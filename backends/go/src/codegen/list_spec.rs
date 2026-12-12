//! Whole-program specialization lowerings for `"flick:rt"` list sorting,
//! list equality/comparison, and canonical `EqHash`/`HashSet`/`HashMap`
//! witnesses when comparator or `Hash` dictionary evidence is statically known.

use std::mem;

use flick_ir::{Expr, ExprKind, IrType, Lang, Lit, Param, Pat, Stage};
use flick_pretty::{Document, docvec};

use super::Gen;
use super::arith::Native;
use super::closures::returning;
use super::derive_ops::{TypedMethod, TypedTarget, matches_target, target_of_go_type};
use super::go_type::{GoType, Typed};
use super::layout::{Code, block, call, closure, statement};
use super::names;
use super::scalar_ops::ScalarMethod;

enum CmpSpec<'e> {
    Scalar(Native),
    Derived(TypedTarget),
    Direct {
        func: String,
        module: String,
        p0: Option<GoType>,
        p1: Option<GoType>,
    },
    Lambda(&'e [Param], &'e Expr),
}

enum EqSpec {
    Scalar(Native),
    Derived(TypedTarget),
    Direct {
        func: String,
        module: String,
        p0: Option<GoType>,
        p1: Option<GoType>,
    },
}

impl<'a> Gen<'a> {
    pub(super) fn rt_foreign_export(
        &self,
        module: &str,
        name: &str,
        expected_dicts: usize,
    ) -> Option<&'a str> {
        let (from, export) = self.foreign_module_export(module, name, expected_dicts)?;
        (from == "flick:rt").then_some(export)
    }

    /// Lowers saturated pure `"flick:rt"` / `"flick:Array"` list sorting,
    /// equality/comparison, and higher-order combinator loops with statically
    /// resolved callbacks into direct typed Go loops or closures.
    pub(super) fn try_specialized_rt_call(
        &mut self,
        head: &Expr,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
        e_ty: Option<&IrType>,
    ) -> Option<Typed<'a>> {
        let ExprKind::Global { module, name, .. } = &head.kind else {
            return None;
        };
        if matches!(module.as_str(), "Json" | "Codec" | "Http.ServerResponse") {
            return self.try_schema_json_call(module, name, args, piped, e_ty);
        }
        if !matches!(
            module.as_str(),
            "List" | "List.Core" | "List.Search" | "Instances" | "Std.Base" | "NonEmpty"
        ) {
            return None;
        }
        if args.iter().any(|(_, s)| *s != Stage::Pure)
            || piped.is_some_and(|(_, s)| *s != Stage::Pure)
        {
            return None;
        }
        let (from, export) = self.foreign_module_export(module, name, 0)?;
        match (from, export) {
            ("flick:rt", "listSortBy") => self.try_list_sort_less(args, piped),
            ("flick:rt", "listEquals") => self.try_list_equals_with(args, piped),
            ("flick:rt", "listCompare") => self.try_list_compare_with(args, piped),
            other => self.try_specialized_list_loop(other, args, piped, e_ty),
        }
    }

    fn first_param_go_type(&self, fn_ty: Option<&IrType>) -> Option<GoType> {
        let (params, _) = fn_ty?.fun_stages();
        let (p0, _) = params.first()?;
        self.go_type_of(Some(p0))
    }

    fn classify_ord_cmp<'e>(&self, cmp: &'e Expr) -> Option<CmpSpec<'e>> {
        if let Some(ScalarMethod::Compare(n)) = self.scalar_method_head(cmp) {
            return Some(CmpSpec::Scalar(n));
        }
        if let ExprKind::Method { dict, name, .. } = &cmp.kind
            && name == "compare"
            && let Some(gt) = self.first_param_go_type(cmp.ty.as_deref())
            && let Some(target) = target_of_go_type(&gt)
            && let Some(derived) = self.derived
            && matches_target(dict, Lang::Ord, &target, self.input.lang, derived)
        {
            return Some(CmpSpec::Derived(target));
        }
        if let ExprKind::Global { module, name, .. } = &cmp.kind
            && let Some(t) = self.direct_shape(module, name, 0)
            && t.params == 2
            && t.effects == 0
            && t.types.result() == Some(&GoType::Ordering)
        {
            return Some(CmpSpec::Direct {
                func: names::func(&t.module, &t.name),
                module: t.module,
                p0: t.types.param(0).cloned(),
                p1: t.types.param(1).cloned(),
            });
        }
        if let ExprKind::Lambda { params, body } = &cmp.kind
            && params.len() == 2
            && params.iter().all(|p| p.stage == Stage::Pure)
            && (self.go_type_of(body.ty.as_deref()) == Some(GoType::Ordering)
                || self.predict_go_type(body, &[]) == Some(GoType::Ordering))
        {
            return Some(CmpSpec::Lambda(params, body));
        }
        None
    }

    fn classify_eq_cmp(&self, eq_expr: &Expr) -> Option<EqSpec> {
        if let Some(ScalarMethod::Eq(n)) = self.scalar_method_head(eq_expr) {
            return Some(EqSpec::Scalar(n));
        }
        if let ExprKind::Method { dict, name, .. } = &eq_expr.kind
            && name == "eq"
            && let Some(gt) = self.first_param_go_type(eq_expr.ty.as_deref())
            && let Some(target) = target_of_go_type(&gt)
            && let Some(derived) = self.derived
            && matches_target(dict, Lang::Eq, &target, self.input.lang, derived)
        {
            return Some(EqSpec::Derived(target));
        }
        if let ExprKind::Global { module, name, .. } = &eq_expr.kind
            && let Some(t) = self.direct_shape(module, name, 0)
            && t.params == 2
            && t.effects == 0
            && t.types.result() == Some(&GoType::Scalar(Native::Bool))
        {
            return Some(EqSpec::Direct {
                func: names::func(&t.module, &t.name),
                module: t.module,
                p0: t.types.param(0).cloned(),
                p1: t.types.param(1).cloned(),
            });
        }
        None
    }

    fn try_list_sort_less(
        &mut self,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let (cmp_expr, xs_expr) = match (args, piped) {
            ([(c, _), (x, _)], None) => (*c, Some(*x)),
            ([(c, _)], Some(_)) => (*c, None),
            _ => return None,
        };
        let spec = self.classify_ord_cmp(cmp_expr)?;
        let xs = match (xs_expr, piped) {
            (Some(ex), _) => self.expr(ex),
            (None, Some((v, _))) => self.to_value(v.clone()),
            (None, None) => unreachable!(),
        };
        let less_fn = self.emit_less_closure(spec);
        Some(Typed {
            code: Code::call(call(self.a, "flickrt.ListSortLess", [xs.doc, less_fn])),
            ty: None,
        })
    }

    fn emit_less_closure(&mut self, spec: CmpSpec<'_>) -> Document<'a> {
        let a = self.a;
        let pa = self.temp();
        let pb = self.temp();
        let head = format!("func({pa}, {pb} flickrt.Value) bool");
        if let CmpSpec::Lambda(params, body) = spec {
            let stmts = self.inline_cmp_lambda_stmts(params, body, pa, pb);
            return docvec![a, a.alloc_str(&head), " ", block(a, stmts)];
        }
        let cond = match spec {
            CmpSpec::Scalar(
                n @ (Native::Float
                | Native::Float32
                | Native::String
                | Native::Bool
                | Native::BigInt),
            ) => {
                let lhs = n.unbox(a, a.text(pa));
                let rhs = n.unbox(a, a.text(pb));
                let c = call(a, docvec![a, "flickrt.Ord", n.name()], [lhs, rhs]);
                docvec![a, c, " < 0"]
            }
            CmpSpec::Scalar(n) => {
                let lhs = n.unbox(a, a.text(pa));
                let rhs = n.unbox(a, a.text(pb));
                docvec![a, lhs, " < ", rhs]
            }
            CmpSpec::Derived(TypedTarget::Ordering) => {
                let lhs = GoType::Ordering.unbox_doc(a, a.text(pa));
                let rhs = GoType::Ordering.unbox_doc(a, a.text(pb));
                docvec![a, lhs, " < ", rhs]
            }
            CmpSpec::Derived(target) => {
                let gt = target.to_go_type();
                self.register_go_type(&gt);
                let lhs = gt.unbox_doc(a, a.text(pa));
                let rhs = gt.unbox_doc(a, a.text(pb));
                let c = self.target_cmp_doc(&target, lhs, rhs);
                docvec![a, c, " < 0"]
            }
            CmpSpec::Direct {
                func,
                module,
                p0,
                p1,
            } => {
                let c =
                    self.direct_two_arg_call(&func, &module, p0.as_ref(), p1.as_ref(), (pa, pb));
                docvec![a, c, " < 0"]
            }
            CmpSpec::Lambda(..) => unreachable!(),
        };
        closure(a, head, returning(a, cond))
    }

    fn inline_cmp_lambda_stmts(
        &mut self,
        params: &[Param],
        body: &Expr,
        pa: &'a str,
        pb: &'a str,
    ) -> Vec<super::layout::StmtItem<'a>> {
        let a = self.a;
        let saved = (
            self.tail.take(),
            mem::replace(&mut self.generator, false),
            self.fiber.take(),
            self.returns.take(),
            self.go_types.clone(),
            self.local_funcs.clone(),
        );
        let (mut stmts, ord) = self.block(|g| {
            for (param, raw_arg) in params.iter().zip([pa, pb]) {
                let pty = g.go_type_of(param.ty.as_deref());
                match &param.pat {
                    Pat::Wild | Pat::Lit(Lit::Unit) => {}
                    Pat::Bind(name) => {
                        let doc = match &pty {
                            Some(gt) => gt.unbox_doc(a, a.text(raw_arg)),
                            None => a.text(raw_arg),
                        };
                        g.bind_typed(name, doc.into(), pty);
                    }
                    pat => match pty {
                        Some(gt) => {
                            g.register_go_type(&gt);
                            let t = g.temp();
                            let go_ty = g.go_type_name(Some(&gt));
                            let unboxed = gt.unbox_doc(a, a.text(raw_arg));
                            g.emit(docvec![a, "var ", t, " ", go_ty, " = ", unboxed]);
                            g.emit_guard(t);
                            g.destructure(pat, a.text(t), Some(gt));
                        }
                        None => g.destructure(pat, a.text(raw_arg), None),
                    },
                }
            }
            g.expr_into(body, Some(&GoType::Ordering))
        });
        (
            self.tail,
            self.generator,
            self.fiber,
            self.returns,
            self.go_types,
            self.local_funcs,
        ) = saved;
        stmts.push(statement(a, docvec![a, "return (", ord.doc, " < 0)"]).into());
        stmts
    }

    fn direct_two_arg_call(
        &mut self,
        func: &str,
        module: &str,
        p0: Option<&GoType>,
        p1: Option<&GoType>,
        (pa, pb): (&'a str, &'a str),
    ) -> Document<'a> {
        let a = self.a;
        self.reads(module);
        if let Some(gt) = p0 {
            self.register_go_type(gt);
        }
        if let Some(gt) = p1 {
            self.register_go_type(gt);
        }
        let lhs = match p0 {
            Some(gt) => gt.unbox_doc(a, a.text(pa)),
            None => a.text(pa),
        };
        let rhs = match p1 {
            Some(gt) => gt.unbox_doc(a, a.text(pb)),
            None => a.text(pb),
        };
        call(a, a.alloc_str(func), [self.context(), lhs, rhs])
    }

    fn try_list_equals_with(
        &mut self,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let (eq_expr, xs, ys) = match (args, piped) {
            ([(e, _), (x, _), (y, _)], None) => {
                let spec = self.classify_eq_cmp(e)?;
                let pair = self.ordered(&[*x, *y]);
                (spec, pair[0], pair[1])
            }
            ([(e, _), (x, _)], Some((yv, _))) => {
                let spec = self.classify_eq_cmp(e)?;
                let xv = self.expr(x);
                let y_code = self.to_value(yv.clone());
                (spec, xv, y_code)
            }
            _ => return None,
        };
        let a = self.a;
        let pa = self.temp();
        let pb = self.temp();
        let eq_doc = match eq_expr {
            EqSpec::Scalar(n) => {
                let lhs = Code::from(n.unbox(a, a.text(pa)));
                let rhs = Code::from(n.unbox(a, a.text(pb)));
                self.scalar_method_call(ScalarMethod::Eq(n), &[lhs, rhs])
                    .code
                    .doc
            }
            EqSpec::Derived(target) => {
                let gt = target.to_go_type();
                self.register_go_type(&gt);
                let lhs = Code::from(gt.unbox_doc(a, a.text(pa)));
                let rhs = Code::from(gt.unbox_doc(a, a.text(pb)));
                self.typed_method_call(&TypedMethod::Eq(target), &[lhs, rhs])
                    .code
                    .doc
            }
            EqSpec::Direct {
                func,
                module,
                p0,
                p1,
            } => self.direct_two_arg_call(&func, &module, p0.as_ref(), p1.as_ref(), (pa, pb)),
        };
        let eq_fn = closure(
            a,
            format!("func({pa}, {pb} flickrt.Value) bool"),
            returning(a, eq_doc),
        );
        Some(Typed {
            code: Code::call(call(a, "flickrt.ListEqualsWith", [xs.doc, ys.doc, eq_fn])),
            ty: Some(GoType::Scalar(Native::Bool)),
        })
    }

    fn try_list_compare_with(
        &mut self,
        args: &[(&Expr, Stage)],
        piped: Option<&(Typed<'a>, Stage)>,
    ) -> Option<Typed<'a>> {
        let (spec, xs, ys) = match (args, piped) {
            ([(c, _), (x, _), (y, _)], None) => {
                let s = self.classify_ord_cmp(c)?;
                if matches!(s, CmpSpec::Lambda(..)) {
                    return None;
                }
                let pair = self.ordered(&[*x, *y]);
                (s, pair[0], pair[1])
            }
            ([(c, _), (x, _)], Some((yv, _))) => {
                let s = self.classify_ord_cmp(c)?;
                if matches!(s, CmpSpec::Lambda(..)) {
                    return None;
                }
                let xv = self.expr(x);
                let y_code = self.to_value(yv.clone());
                (s, xv, y_code)
            }
            _ => return None,
        };
        let a = self.a;
        let pa = self.temp();
        let pb = self.temp();
        let cmp_doc = match spec {
            CmpSpec::Scalar(n) => {
                let lhs = n.unbox(a, a.text(pa));
                let rhs = n.unbox(a, a.text(pb));
                call(a, docvec![a, "flickrt.Ord", n.name()], [lhs, rhs])
            }
            CmpSpec::Derived(target) => {
                let gt = target.to_go_type();
                self.register_go_type(&gt);
                let lhs = gt.unbox_doc(a, a.text(pa));
                let rhs = gt.unbox_doc(a, a.text(pb));
                self.target_cmp_doc(&target, lhs, rhs)
            }
            CmpSpec::Direct {
                func,
                module,
                p0,
                p1,
            } => self.direct_two_arg_call(&func, &module, p0.as_ref(), p1.as_ref(), (pa, pb)),
            CmpSpec::Lambda(..) => unreachable!(),
        };
        let cmp_fn = closure(
            a,
            format!("func({pa}, {pb} flickrt.Value) int8"),
            returning(a, cmp_doc),
        );
        Some(Typed {
            code: Code::call(call(a, "flickrt.ListCompareWith", [xs.doc, ys.doc, cmp_fn])),
            ty: Some(GoType::Ordering),
        })
    }
}
