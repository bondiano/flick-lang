//! Direct lowering of built-in `Option` helpers (`is_some`, `is_none`,
//! `with_default`, `or_else`) over concrete allocation-free `OptRepr` layouts,
//! plus constructor target helpers shared with `call.rs`.

use flick_ir::{Arm, Constructor, Expr, ExprKind, IrType, ItemKind, Lit, Pat, Stage};

use super::adt::AdtShape;
use super::arith::Native;
use super::closures::{Call, callee};
use super::go_type::{GoType, OptCon, OptRepr, Typed, Want};
use super::layout::{Code, call};
use super::shape::Types;
use super::{Gen, Shape, names, own};

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum OptBuiltin {
    IsSome(OptRepr),
    IsNone(OptRepr),
    WithDefault(OptRepr),
    OrElse(OptRepr),
}

impl OptBuiltin {
    pub(super) fn arity(&self) -> usize {
        match self {
            OptBuiltin::IsSome(_) | OptBuiltin::IsNone(_) => 1,
            OptBuiltin::WithDefault(_) | OptBuiltin::OrElse(_) => 2,
        }
    }

    pub(super) fn arg_want(&self, index: usize) -> Option<GoType> {
        match self {
            OptBuiltin::IsSome(r) | OptBuiltin::IsNone(r) => {
                (index == 0).then(|| GoType::Opt(r.clone()))
            }
            OptBuiltin::WithDefault(r) => match index {
                0 => r.payload_go_type(),
                1 => Some(GoType::Opt(r.clone())),
                _ => None,
            },
            OptBuiltin::OrElse(r) => (index < 2).then(|| GoType::Opt(r.clone())),
        }
    }

    pub(super) fn result_ty(&self) -> Option<GoType> {
        match self {
            OptBuiltin::IsSome(_) | OptBuiltin::IsNone(_) => Some(GoType::Scalar(Native::Bool)),
            OptBuiltin::WithDefault(r) => r.payload_go_type(),
            OptBuiltin::OrElse(r) => Some(GoType::Opt(r.clone())),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum OptShape {
    IsSome,
    IsNone,
    WithDefault,
    OrElse,
}

impl<'a> Gen<'a> {
    fn classify_opt_arms<'b>(&self, arms: &'b [Arm]) -> Option<(&'b Arm, &'b Arm)> {
        if arms.len() != 2 || arms.iter().any(|a| a.guard.is_some()) {
            return None;
        }
        let con_of = |pat: &Pat| match pat {
            Pat::Con(c, fields) => self.opt_con(c).map(|oc| (oc, fields.len())),
            _ => None,
        };
        match (con_of(&arms[0].pat)?, con_of(&arms[1].pat)?) {
            ((OptCon::None, 0), (OptCon::Some, 1)) => Some((&arms[0], &arms[1])),
            ((OptCon::Some, 1), (OptCon::None, 0)) => Some((&arms[1], &arms[0])),
            _ => None,
        }
    }

    fn builtin_opt_shape(&self, module: &str, name: &str, depth: usize) -> Option<OptShape> {
        if depth > 2 || self.input.own_module(module).is_some() {
            return None;
        }
        let m = self.input.builtins.iter().find(|m| m.name == module)?;
        let body = m.items.iter().find_map(|item| match &item.kind {
            ItemKind::Value {
                name: n,
                dicts,
                body,
                ..
            } if n == name && dicts.is_empty() => Some(body),
            _ => None,
        })?;
        let ExprKind::Lambda { params, body } = &body.kind else {
            return None;
        };
        if params.iter().any(|p| p.stage != Stage::Pure) {
            return None;
        }
        match params.as_slice() {
            [p0] => {
                let Pat::Bind(v) = &p0.pat else {
                    return None;
                };
                if let ExprKind::Not(inner) = &body.kind
                    && let ExprKind::App {
                        func,
                        arg,
                        stage: Stage::Pure,
                        arg_first: false,
                    } = &inner.kind
                    && matches!(&arg.kind, ExprKind::Local(l) if l == v)
                    && let ExprKind::Global {
                        module: m2,
                        name: n2,
                        ..
                    } = &func.kind
                    && self.builtin_opt_shape(m2, n2, depth + 1) == Some(OptShape::IsSome)
                {
                    return Some(OptShape::IsNone);
                }
                let ExprKind::Match(scrut, arms) = &body.kind else {
                    return None;
                };
                if !matches!(&scrut.kind, ExprKind::Local(l) if l == v) {
                    return None;
                }
                let (none_arm, some_arm) = self.classify_opt_arms(arms)?;
                let Pat::Con(_, fields) = &some_arm.pat else {
                    return None;
                };
                if !matches!(fields.as_slice(), [Pat::Wild | Pat::Bind(_)]) {
                    return None;
                }
                match (&none_arm.body.kind, &some_arm.body.kind) {
                    (ExprKind::Lit(Lit::Bool(false)), ExprKind::Lit(Lit::Bool(true))) => {
                        Some(OptShape::IsSome)
                    }
                    (ExprKind::Lit(Lit::Bool(true)), ExprKind::Lit(Lit::Bool(false))) => {
                        Some(OptShape::IsNone)
                    }
                    _ => None,
                }
            }
            [p0, p1] => {
                let (Pat::Bind(fb_name), Pat::Bind(v_name)) = (&p0.pat, &p1.pat) else {
                    return None;
                };
                let ExprKind::Match(scrut, arms) = &body.kind else {
                    return None;
                };
                if !matches!(&scrut.kind, ExprKind::Local(l) if l == v_name) {
                    return None;
                }
                let (none_arm, some_arm) = self.classify_opt_arms(arms)?;
                if !matches!(&none_arm.body.kind, ExprKind::Local(l) if l == fb_name) {
                    return None;
                }
                let Pat::Con(_, fields) = &some_arm.pat else {
                    return None;
                };
                match (fields.as_slice(), &some_arm.body.kind) {
                    ([Pat::Bind(x)], ExprKind::Local(y)) if x == y => Some(OptShape::WithDefault),
                    ([Pat::Wild | Pat::Bind(_)], ExprKind::Local(y)) if y == v_name => {
                        Some(OptShape::OrElse)
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// Recognizes a saturated call to a built-in `Option` helper over a concrete
    /// `OptRepr` operand (`opt_arg_at(arity - 1)`).
    pub(super) fn opt_builtin_head<'e>(
        &self,
        head: &Expr,
        total_args: usize,
        opt_arg_at: impl FnOnce(usize) -> Option<&'e Expr>,
    ) -> Option<OptBuiltin> {
        let ExprKind::Global { module, name, .. } = &head.kind else {
            return None;
        };
        let shape = self.builtin_opt_shape(module, name, 0)?;
        let arity = match shape {
            OptShape::IsSome | OptShape::IsNone => 1,
            OptShape::WithDefault | OptShape::OrElse => 2,
        };
        if total_args < arity {
            return None;
        }
        let opt_expr = opt_arg_at(arity - 1)?;
        let repr = self.opt_repr_of(opt_expr.ty.as_deref())?;
        Some(match shape {
            OptShape::IsSome => OptBuiltin::IsSome(repr),
            OptShape::IsNone => OptBuiltin::IsNone(repr),
            OptShape::WithDefault => OptBuiltin::WithDefault(repr),
            OptShape::OrElse => OptBuiltin::OrElse(repr),
        })
    }

    pub(super) fn opt_builtin_call(&self, ob: &OptBuiltin, all: &[Code<'a>]) -> Typed<'a> {
        let a = self.a;
        let helper = match ob {
            OptBuiltin::IsSome(OptRepr::BoolSentinel) => "flickrt.IsSomeOptBool",
            OptBuiltin::IsSome(OptRepr::RefSentinel) => "flickrt.IsSomeOptRef",
            OptBuiltin::IsSome(OptRepr::Flag(_)) => "flickrt.IsSomeOpt",
            OptBuiltin::IsNone(OptRepr::BoolSentinel) => "flickrt.IsNoneOptBool",
            OptBuiltin::IsNone(OptRepr::RefSentinel) => "flickrt.IsNoneOptRef",
            OptBuiltin::IsNone(OptRepr::Flag(_)) => "flickrt.IsNoneOpt",
            OptBuiltin::WithDefault(OptRepr::BoolSentinel) => "flickrt.WithDefaultOptBool",
            OptBuiltin::WithDefault(OptRepr::RefSentinel) => "flickrt.WithDefaultOptRef",
            OptBuiltin::WithDefault(OptRepr::Flag(_)) => "flickrt.WithDefaultOpt",
            OptBuiltin::OrElse(OptRepr::BoolSentinel) => "flickrt.OrElseOptBool",
            OptBuiltin::OrElse(OptRepr::RefSentinel) => "flickrt.OrElseOptRef",
            OptBuiltin::OrElse(OptRepr::Flag(_)) => "flickrt.OrElseOpt",
        };
        let args = all.iter().take(ob.arity()).map(|c| c.doc);
        Typed {
            code: Code::call(call(a, helper, args)),
            ty: ob.result_ty(),
        }
    }
}

pub(super) struct ResolvedCon<'a> {
    pub(super) make: Call<'a>,
    pub(super) adt_con: Option<(AdtShape, usize)>,
    pub(super) typed_con: Option<(&'a str, Vec<Option<GoType>>)>,
}

impl<'a> Gen<'a> {
    pub(super) fn resolve_con_target(
        &mut self,
        c: &Constructor,
        total_args: usize,
        e_ty: Option<&IrType>,
        want: Want<'_>,
    ) -> ResolvedCon<'a> {
        if c.arity == total_args
            && let Some((shape, vi)) = self.adt_con_target(c, e_ty, want)
        {
            return ResolvedCon {
                make: Box::new(|_, _: &[Code<'a>]| unreachable!("full by-value ADT constructor")),
                adt_con: Some((shape, vi)),
                typed_con: None,
            };
        }
        let a = self.a;
        let typed_con = match self.own_type(c) {
            Some((ty, own::Held::Fields(slots))) if slots.iter().any(Option::is_some) => Some((
                a.alloc_str(&own::make(&ty)),
                slots.into_iter().map(|s| s.map(GoType::Scalar)).collect(),
            )),
            Some((ty, own::Held::Record(shape))) => Some((
                a.alloc_str(&own::make(&ty)),
                vec![Some(GoType::Record(shape))],
            )),
            _ => None,
        };
        ResolvedCon {
            make: self.construct(c, Vec::new()),
            adt_con: None,
            typed_con,
        }
    }

    pub(super) fn direct_shape(
        &self,
        module: &str,
        name: &str,
        dicts: usize,
    ) -> Option<(usize, u64, Types)> {
        let shape = self.shape_of(module, name);
        let effectful = shape.effectful();
        match shape {
            Shape::Func {
                dicts: n,
                params,
                effects,
                types,
            } if n == dicts && params > 0 && (self.fiber.is_some() || !effectful) => {
                Some((params, effects, types))
            }
            _ => None,
        }
    }

    pub(super) fn direct(
        &mut self,
        module: &str,
        name: &str,
        dicts: Vec<Code<'a>>,
    ) -> (Call<'a>, Vec<Code<'a>>, usize, u64) {
        self.reads(module);
        if let Some((params, effects, types)) = self.direct_shape(module, name, dicts.len()) {
            self.register_types(&types);
            let f = names::func(module, name);
            let make = callee(self.a, &f, dicts.len(), types);
            (make, dicts, params, effects)
        } else {
            let f = self.global_value(module, name, dicts);
            (Box::new(move |_, _: &[Code<'a>]| f), Vec::new(), 0, 0)
        }
    }
}
