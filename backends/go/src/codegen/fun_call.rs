//! Typed Go function value construction for top-level and direct local
//! functions, indirect call targets, curried partial application, and typed
//! over-application (`apply_rest`).

use std::mem;

use flick_ir::{Expr, IrType, Stage};
use flick_pretty::{Document, docvec};

use super::Gen;
use super::apply::DynArg;
use super::call::AppTarget;
use super::fun_repr::FunRepr;
use super::go_type::{GoType, Typed, Want};
use super::layout::{Code, StmtItem, block, call, single, statement};
use super::local_fun::LocalFunc;
use super::names;
use super::shape::{Shape, Types};
use super::typed::TypedHead;

impl<'a> Gen<'a> {
    /// Predicts `GoType::Fun` for a known multi-stage function reference of
    /// `params` stages and `effects` mask, matching `global_fun_typed` and
    /// `local_fun_typed` exactly.
    pub(super) fn predict_fun_chain_ty(
        &self,
        ty: Option<&IrType>,
        params: usize,
        effects: u64,
    ) -> Option<GoType> {
        let Some(GoType::Fun(repr)) = self.go_type_of(ty) else {
            return None;
        };
        let chain = repr.peel_chain(params)?;
        for (i, step) in chain.iter().enumerate() {
            if step.effectful != (((effects >> i) & 1) == 1) {
                return None;
            }
        }
        Some(GoType::Fun(repr))
    }

    /// Emits a top-level function (or acyclic alias) as a concrete typed Go
    /// function value when `want` accepts `GoType::Fun`.
    pub(super) fn global_fun_typed(
        &mut self,
        e: &Expr,
        module: &str,
        name: &str,
        dicts: Vec<Code<'a>>,
        want: Want<'_>,
    ) -> Option<Typed<'a>> {
        let Shape::Func {
            dicts: n,
            params,
            effects,
            types,
            alias_of,
        } = self.shape_of(module, name)
        else {
            return None;
        };
        if dicts.len() != n || params == 0 {
            return None;
        }
        let target_repr = match want {
            Want::Exact(GoType::Fun(repr)) => repr.clone(),
            Want::Exact(_) | Want::Value => return None,
            Want::Any => match self.go_type_of(e.ty.as_deref()) {
                Some(GoType::Fun(repr)) => repr,
                _ => return None,
            },
        };
        let chain = target_repr.peel_chain(params)?;
        for (i, step) in chain.iter().enumerate() {
            let eff = ((effects >> i) & 1) == 1;
            if eff != step.effectful {
                return None;
            }
        }
        let (target_mod, target_name) = match &alias_of {
            Some((tm, tn)) => (tm.as_str(), tn.as_str()),
            None => (module, name),
        };
        self.reads(target_mod);
        self.register_types(&types);
        let gt = GoType::Fun(target_repr.clone());
        self.register_go_type(&gt);
        let f_name = self.a.alloc_str(&names::func(target_mod, target_name));
        if !types.nullary
            && params == 1
            && dicts.is_empty()
            && chain[0].params[0].as_ref() == types.param(0)
            && chain[0].result.as_deref() == types.result()
        {
            return Some(Typed {
                code: self.code(f_name),
                ty: Some(gt),
            });
        }
        let dict_docs: Vec<Code<'a>> = dicts.into_iter().map(|d| self.spill(d)).collect();
        Some(self.wrap_direct_fun(f_name, true, &dict_docs, &types, gt, &chain))
    }

    /// Emits a direct local `Stmt::Fun` variable as a concrete typed Go
    /// function value when `want` accepts `GoType::Fun`.
    pub(super) fn local_fun_typed(
        &mut self,
        e: &Expr,
        lf: &LocalFunc<'a>,
        want: Want<'_>,
    ) -> Option<Typed<'a>> {
        let target_repr = match want {
            Want::Exact(GoType::Fun(repr)) => repr.clone(),
            Want::Exact(_) | Want::Value => return None,
            Want::Any => match self.go_type_of(e.ty.as_deref()) {
                Some(GoType::Fun(repr)) => repr,
                _ => return None,
            },
        };
        let chain = target_repr.peel_chain(lf.params)?;
        for (i, step) in chain.iter().enumerate() {
            let eff = ((lf.effects >> i) & 1) == 1;
            if eff != step.effectful {
                return None;
            }
        }
        self.register_types(&lf.types);
        let gt = GoType::Fun(target_repr.clone());
        self.register_go_type(&gt);
        if lf.takes_fiber
            && !lf.types.nullary
            && lf.params == 1
            && chain[0].params[0].as_ref() == lf.types.param(0)
            && chain[0].result.as_deref() == lf.types.result()
        {
            return Some(Typed {
                code: self.code(lf.var),
                ty: Some(gt),
            });
        }
        Some(self.wrap_direct_fun(lf.var, lf.takes_fiber, &[], &lf.types, gt, &chain))
    }

    fn wrap_direct_fun(
        &mut self,
        f_name: &'a str,
        takes_fiber: bool,
        dict_docs: &[Code<'a>],
        types: &Types,
        gt: GoType,
        chain: &[&FunRepr],
    ) -> Typed<'a> {
        let a = self.a;
        let params = chain.len();
        let p_names: Vec<&'a str> = if types.nullary {
            vec!["_"]
        } else {
            (0..params).map(|i| a.alloc_str(&format!("p{i}"))).collect()
        };
        let prev_uses = self.uses_context.replace(false);
        let saved = (
            mem::replace(&mut self.fiber, chain[params - 1].effectful.then_some("fb")),
            self.context.replace("fb"),
            self.returns.take(),
            self.local_funcs.clone(),
            self.raw_origins.clone(),
            self.go_types.clone(),
            self.tail.take(),
            mem::replace(&mut self.generator, false),
        );
        let (stmts, res_doc) = self.block(|g| {
            let mut call_args: Vec<Document<'a>> =
                Vec::with_capacity(usize::from(takes_fiber) + dict_docs.len() + params);
            if takes_fiber {
                call_args.push(a.text("fb"));
            }
            call_args.extend(dict_docs.iter().map(|d| d.doc));
            if !types.nullary {
                for i in 0..params {
                    let coerced = g.coerce(
                        Typed {
                            code: Code::leaf(a, p_names[i]),
                            ty: chain[i].params[0].clone(),
                        },
                        types.param(i),
                    );
                    call_args.push(coerced.doc);
                }
            }
            let invoked = call(a, f_name, call_args);
            g.coerce(
                Typed {
                    code: Code::call(invoked),
                    ty: types.result().cloned(),
                },
                chain[params - 1].result.as_deref(),
            )
        });
        (
            self.fiber,
            self.context,
            self.returns,
            self.local_funcs,
            self.raw_origins,
            self.go_types,
            self.tail,
            self.generator,
        ) = saved;
        self.uses_context.set(prev_uses);
        self.wrap_curried_fun(gt, chain, &p_names, stmts, res_doc)
    }

    fn wrap_curried_fun(
        &self,
        gt: GoType,
        chain: &[&FunRepr],
        p_names: &[&'a str],
        mut stmts: Vec<StmtItem<'a>>,
        res_doc: Code<'a>,
    ) -> Typed<'a> {
        let a = self.a;
        stmts.push(statement(a, docvec![a, "return ", res_doc]).into());
        let mut cur_block = block(a, stmts);
        for i in (0..chain.len()).rev() {
            let p_ty = self.go_type_name(chain[i].params[0].as_ref());
            let r_ty = self.go_type_name(chain[i].result.as_deref());
            let fn_doc = docvec![
                a,
                "func(fb *flickrt.Fiber, ",
                p_names[i],
                " ",
                p_ty,
                ") ",
                r_ty,
                " ",
                cur_block
            ];
            if i == 0 {
                return Typed {
                    code: Code::from(fn_doc),
                    ty: Some(gt),
                };
            }
            cur_block = single(a, docvec![a, "return ", fn_doc]);
        }
        unreachable!("chain is non-empty")
    }

    /// Resolves an arbitrary call head expression into an `AppTarget`, invoking
    /// a `GoType::Fun` value directly in release mode when callable.
    pub(super) fn fun_expr_target(&mut self, head: &Expr, total_args: usize) -> AppTarget<'a> {
        if self.specialized {
            let head_t = self.eval(head, Want::Any);
            if let Some(GoType::Fun(repr)) = head_t.ty.clone()
                && (!repr.effectful || self.fiber.is_some() || total_args < repr.params.len())
            {
                let spilled = self.spill_typed(head_t);
                let arity = repr.params.len();
                let effs = if repr.effectful {
                    1u64 << (arity - 1)
                } else {
                    0
                };
                let types = Types::of(repr.result.as_deref().cloned(), &repr.params);
                self.register_types(&types);
                let mut t = AppTarget::base(
                    Box::new(|_, _: &[Code<'a>]| unreachable!("typed GoType::Fun call")),
                    arity,
                );
                t.effects = effs;
                t.fun_call = Some((spilled.code.doc, types, arity));
                return t;
            }
            let f = self.to_value(head_t);
            let f = self.spill(f);
            let mut t = AppTarget::base(Box::new(move |_, _: &[Code<'a>]| f), 0);
            t.takes_fiber = false;
            return t;
        }
        let f = self.expr(head);
        let f = self.spill(f);
        let mut t = AppTarget::base(Box::new(move |_, _: &[Code<'a>]| f), 0);
        t.takes_fiber = false;
        t
    }

    /// Returns the concrete `FunRepr` for a partial application (`taken < target.arity`)
    /// when `want` accepts a typed Go function value and stage effects match.
    pub(super) fn partial_fun_repr(
        &self,
        target: &AppTarget<'a>,
        taken: usize,
        e_ty: Option<&IrType>,
        want: Want<'_>,
    ) -> Option<FunRepr> {
        let remaining = target.arity.checked_sub(taken)?;
        if remaining == 0 {
            return None;
        }
        let repr = match want {
            Want::Exact(GoType::Fun(r)) => r.clone(),
            Want::Any => match self.go_type_of(e_ty) {
                Some(GoType::Fun(r)) => r,
                _ => return None,
            },
            Want::Exact(_) | Want::Value => return None,
        };
        let chain = repr.peel_chain(remaining)?;
        let rem_effs = target.effects >> taken;
        for (j, step) in chain.iter().enumerate() {
            let eff = ((rem_effs >> j) & 1) == 1;
            if step.effectful != eff {
                return None;
            }
        }
        Some(repr)
    }

    /// Emits a partial application as a curried typed Go function value
    /// (`GoType::Fun`), capturing already-evaluated arguments in their typed Go
    /// representations.
    pub(super) fn typed_curried_app(
        &mut self,
        mut target: AppTarget<'a>,
        typed: Option<TypedHead<'a>>,
        wants: &[Option<GoType>],
        values: Vec<(Code<'a>, Stage)>,
        repr: &FunRepr,
        exprs: &[&Expr],
    ) -> Typed<'a> {
        let a = self.a;
        let taken = values.len();
        let remaining = target.arity - taken;
        let given: Vec<Code<'a>> = mem::take(&mut target.given)
            .into_iter()
            .map(|d| self.spill(d))
            .collect();
        let mut captured = Vec::with_capacity(taken);
        for (i, (val, _)) in values.into_iter().enumerate() {
            let ty_opt = wants
                .get(i)
                .and_then(Option::as_ref)
                .cloned()
                .or_else(|| target.arg_want(typed.as_ref(), target.arity, true, i));
            let spilled = self.spill_typed(Typed {
                code: val,
                ty: ty_opt,
            });
            captured.push(spilled.code);
        }
        let chain = repr
            .peel_chain(remaining)
            .expect("checked in partial_fun_repr");
        let p_names: Vec<&'a str> = (0..remaining)
            .map(|j| a.alloc_str(&format!("p{j}")))
            .collect();
        let gt = GoType::Fun(repr.clone());
        self.register_go_type(&gt);
        let prev_uses = self.uses_context.replace(false);
        let saved = (
            mem::replace(
                &mut self.fiber,
                chain[remaining - 1].effectful.then_some("fb"),
            ),
            self.context.replace("fb"),
            self.returns.take(),
            self.local_funcs.clone(),
            self.raw_origins.clone(),
            self.go_types.clone(),
            self.tail.take(),
            mem::replace(&mut self.generator, false),
        );
        let (stmts, res_doc) = self.block(|g| {
            let mut all = given;
            all.extend(captured);
            for j in 0..remaining {
                let from_p = &chain[j].params[0];
                let want_p = target.arg_want(typed.as_ref(), target.arity, true, taken + j);
                let coerced = g.coerce(
                    Typed {
                        code: Code::leaf(a, p_names[j]),
                        ty: from_p.clone(),
                    },
                    want_p.as_ref(),
                );
                all.push(coerced);
            }
            let call_res = g.dispatch_saturated_call(target, typed, &all, exprs, None);
            g.coerce(call_res, chain[remaining - 1].result.as_deref())
        });
        (
            self.fiber,
            self.context,
            self.returns,
            self.local_funcs,
            self.raw_origins,
            self.go_types,
            self.tail,
            self.generator,
        ) = saved;
        self.uses_context.set(prev_uses);
        self.wrap_curried_fun(gt, &chain, &p_names, stmts, res_doc)
    }

    /// Applies remaining arguments after an initial saturated call: invokes
    /// returned `GoType::Fun` stages directly in strict left-to-right order,
    /// then falls back to `applied_exprs` if any dynamic arguments remain.
    pub(super) fn apply_rest(
        &mut self,
        mut v: Typed<'a>,
        rem_args: &[(&Expr, Stage)],
        mut first: Option<(Typed<'a>, Stage)>,
    ) -> Typed<'a> {
        let mut idx = 0;
        while idx < rem_args.len() || first.is_some() {
            let Some(GoType::Fun(ref repr)) = v.ty.clone() else {
                break;
            };
            if repr.params.is_empty() || (repr.effectful && self.fiber.is_none()) {
                break;
            }
            let k = repr.params.len();
            let rem_len = rem_args.len() - idx + usize::from(first.is_some());
            if rem_len < k {
                break;
            }
            v = self.spill_typed(v);
            let mut call_args = vec![self.context()];
            let take_from_args = k.min(rem_args.len() - idx);
            let slice_exprs: Vec<&Expr> = rem_args[idx..idx + take_from_args]
                .iter()
                .map(|(ex, _)| *ex)
                .collect();
            let wants: Vec<Option<GoType>> = repr.params[..take_from_args].to_vec();
            let codes = if slice_exprs.is_empty() {
                Vec::new()
            } else {
                self.ordered_into(&slice_exprs, &wants)
            };
            call_args.extend(codes.into_iter().map(|c| c.doc));
            idx += take_from_args;
            if take_from_args < k
                && let Some((first_val, _)) = first.take()
            {
                let coerced = self.coerce(first_val, repr.params[k - 1].as_ref());
                call_args.push(coerced.doc);
            }
            if let Some(ref res_gt) = repr.result {
                self.register_go_type(res_gt);
            }
            v = Typed {
                code: Code::call(call(self.a, v.code.doc, call_args)),
                ty: repr.result.as_deref().cloned(),
            };
        }
        if idx >= rem_args.len() && first.is_none() {
            return v;
        }
        let fn_val = self.to_value(v);
        let mut rest: Vec<DynArg<'_, 'a>> = rem_args[idx..]
            .iter()
            .map(|&(arg, stage)| DynArg::Expr(arg, stage))
            .collect();
        if let Some((first_val, stage)) = first {
            rest.push(DynArg::Ready(self.to_value(first_val), stage));
        }
        Typed {
            code: self.applied_exprs(fn_val, &rest),
            ty: None,
        }
    }
}
