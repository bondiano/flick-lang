//! Ownership contract checks for opaque declarations and let-generalization.

use super::super::args_of;
use super::super::solve::Outcome;
use super::{Dict, kind_supports_ownership};
use crate::diagnostics::codes;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Checker;
use crate::types::env::Form;
use crate::types::lang::{self, Lang};
use crate::types::ty::{Binder, Ownership, Type};

impl Checker<'_> {
    /// Checks an opaque type declaration (alias or ADT) so its public ownership
    /// does not promise `Dup` or `Discard` when its hidden representation lacks it.
    pub(in crate::types) fn check_opaque_decl_ownership(
        &mut self,
        name: &str,
        raw_params: &[Binder],
        node: &Node,
    ) {
        let Some(def) = self.env.type_def(&self.env.module, name).cloned() else {
            return;
        };
        let is_opaque = node.has_token(K::OpaqueKw);
        let params: Vec<Binder> = raw_params
            .iter()
            .map(|b| {
                Binder::with_ownership(b.name.clone(), self.kinds.zonk(&b.kind, true), b.ownership)
            })
            .collect();
        match &def.form {
            Form::Alias {
                body, opaque: true, ..
            } => {
                self.check_opaque_ownership(
                    name,
                    &params,
                    Some(body),
                    &[],
                    def.ownership,
                    self.span(node),
                );
            }
            Form::Adt { constructors, .. } if is_opaque => {
                self.check_opaque_ownership(
                    name,
                    &params,
                    None,
                    constructors,
                    def.ownership,
                    self.span(node),
                );
            }
            _ => {}
        }
    }

    /// Checks that an `opaque [linear|affine] type T params = Rep` declaration
    /// does not claim a permission (`Dup` or `Discard`) its representation lacks.
    fn check_opaque_ownership(
        &mut self,
        name: &str,
        params: &[Binder],
        rep: Option<&Type>,
        constructors: &[String],
        declared: Ownership,
        span: Span,
    ) {
        if lang::module_of(Lang::Dup).is_none() || lang::module_of(Lang::Discard).is_none() {
            return;
        }
        let mut givens = Vec::new();
        let mut param_vars = Vec::with_capacity(params.len());
        for p in params {
            let var = Type::Var(p.name.clone());
            param_vars.push(var.clone());
            if kind_supports_ownership(&p.kind) {
                for class in [Lang::Dup, Lang::Discard] {
                    let c = Type::app(Type::lang(class), var.clone());
                    let shown = self.show_exact(&c);
                    givens.push((c, Dict::Given(shown)));
                }
            }
        }
        let module = self.env.module.clone();
        let self_ty = Type::apps(Type::con(&module, name), param_vars);
        let self_key = (module.clone(), name.to_owned());
        let mut check_class = |class: Lang| {
            let mut seen = vec![self_key.clone()];
            if let Some(rep) = rep {
                self.check_ownership(rep, &givens, class, &mut seen, 0)
            } else {
                self.check_adt_ownership(
                    (&module, constructors),
                    &self_ty,
                    &givens,
                    class,
                    &mut seen,
                    0,
                )
            }
        };
        if declared.allows_discard() && matches!(check_class(Lang::Discard), Outcome::Missing(..)) {
            self.error(
                codes::T003,
                span,
                format!(
                    "opaque type `{name}` exposes `Discard`, but its representation is linear: declare `opaque linear type {name}`"
                ),
            );
            return;
        }
        if declared.allows_dup() && matches!(check_class(Lang::Dup), Outcome::Missing(..)) {
            self.error(
                codes::T003,
                span,
                format!(
                    "opaque type `{name}` exposes `Dup`, but its representation cannot be duplicated: declare `opaque affine type {name}`"
                ),
            );
        }
    }

    /// Absorbs pending `Dup`/`Discard` constraints whose unknowns are all in
    /// `metas` into `Binder.ownership` before those metas are bound to `Var`s.
    /// Returns any compound constraints (e.g. `Dup (f a)`) to zonk afterward.
    pub(in crate::types) fn absorb_generalized_ownership(
        &mut self,
        metas: &[u32],
        vars: &mut [Binder],
        wanted_mark: u32,
        extra_constraints: &mut Vec<Type>,
    ) -> Vec<Type> {
        if lang::module_of(Lang::Dup).is_none() && lang::module_of(Lang::Discard).is_none() {
            return Vec::new();
        }
        let mut needs_dup = vec![false; metas.len()];
        let mut needs_discard = vec![false; metas.len()];
        let mut compound = Vec::new();
        let mut remove = Vec::new();
        for w in &self.classes.wanted {
            if w.order <= wanted_mark {
                continue;
            }
            let c = self.zonk(&w.constraint);
            let class = if args_of(&c, Lang::Dup).is_some() {
                Lang::Dup
            } else if args_of(&c, Lang::Discard).is_some() {
                Lang::Discard
            } else {
                continue;
            };
            let args = args_of(&c, class);
            let Some([arg]) = args.as_deref() else {
                continue;
            };
            let mut arg_metas = Vec::new();
            arg.visit(&mut |t| {
                if let Some(m) = t.inference_meta_root()
                    && !self.store.is_capture_row(m)
                    && !arg_metas.contains(&m)
                {
                    arg_metas.push(m);
                }
            });
            if arg_metas.is_empty() || !arg_metas.iter().all(|m| metas.contains(m)) {
                continue;
            }
            remove.push(w.order);
            if let Some(root) = (*arg).inference_meta_root()
                && let Some(idx) = metas.iter().position(|&m| m == root)
            {
                if class == Lang::Dup {
                    needs_dup[idx] = true;
                } else {
                    needs_discard[idx] = true;
                }
            } else {
                compound.push(c);
            }
        }
        if !remove.is_empty() {
            self.classes.wanted.retain(|w| !remove.contains(&w.order));
        }
        for (i, binder) in vars.iter_mut().enumerate() {
            if !kind_supports_ownership(&binder.kind) {
                continue;
            }
            if needs_dup[i] && !needs_discard[i] {
                extra_constraints.push(Type::app(
                    Type::lang(Lang::Dup),
                    Type::Var(binder.name.clone()),
                ));
                binder.ownership = Ownership::Linear;
            }
        }
        compound
    }

    /// Removes pending `Dup`/`Discard` constraints created inside a generalized
    /// binding once they are entailed by the generalized binders' implicit
    /// ownership permissions, and filters redundant compound constraints.
    pub(in crate::types) fn discharge_generalized_ownership(
        &mut self,
        vars: &[Binder],
        wanted_mark: u32,
        compound: Vec<Type>,
        constraints: &mut Vec<Type>,
    ) {
        if lang::module_of(Lang::Dup).is_none() && lang::module_of(Lang::Discard).is_none() {
            for c in compound {
                let zonked = self.zonk(&c);
                if !constraints.contains(&zonked) {
                    constraints.push(zonked);
                }
            }
            return;
        }
        let var_types: Vec<Type> = vars.iter().map(|v| Type::Var(v.name.clone())).collect();
        let implicit = super::binder_implicit_constraints(vars, &var_types);
        let mut gen_givens: Vec<(Type, Dict)> = implicit
            .iter()
            .map(|g| {
                let shown = self.show_exact(g);
                (g.clone(), Dict::Given(shown))
            })
            .collect();
        for g in self.classes.givens.clone() {
            let shown = self.show_exact(&g);
            gen_givens.push((g, Dict::Given(shown)));
        }
        let mut remove = Vec::new();
        let mut enrich = Vec::new();
        for w in self.classes.wanted.clone() {
            if w.order <= wanted_mark {
                continue;
            }
            let c = self.zonk(&w.constraint);
            let class = if args_of(&c, Lang::Dup).is_some() {
                Lang::Dup
            } else if args_of(&c, Lang::Discard).is_some() {
                Lang::Discard
            } else {
                continue;
            };
            let args = args_of(&c, class);
            let Some([arg]) = args.as_deref() else {
                continue;
            };
            let mentions_var = arg
                .contains(&mut |t| matches!(t, Type::Var(n) if vars.iter().any(|v| v.name == *n)));
            if !mentions_var {
                continue;
            }
            let mut local_givens = gen_givens.clone();
            for g in &w.givens {
                let shown = self.show_exact(g);
                local_givens.push((g.clone(), Dict::Given(shown)));
            }
            match self.check_ownership(arg, &local_givens, class, &mut Vec::new(), 0) {
                Outcome::Solved(_) => remove.push(w.order),
                Outcome::Stuck => enrich.push(w.order),
                _ => {}
            }
        }
        if !remove.is_empty() {
            self.classes.wanted.retain(|w| !remove.contains(&w.order));
        }
        if !enrich.is_empty() {
            for w in &mut self.classes.wanted {
                if enrich.contains(&w.order) {
                    for g in &implicit {
                        if !w.givens.contains(g) {
                            w.givens.push(g.clone());
                        }
                    }
                }
            }
        }
        for c in compound {
            let zonked = self.zonk(&c);
            let entailed = if let Some([arg]) = args_of(&zonked, Lang::Dup).as_deref() {
                matches!(
                    self.check_ownership(arg, &gen_givens, Lang::Dup, &mut Vec::new(), 0),
                    Outcome::Solved(_)
                )
            } else if let Some([arg]) = args_of(&zonked, Lang::Discard).as_deref() {
                matches!(
                    self.check_ownership(arg, &gen_givens, Lang::Discard, &mut Vec::new(), 0),
                    Outcome::Solved(_)
                )
            } else {
                false
            };
            if !entailed && !constraints.contains(&zonked) {
                constraints.push(zonked);
            }
        }
    }
}
