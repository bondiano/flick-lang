//! Ownership contract checks for opaque declarations and let-generalization.

use super::super::args_of;
use super::super::matching::{Match, Subst, match_type};
use super::super::solve::{Givens, Outcome};
use super::{Dict, MAX_DEPTH, kind_supports_ownership};
use crate::diagnostics::codes;
use crate::iface::{Entity, Namespace};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Checker;
use crate::types::ConName;
use crate::types::elem::Elem;
use crate::types::env::{Form, ModuleRequirement};
use crate::types::gadt::scheme::built;
use crate::types::lang::{self, Lang};
use crate::types::local_storage::slot_parts;
use crate::types::ty::{Binder, Ownership, Type};

pub(in crate::types) fn apply_class_param_ownership(
    vars: &mut [Binder],
    param_ownership: &[Ownership],
    args: &[&Type],
) {
    if param_ownership.is_empty() {
        return;
    }
    for binder in vars {
        if !kind_supports_ownership(&binder.kind) {
            continue;
        }
        let mut seen = false;
        let mut best = Ownership::Linear;
        for (own, arg) in param_ownership.iter().zip(args) {
            if arg.contains(&mut |t| matches!(t, Type::Var(n) if n == &binder.name)) {
                seen = true;
                best = match (best, *own) {
                    (Ownership::Unrestricted, _) | (_, Ownership::Unrestricted) => {
                        Ownership::Unrestricted
                    }
                    (Ownership::Affine, _) | (_, Ownership::Affine) => Ownership::Affine,
                    (Ownership::Linear, Ownership::Linear) => Ownership::Linear,
                };
            }
        }
        if seen {
            binder.ownership = best;
        }
    }
}

impl Checker<'_> {
    pub(super) fn check_packed_module_ownership(
        &mut self,
        (module, contract): (&str, &str),
        ty: &Type,
        givens: &Givens,
        class: Lang,
        seen: &mut Vec<(ConName, ConName)>,
        depth: usize,
    ) -> Outcome {
        let Some(Form::ModuleContract { requirements }) =
            self.env.type_def(module, contract).map(|d| d.form.clone())
        else {
            return self.solved_ownership(ty, class);
        };
        let mut local_givens = givens.to_vec();
        for req in &requirements {
            if let ModuleRequirement::Type {
                name, ownership, ..
            } = req
            {
                let allowed = match class {
                    Lang::Dup => ownership.allows_dup(),
                    Lang::Discard => ownership.allows_discard(),
                    _ => false,
                };
                if allowed {
                    let c = Type::app(Type::lang(class), Type::Var(name.clone()));
                    let shown = self.show_exact(&c);
                    local_givens.push((c, Dict::Given(shown)));
                }
            }
        }
        let mut stuck = false;
        for req in &requirements {
            if let ModuleRequirement::Value { ty: val_ty, .. } = req {
                match self.check_ownership(val_ty, &local_givens, class, seen, depth + 1) {
                    Outcome::Solved(_) => {}
                    Outcome::Stuck => stuck = true,
                    other => return other,
                }
            }
        }
        if stuck {
            Outcome::Stuck
        } else {
            self.solved_ownership(ty, class)
        }
    }

    pub(super) fn snapshot_ownership_givens_impl(&self) -> Vec<Type> {
        let mut out = self.classes.givens.clone();
        if self.store.equalities.is_empty() {
            return out;
        }
        let mut extra = Vec::new();
        for g in &self.classes.givens {
            for class in [Lang::Dup, Lang::Discard] {
                if let Some([arg]) = args_of(g, class).as_deref() {
                    let resolved = self.resolve_no_alias(arg, 0);
                    if resolved != **arg {
                        let refined = Type::app(Type::lang(class), resolved);
                        if !out.contains(&refined) && !extra.contains(&refined) {
                            extra.push(refined);
                        }
                    }
                }
            }
        }
        out.extend(extra);
        out
    }

    pub(in crate::types::classes) fn givens_imply_ownership(
        &self,
        givens: &Givens,
        class: Lang,
        target: &Type,
    ) -> bool {
        givens.iter().any(|(g, _)| {
            args_of(g, class)
                .and_then(|a| a.first().copied())
                .is_some_and(|arg| self.given_arg_implies(arg, target, &mut Vec::new(), 0))
        })
    }

    fn given_arg_implies(
        &self,
        given: &Type,
        target: &Type,
        seen: &mut Vec<(ConName, ConName)>,
        depth: usize,
    ) -> bool {
        if depth > MAX_DEPTH {
            return false;
        }
        if given == target {
            return true;
        }
        let resolved = self.resolve_no_alias(given, 0);
        if &resolved == target {
            return true;
        }
        match &resolved {
            Type::Tuple(items) => items
                .iter()
                .any(|item| self.given_arg_implies(item, target, seen, depth + 1)),
            Type::Record(row) | Type::Row(row) => {
                row.entries.iter().any(|(elem, slot)| {
                    matches!(elem, Elem::Named(_))
                        && self.given_arg_implies(slot_parts(slot).1, target, seen, depth + 1)
                }) || row
                    .tail
                    .as_deref()
                    .is_some_and(|tail| self.given_arg_implies(tail, target, seen, depth + 1))
            }
            Type::Con { .. } | Type::App { .. } => {
                let (head, args) = resolved.spine();
                let Type::Con { module, name } = head else {
                    return false;
                };
                let key = (*module, *name);
                if seen.contains(&key) {
                    return false;
                }
                let Some(def) = self.env.type_def(module, name) else {
                    return false;
                };
                seen.push(key);
                let ok = match def.typing() {
                    Form::Alias { params, body, .. } if params.len() == args.len() => {
                        let subst: Vec<(String, Type)> = params
                            .iter()
                            .cloned()
                            .zip(args.iter().map(|a| (*a).clone()))
                            .collect();
                        self.given_arg_implies(&body.substitute(&subst), target, seen, depth + 1)
                    }
                    Form::Adt { constructors, .. } => constructors.iter().any(|ctor| {
                        let entity = Entity {
                            module: module.to_string(),
                            namespace: Namespace::Constructor,
                            name: ctor.clone(),
                        };
                        let Some(scheme) = self.env.value(&entity) else {
                            return false;
                        };
                        let body = match scheme {
                            Type::Forall { body, .. } => body.as_ref(),
                            body => body,
                        };
                        let mut subst = Subst::new();
                        if !matches!(match_type(built(body), &resolved, &mut subst), Match::Yes) {
                            return false;
                        }
                        self.params_of(&body.substitute(&subst))
                            .iter()
                            .any(|field| self.given_arg_implies(field, target, seen, depth + 1))
                    }),
                    _ => false,
                };
                seen.pop();
                ok
            }
            _ => false,
        }
    }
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
        let self_key = (ConName::new(&module), ConName::new(name));
        let mut check_class = |class: Lang| {
            let mut seen = vec![self_key];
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
    /// `metas` before those metas are bound to `Var`s. Returns `(needs_dup,
    /// needs_discard, compound)` for combination with usage-checker obligations.
    pub(in crate::types) fn absorb_generalized_ownership(
        &mut self,
        metas: &[u32],
        wanted_mark: u32,
    ) -> (Vec<bool>, Vec<bool>, Vec<Type>) {
        let mut needs_dup = vec![false; metas.len()];
        let mut needs_discard = vec![false; metas.len()];
        if lang::module_of(Lang::Dup).is_none() && lang::module_of(Lang::Discard).is_none() {
            return (needs_dup, needs_discard, Vec::new());
        }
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
            if arg_metas.is_empty() {
                continue;
            }
            for m in &arg_metas {
                if let Some(idx) = metas.iter().position(|x| x == m) {
                    if class == Lang::Dup {
                        needs_dup[idx] = true;
                    } else {
                        needs_discard[idx] = true;
                    }
                }
            }
            if !arg_metas.iter().all(|m| metas.contains(m)) {
                continue;
            }
            remove.push(w.order);
            if (*arg).inference_meta_root().is_none() {
                compound.push(c);
            }
        }
        if !remove.is_empty() {
            self.classes.wanted.retain(|w| !remove.contains(&w.order));
        }
        (needs_dup, needs_discard, compound)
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
