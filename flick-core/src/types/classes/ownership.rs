//! Compiler-derived, sealed ownership permissions: `Dup a` and `Discard a`.
//!
//! `affine` removes `Dup`; `linear` removes `Dup` and `Discard`. A declaration
//! never adds a permission. Variant types derive each permission from their
//! reachable constructors' fields; abstract, foreign and opaque types have a
//! permission when all of their `Type`-kinded parameters have it (and opaque
//! declarations check their representation against that contract).

mod generalize;

use std::slice::from_ref;

use super::matching::{Match, Subst, match_type};
use super::solve::{Givens, Outcome};
use super::{Dict, args_of, has_metas};
use crate::iface::{Entity, Namespace};
use crate::source::Span;
use crate::types::Checker;
use crate::types::elem::Elem;
use crate::types::env::{Form, ModuleRequirement};
use crate::types::gadt::scheme::built;
use crate::types::kinds::Kind;
use crate::types::lang::{self, Lang};
use crate::types::local_storage::slot_parts;
use crate::types::ty::{Binder, Ownership, Row, Type};
use crate::types::type_let::waits;

const MAX_DEPTH: usize = 512;

pub(in crate::types) fn normalize_param_ownership(items: Vec<Ownership>) -> Vec<Ownership> {
    if items.iter().all(Ownership::is_unrestricted) {
        Vec::new()
    } else {
        items
    }
}

pub(in crate::types) fn ownership_label(ownership: Ownership) -> &'static str {
    match ownership {
        Ownership::Unrestricted => "unrestricted",
        Ownership::Affine => "affine",
        Ownership::Linear => "linear",
    }
}

pub(in crate::types) fn kind_supports_ownership(kind: &Kind) -> bool {
    match kind {
        Kind::Type => true,
        Kind::Row(inner) => **inner == Kind::Type,
        Kind::Arrow(_, result) => kind_supports_ownership(result),
        _ => false,
    }
}

pub(in crate::types) fn is_ownership_constraint(c: &Type) -> bool {
    args_of(c, Lang::Dup).is_some() || args_of(c, Lang::Discard).is_some()
}

pub(in crate::types) fn binder_implicit_constraints(
    vars: &[Binder],
    targets: &[Type],
) -> Vec<Type> {
    let dup = lang::module_of(Lang::Dup).is_some();
    let discard = lang::module_of(Lang::Discard).is_some();
    if !dup && !discard {
        return Vec::new();
    }
    let mut out = Vec::new();
    for (v, target) in vars.iter().zip(targets) {
        if !kind_supports_ownership(&v.kind) {
            continue;
        }
        if dup && v.ownership.allows_dup() {
            out.push(Type::app(Type::lang(Lang::Dup), target.clone()));
        }
        if discard && v.ownership.allows_discard() {
            out.push(Type::app(Type::lang(Lang::Discard), target.clone()));
        }
    }
    out
}

impl Checker<'_> {
    pub(in crate::types) fn is_ownership_class(module: &str, name: &str) -> Option<Lang> {
        if lang::is(Lang::Dup, module, name) {
            Some(Lang::Dup)
        } else if lang::is(Lang::Discard, module, name) {
            Some(Lang::Discard)
        } else {
            None
        }
    }

    /// Emits a `Discard` obligation for `ty` (used by `ignore`, unused bindings, etc.).
    pub(in crate::types) fn want_discard(&mut self, ty: &Type, span: Span) {
        if lang::module_of(Lang::Discard).is_some() {
            self.want(Type::app(Type::lang(Lang::Discard), ty.clone()), span);
        }
    }

    pub(super) fn solve_ownership(
        &mut self,
        c: &Type,
        args: &[Type],
        givens: &Givens,
        class: Lang,
    ) -> Outcome {
        let [ty] = args else {
            return Outcome::Missing(c.clone(), None);
        };
        let mut seen = Vec::new();
        self.check_ownership(ty, givens, class, &mut seen, 0)
    }

    fn solved_ownership(&self, ty: &Type, class: Lang) -> Outcome {
        let constraint = Type::app(Type::lang(class), ty.clone());
        Outcome::Solved(Dict::Primitive {
            constraint: self.show_exact(&constraint),
            labels: Vec::new(),
        })
    }

    fn resolve_no_alias(&self, ty: &Type, depth: usize) -> Type {
        if depth > MAX_DEPTH {
            return self.store.resolve(ty);
        }
        match self.store.resolve(ty) {
            Type::Captured { ty, .. } | Type::Bounded { ty, .. } => {
                self.resolve_no_alias(&ty, depth + 1)
            }
            Type::Skolem(s) => match self.store.equal(s) {
                Some(eq) => self.resolve_no_alias(eq, depth + 1),
                None => Type::Skolem(s),
            },
            other => other,
        }
    }

    #[allow(clippy::too_many_lines)]
    pub(super) fn check_ownership(
        &mut self,
        ty: &Type,
        givens: &Givens,
        class: Lang,
        seen: &mut Vec<(String, String)>,
        depth: usize,
    ) -> Outcome {
        let resolved = self.resolve_no_alias(ty, 0);
        let needed = Type::app(Type::lang(class), resolved.clone());
        if depth > MAX_DEPTH {
            return Outcome::Missing(
                needed,
                Some("ownership check exceeded nesting depth".to_owned()),
            );
        }
        if matches!(resolved, Type::Error) {
            return Outcome::Solved(Dict::Error);
        }
        if self.givens_imply_ownership(givens, class, &resolved) {
            return self.solved_ownership(&resolved, class);
        }
        if matches!(resolved, Type::Meta(_)) || waits(&resolved) {
            return Outcome::Stuck;
        }
        match &resolved {
            Type::Fun { .. }
            | Type::Forall { .. }
            | Type::Symbol(_)
            | Type::Index(_)
            | Type::Union(..)
            | Type::Without { .. } => self.solved_ownership(&resolved, class),
            Type::Row(row) | Type::Record(row) => {
                self.check_row_ownership(row, givens, class, seen, depth + 1, &resolved)
            }
            Type::Tuple(items) => {
                self.check_ownership_all(items, givens, class, seen, depth + 1, &resolved)
            }
            Type::Exists { body, .. } => self.check_ownership(body, givens, class, seen, depth + 1),
            Type::Skolem(_) | Type::Var(_) => Outcome::Missing(needed, None),
            Type::Con { .. } | Type::App { .. } => {
                self.check_nominal_ownership(&resolved, givens, class, seen, depth)
            }
            Type::Captured { ty, .. } | Type::Bounded { ty, .. } => {
                self.check_ownership(ty, givens, class, seen, depth + 1)
            }
            Type::Meta(_) | Type::Error => unreachable!(),
        }
    }

    fn givens_imply_ownership(&self, givens: &Givens, class: Lang, target: &Type) -> bool {
        givens.iter().any(|(g, _)| {
            args_of(g, class)
                .and_then(|a| a.first().copied())
                .is_some_and(|arg| self.given_arg_implies(arg, target, 0))
        })
    }

    fn given_arg_implies(&self, given: &Type, target: &Type, depth: usize) -> bool {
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
                .any(|item| self.given_arg_implies(item, target, depth + 1)),
            Type::Record(row) | Type::Row(row) => {
                row.entries.iter().any(|(elem, slot)| {
                    matches!(elem, Elem::Named(_))
                        && self.given_arg_implies(slot_parts(slot).1, target, depth + 1)
                }) || row
                    .tail
                    .as_deref()
                    .is_some_and(|tail| self.given_arg_implies(tail, target, depth + 1))
            }
            _ => false,
        }
    }

    fn check_row_ownership(
        &mut self,
        row: &Row,
        givens: &Givens,
        class: Lang,
        seen: &mut Vec<(String, String)>,
        depth: usize,
        owner: &Type,
    ) -> Outcome {
        let mut stuck = false;
        for (elem, slot) in &row.entries {
            if !matches!(elem, Elem::Named(_)) {
                continue;
            }
            let (_, inner) = slot_parts(slot);
            match self.check_ownership(inner, givens, class, seen, depth) {
                Outcome::Solved(_) => {}
                Outcome::Stuck => stuck = true,
                other => return other,
            }
        }
        if let Some(tail) = &row.tail {
            match self.check_ownership(tail, givens, class, seen, depth) {
                Outcome::Solved(_) => {}
                Outcome::Stuck => stuck = true,
                other => return other,
            }
        }
        if stuck {
            Outcome::Stuck
        } else {
            self.solved_ownership(owner, class)
        }
    }

    fn check_ownership_all(
        &mut self,
        items: &[Type],
        givens: &Givens,
        class: Lang,
        seen: &mut Vec<(String, String)>,
        depth: usize,
        owner: &Type,
    ) -> Outcome {
        let mut stuck = false;
        for item in items {
            match self.check_ownership(item, givens, class, seen, depth) {
                Outcome::Solved(_) => {}
                Outcome::Stuck => stuck = true,
                other => return other,
            }
        }
        if stuck {
            Outcome::Stuck
        } else {
            self.solved_ownership(owner, class)
        }
    }

    #[allow(clippy::too_many_lines)]
    fn check_nominal_ownership(
        &mut self,
        ty: &Type,
        givens: &Givens,
        class: Lang,
        seen: &mut Vec<(String, String)>,
        depth: usize,
    ) -> Outcome {
        let needed = Type::app(Type::lang(class), ty.clone());
        let (head, args) = ty.spine();
        if matches!(head, Type::Meta(_)) {
            return Outcome::Stuck;
        }
        let Type::Con { module, name } = head else {
            if matches!(head, Type::Skolem(_) | Type::Var(_))
                && self.givens_imply_ownership(givens, class, head)
            {
                let check_args = if let Type::Skolem(id) = head
                    && let Some((_, kind)) = self
                        .cx
                        .regions
                        .rigid_kinds
                        .iter()
                        .rev()
                        .find(|(s, _)| s == id)
                {
                    Self::ownership_kinded_args(kind, &args)
                } else {
                    args.iter().map(|a| (*a).clone()).collect()
                };
                return self.check_ownership_all(&check_args, givens, class, seen, depth + 1, ty);
            }
            return if has_metas(ty) {
                Outcome::Stuck
            } else {
                Outcome::Missing(needed, None)
            };
        };
        if module == "Prelude"
            && name == "Module"
            && let [
                Type::Con {
                    module: cm,
                    name: cn,
                },
            ] = args[..]
        {
            return self.check_packed_module_ownership((cm, cn), ty, givens, class, seen, depth);
        }
        let Some(def) = self.env.type_def(module, name).cloned() else {
            return self.solved_ownership(ty, class);
        };
        if class == Lang::Dup && !def.ownership.allows_dup() {
            return Outcome::Missing(
                needed,
                Some(format!(
                    "`{name}` is declared `{}` and cannot be duplicated",
                    ownership_label(def.ownership)
                )),
            );
        }
        if class == Lang::Discard && !def.ownership.allows_discard() {
            return Outcome::Missing(
                needed,
                Some(format!(
                    "`{name}` is declared `linear` and cannot be implicitly discarded"
                )),
            );
        }
        let head_key = (module.clone(), name.clone());
        if seen.contains(&head_key) {
            let type_args = Self::ownership_kinded_args(&def.kind, &args);
            return self.check_ownership_all(&type_args, givens, class, seen, depth + 1, ty);
        }
        seen.push(head_key);
        let outcome = match def.typing() {
            Form::Adt { constructors, .. } => {
                self.check_adt_ownership((module, constructors), ty, givens, class, seen, depth)
            }
            Form::Alias { params, body, .. } => {
                let subst: Vec<(String, Type)> = params
                    .iter()
                    .cloned()
                    .zip(args.iter().map(|a| (*a).clone()))
                    .collect();
                let expanded = body.substitute(&subst);
                if args.len() < params.len() {
                    let mut local_givens = givens.to_vec();
                    let mut cur = &def.kind;
                    for (i, param) in params.iter().enumerate() {
                        let param_kind = match cur {
                            Kind::Arrow(k, rest) => {
                                cur = rest;
                                k.as_ref()
                            }
                            _ => &Kind::Type,
                        };
                        if i >= args.len() && kind_supports_ownership(param_kind) {
                            let c = Type::app(Type::lang(class), Type::Var(param.clone()));
                            let shown = self.show_exact(&c);
                            local_givens.push((c, Dict::Given(shown)));
                        }
                    }
                    self.check_ownership(&expanded, &local_givens, class, seen, depth + 1)
                } else {
                    self.check_ownership(&expanded, givens, class, seen, depth + 1)
                }
            }
            Form::TypeLet { .. } => {
                let reduced = self.whnf_captured(ty).0;
                if reduced == *ty {
                    self.solved_ownership(ty, class)
                } else {
                    self.check_ownership(&reduced, givens, class, seen, depth + 1)
                }
            }
            Form::Nominal { .. } | Form::Error => {
                let type_args = Self::ownership_kinded_args(&def.kind, &args);
                self.check_ownership_all(&type_args, givens, class, seen, depth + 1, ty)
            }
            _ => self.solved_ownership(ty, class),
        };
        seen.pop();
        outcome
    }

    fn ownership_kinded_args(kind: &Kind, args: &[&Type]) -> Vec<Type> {
        let mut out = Vec::new();
        let mut cur = kind;
        for arg in args {
            let Kind::Arrow(param, rest) = cur else {
                break;
            };
            if kind_supports_ownership(param) {
                out.push((*arg).clone());
            }
            cur = rest;
        }
        out
    }

    pub(super) fn check_adt_ownership(
        &mut self,
        (module, constructors): (&str, &[String]),
        ty: &Type,
        givens: &Givens,
        class: Lang,
        seen: &mut Vec<(String, String)>,
        depth: usize,
    ) -> Outcome {
        let mut stuck = false;
        for ctor in constructors {
            let entity = Entity {
                module: module.to_owned(),
                namespace: Namespace::Constructor,
                name: ctor.clone(),
            };
            let Some(scheme) = self.env.value(&entity).cloned() else {
                continue;
            };
            let (vars, constraints, body) = match scheme {
                Type::Forall {
                    vars,
                    constraints,
                    body,
                } => (vars, constraints, *body),
                body => (Vec::new(), Vec::new(), body),
            };
            let result = built(&body);
            let mut subst = Subst::new();
            match match_type(result, ty, &mut subst) {
                Match::No => continue,
                Match::Unknown => {
                    stuck = true;
                    continue;
                }
                Match::Yes => {}
            }
            let mut local_givens: Vec<(Type, Dict)> = givens.to_vec();
            for c in &constraints {
                let sub = c.substitute(&subst);
                let shown = self.show_exact(&sub);
                local_givens.push((sub, Dict::Given(shown)));
            }
            for v in &vars {
                if kind_supports_ownership(&v.kind) && !subst.iter().any(|(n, _)| n == &v.name) {
                    let var_ty = Type::Var(v.name.clone());
                    for g in binder_implicit_constraints(from_ref(v), &[var_ty]) {
                        let shown = self.show_exact(&g);
                        local_givens.push((g, Dict::Given(shown)));
                    }
                }
            }
            let fields = self.params_of(&body.substitute(&subst));
            for field in &fields {
                match self.check_ownership(field, &local_givens, class, seen, depth + 1) {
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

    fn check_packed_module_ownership(
        &mut self,
        (module, contract): (&str, &str),
        ty: &Type,
        givens: &Givens,
        class: Lang,
        seen: &mut Vec<(String, String)>,
        depth: usize,
    ) -> Outcome {
        let Some(Form::ModuleContract { requirements }) =
            self.env.type_def(module, contract).map(|d| d.form.clone())
        else {
            return self.solved_ownership(ty, class);
        };
        let mut stuck = false;
        for req in &requirements {
            if let ModuleRequirement::Value { ty: val_ty, .. } = req {
                match self.check_ownership(val_ty, givens, class, seen, depth + 1) {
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
}
