//! Capabilities of named types: the language's own, those derived from
//! constructors or an alias body, and the contracts of opaque types.

use std::slice::from_ref;

use super::{CLASSES, Runs, Shown, Verdict, Walk, class_name, kind_supports_capability};

/// How many named types one derivation may unfold. An argument that grows
/// on every level, as in `Nest (List a)`, makes a new type to unfold each
/// time, so such a type fails once the budget is spent.
const MAX_UNFOLDS: usize = 1024;

/// How many parts the named types of one derivation may have together. An
/// argument that doubles on every level, as in `Nest (a, a)`, grows past any
/// use of it long before `MAX_UNFOLDS` levels.
const MAX_PARTS: usize = 1 << 16;
use crate::iface::{Entity, Namespace};
use crate::types::Checker;
use crate::types::classes::Dict;
use crate::types::classes::has_metas;
use crate::types::classes::matching::{Match, Subst, match_type};
use crate::types::classes::ownership::{
    binder_implicit_constraints, kind_supports_ownership, ownership_label,
};
use crate::types::classes::solve::Givens;
use crate::types::env::{CapabilityContract, Form, TypeDef};
use crate::types::gadt::scheme::built;
use crate::types::kinds::Kind;
use crate::types::lang::{self, Lang};
use crate::types::regions::owner_entry;
use crate::types::ty::{Row, Type};

/// The language's types whose values hold no storage at all.
pub(super) const PLAIN: [Lang; 17] = [
    Lang::Unit,
    Lang::Never,
    Lang::Bool,
    Lang::Int,
    Lang::Float,
    Lang::BigInt,
    Lang::Int8,
    Lang::Int16,
    Lang::Int64,
    Lang::UInt8,
    Lang::UInt16,
    Lang::UInt32,
    Lang::UInt64,
    Lang::Float32,
    Lang::String,
    // a function without captures
    Lang::FuncRef,
    Lang::ServiceTag,
];

/// The language's types made only of their arguments.
const CONTAINERS: [Lang; 2] = [Lang::List, Lang::Redacted];

/// The language's types that run code they captured.
const COMPUTATIONS: [Lang; 3] = [Lang::Eff, Lang::Lazy, Lang::Seq];

impl Checker<'_> {
    pub(super) fn nominal_capability(
        &self,
        ty: &Type,
        givens: &Givens,
        walk: &mut Walk,
        depth: usize,
    ) -> Verdict {
        let (head, args) = ty.spine();
        let Type::Con { module, name } = head else {
            return self.applied_variable(head, &args, ty, givens, walk, depth);
        };
        let class = walk.class;
        let item = |items: &[Lang]| items.iter().any(|&item| lang::is(item, module, name));
        if item(&PLAIN) {
            return Verdict::Holds;
        }
        if item(&CONTAINERS) {
            let all: Vec<usize> = (0..args.len()).collect();
            return self.arguments(name, &args, &all, givens, walk, depth);
        }
        let shown = || self.show(ty);
        if lang::is(Lang::Ref, module, name) {
            return walk.part(&shown, "is a cell that other bindings can alias");
        }
        if lang::is(Lang::LocalStorage, module, name) {
            return walk.part(&shown, "is storage of a `mut` block");
        }
        if lang::is(Lang::OwnedStorage, module, name) {
            return self.owned_capability(&shown, &args, givens, walk, depth);
        }
        if item(&COMPUTATIONS) {
            let lazy = lang::is(Lang::Lazy, module, name);
            return self.computation_capability((name, &shown, lazy), &args, givens, walk, depth);
        }
        if lang::is(Lang::Once, module, name) {
            if class == Lang::Share {
                return walk.part(&shown, "runs once and cannot be duplicated");
            }
            return args.first().map_or(Verdict::Holds, |f| {
                self.capability(f, givens, walk, depth + 1)
            });
        }
        if module == lang::prelude() && name == "Module" {
            return Self::captured_code(&shown, Runs::Module, walk);
        }
        let Some(def) = self.env.type_def(module, name) else {
            return no_contract(&shown, walk);
        };
        if class == Lang::Share && !def.ownership.allows_dup() {
            let what = format!(
                "is declared `{}` and cannot be duplicated",
                ownership_label(def.ownership)
            );
            return walk.part(&shown, &what);
        }
        // the same type under the same class: assumed while it is unfolded
        if walk.seen.iter().any(|(t, c)| t == ty && *c == class) {
            return Verdict::Holds;
        }
        walk.unfolds += 1;
        let outgrown = ty.contains(&mut |_| {
            walk.parts += 1;
            walk.parts > MAX_PARTS
        });
        if outgrown || walk.unfolds > MAX_UNFOLDS {
            return Verdict::too_large();
        }
        walk.seen.push((ty.clone(), class));
        let covered = (walk.covering.as_ref()).is_some_and(|(m, n)| m == module && n == name);
        let form = if covered { &def.form } else { def.typing() };
        let verdict = match form {
            Form::Adt { constructors, .. } => {
                self.constructors_capability((module, constructors), ty, givens, walk, depth)
            }
            Form::Error => {
                let ctor = Entity {
                    module: module.to_string(),
                    namespace: Namespace::Constructor,
                    name: name.to_string(),
                };
                if self.env.value(&ctor).is_some() {
                    let own = [name.to_string()];
                    self.constructors_capability((module, &own), ty, givens, walk, depth)
                } else {
                    self.contract_capability(def, (name, &shown), &args, givens, walk, depth)
                }
            }
            Form::Alias { params, body, .. } => {
                self.alias_capability(def, (params, body), &args, givens, walk, depth)
            }
            Form::TypeLet { .. } => {
                let reduced = self.whnf_captured(ty).0;
                if reduced == *ty {
                    walk.part(&shown, "does not reduce to a type")
                } else {
                    self.capability(&reduced, givens, walk, depth + 1)
                }
            }
            // its values keep functions, which a qualifier around it bounds
            Form::Nominal { hidden: true, .. } if class == Lang::DeepImmutable || !walk.bounded => {
                Self::captured_code(&shown, Runs::Keeps, walk)
            }
            Form::Nominal { .. } => {
                self.contract_capability(def, (name, &shown), &args, givens, walk, depth)
            }
            _ => no_contract(&shown, walk),
        };
        walk.seen.pop();
        verdict
    }

    /// The arguments at `indices`, each with the class of the walk.
    fn arguments(
        &self,
        name: &str,
        args: &[&Type],
        indices: &[usize],
        givens: &Givens,
        walk: &mut Walk,
        depth: usize,
    ) -> Verdict {
        let mut stuck = false;
        for &i in indices {
            let Some(arg) = args.get(i) else {
                continue;
            };
            walk.path.push(format!("argument {} of `{name}`", i + 1));
            let verdict = self.capability(arg, givens, walk, depth + 1);
            walk.path.pop();
            if let Some(fails) = verdict.failed(&mut stuck) {
                return fails;
            }
        }
        Verdict::settled(stuck)
    }

    /// A computation: what it captures is its qualifier, checked around it,
    /// and what it gives is its result and its errors. A lazy keeps one
    /// outcome for everyone who awaits it, so that outcome must be `Share`.
    fn computation_capability(
        &self,
        (name, shown, lazy): (&str, Shown<'_>, bool),
        args: &[&Type],
        givens: &Givens,
        walk: &mut Walk,
        depth: usize,
    ) -> Verdict {
        let class = walk.class;
        if class == Lang::DeepImmutable || !walk.bounded {
            return Self::captured_code(shown, Runs::Computation, walk);
        }
        if walk.reach.is_some() && !lazy {
            return Verdict::Holds;
        }
        let Some((result, rows)) = args.split_last() else {
            return Verdict::Holds;
        };
        walk.class = if lazy { Lang::Share } else { class };
        let mut stuck = false;
        let mut parts: Vec<(String, Type)> =
            vec![(format!("the result of `{name}`"), (*result).clone())];
        // the last row before the result is the error row; a service row is
        // needed again wherever the computation runs
        if let Some(errors) = rows.last().filter(|_| rows.len() == 2) {
            let row = self.store.normalize(errors);
            parts.extend(
                row.entries
                    .into_iter()
                    .map(|(elem, error)| (format!("error `{elem}` of `{name}`"), error)),
            );
            parts.extend(
                row.tails
                    .into_iter()
                    .map(|tail| (format!("the errors of `{name}`"), tail)),
            );
        }
        let mut verdict = Verdict::Holds;
        for (part, ty) in parts {
            walk.path.push(part);
            let v = self.capability(&ty, givens, walk, depth + 1);
            walk.path.pop();
            if let Some(fails) = v.failed(&mut stuck) {
                verdict = fails;
                break;
            }
        }
        walk.class = class;
        match verdict {
            Verdict::Holds => Verdict::settled(stuck),
            other => other,
        }
    }

    /// An exclusive owner moves with its contents and is never shared.
    fn owned_capability(
        &self,
        shown: Shown<'_>,
        args: &[&Type],
        givens: &Givens,
        walk: &mut Walk,
        depth: usize,
    ) -> Verdict {
        match walk.class {
            Lang::Send => {}
            Lang::Share => {
                return walk.part(
                    shown,
                    "is an exclusive owner, which moves but is never shared",
                );
            }
            _ => return walk.part(shown, "is mutable storage"),
        }
        let Some(payload) = args.first() else {
            return Verdict::Holds;
        };
        match self.whnf(payload) {
            Type::Record(row) => self.row_capability(&row, givens, walk, depth + 1, true, true),
            _ => self.capability(payload, givens, walk, depth + 1),
        }
    }

    /// A variable applied to arguments: a given for the variable covers
    /// every application whose arguments have the class too.
    fn applied_variable(
        &self,
        head: &Type,
        args: &[&Type],
        ty: &Type,
        givens: &Givens,
        walk: &mut Walk,
        depth: usize,
    ) -> Verdict {
        if matches!(head, Type::Error) || walk.counted(head) {
            return Verdict::Holds;
        }
        if matches!(head, Type::Meta(_)) {
            return Verdict::Stuck;
        }
        if matches!(head, Type::Skolem(_) | Type::Var(_))
            && self.givens_imply_capability(givens, walk.class, head)
        {
            let all: Vec<usize> = (0..args.len()).collect();
            let shown = self.show(head);
            return self.arguments(&shown, args, &all, givens, walk, depth);
        }
        if has_metas(ty) {
            Verdict::Stuck
        } else {
            self.unproven(ty, walk)
        }
    }

    /// Each constructor that can build `ty`, through every field.
    fn constructors_capability(
        &self,
        (module, constructors): (&str, &[String]),
        ty: &Type,
        givens: &Givens,
        walk: &mut Walk,
        depth: usize,
    ) -> Verdict {
        let mut stuck = false;
        for ctor in constructors {
            let entity = Entity {
                module: module.to_owned(),
                namespace: Namespace::Constructor,
                name: ctor.clone(),
            };
            let Some(scheme) = self.env.value(&entity) else {
                return walk.fails(format!(
                    "constructor `{ctor}` of `{}` is not visible here",
                    self.show(ty)
                ));
            };
            let (vars, constraints, body) = match scheme {
                Type::Forall {
                    vars,
                    constraints,
                    body,
                } => (vars.as_slice(), constraints.as_slice(), body.as_ref()),
                body => (&[][..], &[][..], body),
            };
            let mut subst = Subst::new();
            match match_type(built(body), ty, &mut subst) {
                Match::No => continue,
                Match::Unknown => {
                    stuck = true;
                    continue;
                }
                Match::Yes => {}
            }
            // what the fields capture is the row of the value, and a qualifier
            // around it was walked before its type: data with one holds none
            // beyond it, data without one may capture storage only its owner
            // may use (E1)
            let row = if walk.bounded {
                Type::empty_row()
            } else {
                Type::Row(Row::closed(vec![owner_entry()]))
            };
            for v in vars {
                if v.kind == Kind::CaptureRow && !subst.iter().any(|(n, _)| n == &v.name) {
                    subst.push((v.name.clone(), row.clone()));
                }
            }
            // a reach walk counts the variables of the walked type, never the
            // ones a constructor hides in its value
            if walk.reach.is_some() {
                for v in vars {
                    if !subst.iter().any(|(n, _)| n == &v.name) {
                        subst.push((v.name.clone(), Type::Var(format!("{}'hidden", v.name))));
                    }
                }
            }
            // a constructor's own variables have only the permissions their
            // binders give and the capabilities its constraints name
            let mut local = givens.to_vec();
            for c in constraints {
                let c = c.substitute(&subst);
                let shown = self.show_exact(&c);
                local.push((c, Dict::Given(shown)));
            }
            for v in vars {
                if kind_supports_ownership(&v.kind) && !subst.iter().any(|(n, _)| n == &v.name) {
                    let var = Type::Var(v.name.clone());
                    for g in binder_implicit_constraints(from_ref(v), &[var]) {
                        let shown = self.show_exact(&g);
                        local.push((g, Dict::Given(shown)));
                    }
                }
            }
            for (i, field) in self.params_of(&body.substitute(&subst)).iter().enumerate() {
                walk.path
                    .push(format!("constructor `{ctor}` field {}", i + 1));
                let verdict = self.capability(field, &local, walk, depth + 1);
                walk.path.pop();
                if let Some(fails) = verdict.failed(&mut stuck) {
                    return fails;
                }
            }
        }
        Verdict::settled(stuck)
    }

    /// An alias holds when its body does; parameters a partial application
    /// leaves out are assumed to have the class.
    fn alias_capability(
        &self,
        def: &TypeDef,
        (params, body): (&[String], &Type),
        args: &[&Type],
        givens: &Givens,
        walk: &mut Walk,
        depth: usize,
    ) -> Verdict {
        let subst: Vec<(String, Type)> = params
            .iter()
            .cloned()
            .zip(args.iter().map(|a| (*a).clone()))
            .collect();
        let expanded = body.substitute(&subst);
        if args.len() >= params.len() {
            return self.capability(&expanded, givens, walk, depth + 1);
        }
        let mut local = givens.to_vec();
        for i in kinded(&def.kind, params.len()) {
            if i >= args.len() {
                let c = Type::app(Type::lang(walk.class), Type::Var(params[i].clone()));
                let shown = self.show_exact(&c);
                local.push((c, Dict::Given(shown)));
            }
        }
        self.capability(&expanded, &local, walk, depth + 1)
    }

    /// A type without a visible body holds a class its module published,
    /// when its arguments have what the contract asks of them.
    fn contract_capability(
        &self,
        def: &TypeDef,
        (name, shown): (&str, Shown<'_>),
        args: &[&Type],
        givens: &Givens,
        walk: &mut Walk,
        depth: usize,
    ) -> Verdict {
        let class = walk.class;
        let Some(contract) = stronger_contract(def, class) else {
            return no_contract(shown, walk);
        };
        let mut stuck = false;
        for (index, required) in &contract.when {
            let Some(arg) = args.get(*index) else {
                continue;
            };
            let Some(need) = Lang::from_name(required).filter(|l| CLASSES.contains(l)) else {
                return no_contract(shown, walk);
            };
            walk.path
                .push(format!("argument {} of `{name}`", index + 1));
            walk.class = need;
            let verdict = self.capability(arg, givens, walk, depth + 1);
            walk.class = class;
            walk.path.pop();
            if let Some(fails) = verdict.failed(&mut stuck) {
                return fails;
            }
        }
        Verdict::settled(stuck)
    }
}

/// The indices among the first `count` parameters of a type of `kind` whose
/// kind has values that can hold storage.
pub(super) fn kinded(kind: &Kind, count: usize) -> Vec<usize> {
    let mut out = Vec::new();
    let mut cur = kind;
    for i in 0..count {
        let Kind::Arrow(param, rest) = cur else {
            break;
        };
        if kind_supports_capability(param) {
            out.push(i);
        }
        cur = rest;
    }
    out
}

/// The contract for `class`, or one for a class that implies it: a
/// `DeepImmutable` or `Share` value is `Send`, and a `DeepImmutable` value
/// that can be duplicated is `Share`.
fn stronger_contract(def: &TypeDef, class: Lang) -> Option<&CapabilityContract> {
    let implying: &[Lang] = match class {
        Lang::Send => &[Lang::Send, Lang::Share, Lang::DeepImmutable],
        Lang::Share => &[Lang::Share, Lang::DeepImmutable],
        _ => &[Lang::DeepImmutable],
    };
    implying
        .iter()
        .find_map(|c| def.capabilities.iter().find(|k| k.class == c.name()))
}

/// A type whose module published no contract for the class of the walk.
fn no_contract(shown: Shown<'_>, walk: &Walk) -> Verdict {
    let class = class_name(walk.class);
    walk.part(shown, &format!("publishes no `{class}` contract"))
}
