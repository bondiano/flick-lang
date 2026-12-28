//! Whole-value bounds on generic data and constructor fields.

use super::{Unfold, leave_alias};
use crate::iface::{Entity, Namespace};
use crate::types::Checker;
use crate::types::ConName;
use crate::types::Elem;
use crate::types::Elided;
use crate::types::env::{Form, TypeDef};
use crate::types::gadt::refine::Refined;
use crate::types::gadt::scheme::{built, is_hidden_captures, is_indexed};
use crate::types::kinds::Kind;
use crate::types::lang::Lang;
use crate::types::ty::{Index, Norm, Type};

/// The primitive types, which hold no captures.
const SCALARS: [Lang; 15] = [
    Lang::Int,
    Lang::Int8,
    Lang::Int16,
    Lang::Int64,
    Lang::UInt8,
    Lang::UInt16,
    Lang::UInt32,
    Lang::UInt64,
    Lang::Float,
    Lang::Float32,
    Lang::BigInt,
    Lang::String,
    Lang::Bool,
    Lang::Unit,
    Lang::Never,
];

impl Checker<'_> {
    pub fn bound_head(&self, t: &Type) -> Type {
        match self.qualified_head(t) {
            Type::Bounded { ty, .. } | Type::Captured { ty, .. } if self.holds_nothing(&ty) => {
                self.qualified_head(&ty)
            }
            Type::Captured {
                ty,
                captures,
                value: true,
                ..
            } => {
                if self.hidden_fields(&ty, &mut Vec::new()) {
                    let value = matches!(
                        self.whnf(&ty).spine().0,
                        Type::Var(_) | Type::Meta(_) | Type::Skolem(_)
                    ) || self.has_computed_head(&ty);
                    Type::Captured {
                        ty,
                        captures,
                        value,
                        elided: Elided::default(),
                    }
                } else {
                    *ty
                }
            }
            other => other,
        }
    }

    /// At a value boundary, parameter-only data has no hidden storage
    /// identity. Keep qualifiers inside type arguments invariant.
    pub fn value_bound(&self, t: Type) -> Type {
        match self.qualified_head(&t) {
            Type::Bounded { ty, .. } | Type::Captured { ty, .. } if self.scalar(&ty) => {
                self.qualified_head(&ty)
            }
            Type::Bounded { ty, captures } => Type::Bounded {
                ty: Box::new(self.value_bound(*ty)),
                captures,
            },
            Type::Captured { ty, captures, .. } => {
                if self.hidden_fields(&ty, &mut Vec::new()) {
                    Type::Captured {
                        ty,
                        captures,
                        value: true,
                        elided: Elided::default(),
                    }
                } else {
                    Type::Bounded { ty, captures }
                }
            }
            _ => t,
        }
    }

    pub fn capture_identity(&self, t: &Type) -> Type {
        let mut t = self.bound_head(t);
        while let Type::Bounded { ty, .. } = t {
            t = self.bound_head(&ty);
        }
        t
    }

    /// `seen` holds the data types it has looked into and the aliases it is
    /// unfolding: one met again inside its own unfolding hides what its
    /// arguments hide.
    pub(super) fn hidden_fields(&self, t: &Type, seen: &mut Vec<(ConName, ConName)>) -> bool {
        self.fields_can_hide(t, seen, false)
    }

    /// Private storage also remains reachable through a constructor's erased
    /// existential parameters. Resource scopes continue to track actual use.
    pub(super) fn fields_can_hide(
        &self,
        t: &Type,
        seen: &mut Vec<(ConName, ConName)>,
        private: bool,
    ) -> bool {
        let unfold = self.enter_alias(t, seen);
        if matches!(unfold, Unfold::Again) {
            let observed = self.store.head(t);
            let (_, args) = observed.spine();
            return args.iter().any(|a| self.fields_can_hide(a, seen, private));
        }
        let hidden = self.hidden_unfolded(t, seen, private);
        leave_alias(seen, unfold);
        hidden
    }

    fn hidden_unfolded(&self, t: &Type, seen: &mut Vec<(ConName, ConName)>, private: bool) -> bool {
        let t = self.borrowed_head(t);
        match &*t {
            Type::Captured { ty, .. } | Type::Bounded { ty, .. } => {
                self.fields_can_hide(ty, seen, private)
            }
            Type::Fun { .. } => true,
            Type::Tuple(items) => items.iter().any(|t| self.fields_can_hide(t, seen, private)),
            Type::Record(row) => row
                .entries
                .iter()
                .any(|(_, t)| self.fields_can_hide(t, seen, private)),
            Type::Forall { body, .. } => self.fields_can_hide(body, seen, private),
            Type::Con { .. } | Type::App { .. } => {
                let (head, args) = t.spine();
                let Type::Con { module, name } = head else {
                    return true;
                };
                if head.is_lang(Lang::List) {
                    return args.iter().any(|t| self.fields_can_hide(t, seen, private));
                }
                if SCALARS.into_iter().any(|n| head.is_lang(n)) {
                    return false;
                }
                let Some(Form::Adt { constructors, .. }) =
                    self.env.type_def(module, name).map(TypeDef::typing)
                else {
                    return true;
                };
                if seen.iter().any(|(m, n)| m == module && n == name) {
                    return false;
                }
                seen.push((*module, *name));
                let ty_name = name;
                constructors.iter().any(|name| {
                    let entity = Entity {
                        module: module.to_string(),
                        namespace: Namespace::Constructor,
                        name: name.clone(),
                    };
                    let Some(scheme) = self.env.value(&entity) else {
                        return true;
                    };
                    let instantiated;
                    let mut current = match scheme {
                        // a GADT constructor over its own variables, as `t` instantiates them
                        Type::Forall { vars, body, .. } if is_indexed(scheme, module, ty_name) => {
                            let locals: Vec<_> = vars
                                .iter()
                                .filter(|v| !is_hidden_captures(v))
                                .cloned()
                                .collect();
                            match self.refine(&locals, built(body), &t) {
                                Refined::Impossible => return false,
                                Refined::Unifier { bound, .. } => {
                                    instantiated = body.substitute(&bound);
                                    // A constructor-local parameter appearing in a field but
                                    // absent from the result can package an arbitrary cell.
                                    let result = built(&instantiated);
                                    if private
                                        && locals.iter().any(|binder| {
                                            let var = Type::Var(binder.name.clone());
                                            !result.contains(&mut |t| *t == var)
                                                && instantiated.contains(&mut |t| *t == var)
                                        })
                                    {
                                        return true;
                                    }
                                    &instantiated
                                }
                                _ => body,
                            }
                        }
                        Type::Forall { vars, body, .. } if !args.is_empty() => {
                            let subst: Vec<_> = vars
                                .iter()
                                .zip(&args)
                                .map(|(var, arg)| (var.name.clone(), (**arg).clone()))
                                .collect();
                            instantiated = body.substitute(&subst);
                            &instantiated
                        }
                        _ => scheme,
                    };
                    while let Type::Forall { body, .. } = current {
                        current = body;
                    }
                    while let Type::Fun { param, result, .. } = current {
                        if self.fields_can_hide(param, seen, private) {
                            return true;
                        }
                        current = result;
                    }
                    false
                })
            }
            Type::Index(index) => self.index_can_hide(index, seen, private),
            _ => false,
        }
    }

    fn index_can_hide(
        &self,
        index: &Index,
        seen: &mut Vec<(ConName, ConName)>,
        private: bool,
    ) -> bool {
        match index {
            Index::Apply { .. } => true,
            Index::List(items) => items
                .iter()
                .any(|item| self.fields_can_hide(item, seen, private)),
            Index::Cons(head, tail) => {
                self.fields_can_hide(head, seen, private)
                    || self.fields_can_hide(tail, seen, private)
            }
            Index::Int(_) | Index::Char(_) | Index::Succ(_) => false,
        }
    }

    /// Preserve the private storage which a value may retain even when its
    /// public type hides its representation. Ordinary resource scopes still
    /// follow their use-based contract.
    pub(in crate::types) fn retain_storage<'t>(
        &self,
        ty: &Type,
        values: impl IntoIterator<Item = &'t Type>,
    ) -> Type {
        if self.cx.regions.storage_blocks.is_empty() || self.scalar(ty) {
            return ty.clone();
        }
        let mut captures = Norm::default();
        for value in values {
            self.collect_captures(value, &mut captures);
        }
        self.private_storage_bound(ty, captures)
            .unwrap_or_else(|| ty.clone())
    }

    pub(in crate::types) fn private_storage_bound(
        &self,
        ty: &Type,
        mut held: Norm,
    ) -> Option<Type> {
        self.filter_private_regions(&mut held);
        if held.entries.is_empty() || !self.fields_can_hide(ty, &mut Vec::new(), true) {
            return None;
        }
        let known = self.zonk(ty);
        held.entries
            .retain(|(_, region)| !known.contains(&mut |t| t == region));
        if held.entries.is_empty() {
            return None;
        }
        Some(Type::Bounded {
            ty: Box::new(ty.clone()),
            captures: Box::new(held.into_type()),
        })
    }

    pub fn data_value(&self, ty: &Type, captures: Norm) -> Type {
        Type::Bounded {
            ty: Box::new(ty.map_children(&mut |t| self.capture_identity(t))),
            captures: Box::new(captures.into_type()),
        }
    }

    pub(super) fn refinable_result(&self, result: &Type) -> bool {
        let (bare, captures) = self.whnf_captured(result);
        if super::HOLD_NOTHING
            .into_iter()
            .any(|n| bare.spine().0.is_lang(n))
        {
            return false;
        }
        if let Some(captures) = captures {
            return self
                .store
                .normalize(&captures)
                .entries
                .iter()
                .any(|(label, ty)| {
                    matches!(label, Elem::Capture(_))
                        && !matches!(
                            self.atom_kind(ty, &[]),
                            Some(Kind::Region | Kind::CaptureRow)
                        )
                });
        }
        matches!(bare, Type::Fun { .. })
            || bare.contains(&mut |ty| match ty {
                Type::Var(_) | Type::Skolem(_) => !self.is_region(ty, &[]),
                Type::Meta(_) => true,
                Type::Index(index) => matches!(**index, Index::Apply { .. }),
                _ => false,
            })
    }

    /// Comparing later stages must keep the callable's proven bound.
    pub(super) fn bounded_callable(&self, ty: Type, captures: &Type) -> Type {
        let Type::Fun {
            param_name,
            param,
            effects,
            stage,
            result,
        } = ty
        else {
            return ty;
        };
        // what a runtime step gives back its type says, as in an application
        if effects.is_some() || !stage.is_pure() || !self.refinable_result(&result) {
            return Type::Fun {
                param_name,
                param,
                effects,
                stage,
                result,
            };
        }
        let argument = self.captures_of(&param).into_type();
        let captures = self
            .store
            .normalize(&Type::Union(Box::new(captures.clone()), Box::new(argument)))
            .into_type();
        Type::Fun {
            param_name,
            param,
            effects,
            stage,
            result: Box::new(Type::Bounded {
                ty: result,
                captures: Box::new(captures),
            }),
        }
    }

    /// A projection refines an existing field; it never creates a new
    /// hidden closure environment in that field's complete type.
    pub fn data_field(&self, ty: &Type, captures: &Type) -> Type {
        if self.scalar(ty)
            || matches!(
                self.bound_head(ty),
                Type::Bounded { .. } | Type::Captured { .. }
            )
        {
            ty.clone()
        } else {
            Type::Bounded {
                ty: Box::new(ty.clone()),
                captures: Box::new(captures.clone()),
            }
        }
    }

    /// Constructor payloads and the constructed value share a capture
    /// bound, and so does what a function field returns.
    pub fn constructor_field(&self, ty: &Type, captures: &Type) -> Type {
        if self.scalar(ty) {
            return ty.clone();
        }
        let head = self.whnf(ty);
        if matches!(ty, Type::Captured { .. } | Type::Bounded { .. }) {
            return ty.clone();
        }
        if let Type::Forall {
            vars,
            constraints,
            body,
        } = ty
        {
            return Type::Forall {
                vars: vars.clone(),
                constraints: constraints.clone(),
                body: Box::new(self.constructor_field(body, captures)),
            };
        }
        let complete = matches!(head.spine().0, Type::Con { module, name }
            if matches!(self.env.type_def(module, name).map(|d| &d.form),
                Some(Form::Nominal { .. })));
        let ty = match ty {
            Type::Fun {
                param_name,
                param,
                effects,
                stage,
                result,
            } => {
                let bound = captures.clone();
                Type::Fun {
                    param_name: param_name.clone(),
                    param: param.clone(),
                    effects: effects.clone(),
                    stage: *stage,
                    result: Box::new(self.constructor_field(result, &bound)),
                }
            }
            other => other.clone(),
        };
        if complete || matches!(ty, Type::Var(_) | Type::Skolem(_) | Type::Meta(_)) {
            Type::Bounded {
                ty: Box::new(ty),
                captures: Box::new(captures.clone()),
            }
        } else {
            Type::Captured {
                ty: Box::new(ty),
                captures: Box::new(captures.clone()),
                value: false,
                elided: Elided::default(),
            }
        }
    }
}

impl Checker<'_> {
    /// Whether a variable of `kind` can stand for a type, region, capture row,
    /// error row, or index value carrying one.
    pub(super) fn kind_can_hold_capture(&self, kind: &Kind) -> bool {
        self.kind_holds_capture(kind, &[], &mut Vec::new())
    }

    fn kind_holds_capture(
        &self,
        kind: &Kind,
        env: &[(String, Kind)],
        seen: &mut Vec<(ConName, ConName)>,
    ) -> bool {
        let kind = self.kinds.resolve(kind);
        match &kind {
            Kind::Var(v) => env
                .iter()
                .find(|(name, _)| name == v)
                .is_none_or(|(_, bound)| self.kind_holds_capture(bound, &[], seen)),
            Kind::Type
            | Kind::Region
            | Kind::CaptureRow
            | Kind::ErrorRow
            | Kind::Arrow(..)
            | Kind::Fun(..)
            | Kind::Meta(_) => true,
            Kind::ServiceRow
            | Kind::Symbol
            | Kind::Nat
            | Kind::Int
            | Kind::Char
            | Kind::Service
            | Kind::Constraint
            | Kind::Module => false,
            Kind::Row(inner) | Kind::List(inner) => self.kind_holds_capture(inner, env, seen),
            Kind::Tuple(parts) => parts
                .iter()
                .any(|part| self.kind_holds_capture(part, env, seen)),
            Kind::Named { .. } | Kind::App(..) => {
                let (head, args) = kind.spine();
                if args
                    .iter()
                    .any(|arg| self.kind_holds_capture(arg, env, seen))
                {
                    return true;
                }
                let Kind::Named { module, name } = head else {
                    return true;
                };
                if seen.iter().any(|(m, n)| m == module && n == name) {
                    return false;
                }
                let Some(Form::Kind {
                    params,
                    members,
                    member,
                }) = self.env.type_def(module, name).map(|d| &d.form)
                else {
                    return true;
                };
                seen.push((ConName::new(module), ConName::new(name)));
                let subst: Vec<(String, Kind)> = params
                    .iter()
                    .zip(args.iter())
                    .map(|((p, _), arg)| (p.clone(), (*arg).clone()))
                    .collect();
                let mut holds = false;
                for m in members {
                    let member_kind = if m == name {
                        member.clone()
                    } else {
                        self.env.type_def(module, m).map(|d| d.kind.clone())
                    };
                    let Some(mut cur) = member_kind else {
                        holds = true;
                        break;
                    };
                    while let Kind::Arrow(param, rest) | Kind::Fun(param, rest) = cur {
                        if self.kind_holds_capture(&param, &subst, seen) {
                            holds = true;
                            break;
                        }
                        cur = *rest;
                    }
                    if holds {
                        break;
                    }
                }
                seen.pop();
                holds
            }
        }
    }

    /// Whether `t` is a primitive value, which holds no captures; an integer
    /// literal's type is one before it is settled.
    pub(in crate::types) fn scalar(&self, t: &Type) -> bool {
        match &*self.borrowed_whnf(t) {
            Type::Meta(meta) => meta
                .inference_type_root()
                .is_some_and(|m| self.store.is_numeric(m)),
            t => SCALARS.into_iter().any(|item| t.is_lang(item)),
        }
    }
}
