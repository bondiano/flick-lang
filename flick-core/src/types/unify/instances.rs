//! Instantiating and skolemizing checked schemes.

use crate::source::Span;
use crate::types::classes::ownership::binder_implicit_constraints;
use crate::types::kinds::Kind;
use crate::types::{Checker, Elem, ty::Type, type_let::outer_calls, typing::passes_dictionary};
use std::collections::HashSet;

impl Checker<'_> {
    /// Records the type variable elements of error rows in `t`, as the
    /// signature wrote them (`~t`), to check that each is an error type.
    fn error_elements(&mut self, t: &Type, span: Span) {
        let mut found = Vec::new();
        outer_calls(t, &mut |call| {
            self.indices.pending.push((call.clone(), span, None));
        });
        t.visit(&mut |t| {
            if let Type::Row(row) = t {
                let elements = row
                    .entries
                    .iter()
                    .filter(|(label, _)| matches!(label, Elem::Error(_)));
                found.extend(elements.map(|(_, element)| (element.clone(), span)));
            }
        });
        self.cx.regions.error_elements.extend(found);
    }

    pub fn instantiate(&mut self, t: &Type, span: Span) -> Type {
        self.instantiate_args(t, span).0
    }

    /// Instantiates outer `Forall` binders of `t`, returning both the
    /// instantiated type and `(kind, arg_type)` for each instantiated binder.
    pub fn instantiate_args(&mut self, t: &Type, span: Span) -> (Type, Vec<(Kind, Type)>) {
        match self.store.resolve(t) {
            Type::Captured {
                ty,
                captures,
                value,
                elided,
            } => {
                let (inner, args) = self.instantiate_args(&ty, span);
                (
                    Type::Captured {
                        ty: Box::new(inner),
                        captures,
                        value,
                        elided,
                    },
                    args,
                )
            }
            Type::Bounded { ty, captures } => {
                let (inner, args) = self.instantiate_args(&ty, span);
                (
                    Type::Bounded {
                        ty: Box::new(inner),
                        captures,
                    },
                    args,
                )
            }
            Type::Forall {
                vars,
                constraints,
                body,
            } => {
                let mut recorded = Vec::with_capacity(vars.len());
                let subst: Vec<(String, Type)> = vars
                    .iter()
                    .map(|v| {
                        let fresh = self.store.fresh_of(&v.kind);
                        recorded.push((v.kind.clone(), fresh.clone()));
                        (v.name.clone(), fresh)
                    })
                    .collect();
                for c in &constraints {
                    self.want(c.substitute(&subst), span);
                }
                let arg_types: Vec<Type> = recorded.iter().map(|(_, t)| t.clone()).collect();
                for c in binder_implicit_constraints(&vars, &arg_types) {
                    self.want(c, span);
                }
                let body = body.substitute(&subst);
                self.error_elements(&body, span);
                let (rest, more) = self.instantiate_args(&body, span);
                recorded.extend(more);
                (rest, recorded)
            }
            mut other => {
                if !self.cx.regions.rigid_kinds.is_empty() {
                    self.freshen_callback_regions(&mut other, span);
                }
                (other, Vec::new())
            }
        }
    }

    /// A callback's quantified region can have the same spelling as a caller's
    /// region. They are distinct skolems in the checker, but the IR binds regions
    /// by name. Rename the quantifier before checking the callback so both the
    /// instantiated arrow and the callback's operations use the fresh name.
    fn freshen_callback_regions(&self, ty: &mut Type, span: Span) {
        match ty {
            Type::Captured { ty, .. } | Type::Bounded { ty, .. } => {
                self.freshen_callback_regions(ty, span);
            }
            Type::Fun { param, result, .. } => {
                self.freshen_callback_regions(param, span);
                self.freshen_callback_regions(result, span);
            }
            Type::Forall {
                vars,
                constraints,
                body,
            } => {
                for var in vars {
                    // A pure intermediate lambda clears storage permissions, but
                    // the caller's region binder still encloses its lowered IR.
                    if var.kind == Kind::Region
                        && body.contains(&mut |part| {
                            matches!(
                                part,
                                Type::Fun { effects: Some(e), .. }
                                    if matches!(e.local_region(), Some(Type::Var(name)) if name == &var.name)
                            )
                        })
                        && self.cx.regions.rigid_kinds.iter().any(|(id, kind)| {
                            *kind == Kind::Region
                                && self.storage_region_name(&Type::Skolem(*id)) == var.name
                        })
                    {
                        let name = format!("{}@{}", var.name, span.start);
                        let subst = [(var.name.clone(), Type::Var(name.clone()))];
                        var.name = name;
                        for c in constraints.iter_mut() {
                            *c = c.substitute(&subst);
                        }
                        **body = body.substitute(&subst);
                    }
                }
            }
            _ => {}
        }
    }

    /// The name of the rigid variable for `name` bound with `constraints`:
    /// numbered when an assumption in scope that passes a dictionary uses it
    /// too, since code generation finds a dictionary by its constraint as shown.
    fn unshadowed(&self, name: &str, constraints: &[Type]) -> String {
        let is_var = |t: &Type| matches!(t, Type::Var(n) if n == name);
        if !constraints
            .iter()
            .any(|c| passes_dictionary(c) && c.contains(&mut |t| is_var(t)))
        {
            return name.to_owned();
        }
        let mut used = HashSet::new();
        for g in self.classes.givens.iter().filter(|g| passes_dictionary(g)) {
            g.visit(&mut |t| match t {
                Type::Var(n) => drop(used.insert(n.clone())),
                Type::Skolem(s) => drop(used.insert(self.store.skolem_name(*s).to_owned())),
                _ => {}
            });
        }
        if !used.contains(name) {
            return name.to_owned();
        }
        // `used` is finite: one of its length + 1 numbers is free
        (1..=used.len() + 1)
            .map(|i| format!("{name}{i}"))
            .find(|n| !used.contains(n))
            .expect("a free number")
    }

    /// The body of a polymorphic type with fresh skolems at the current
    /// level, the skolems by name, and its class constraints over them.
    pub fn skolemize(&mut self, t: &Type) -> (Type, Vec<(String, Type)>, Vec<Type>) {
        match self.store.resolve(t) {
            Type::Forall {
                vars,
                constraints,
                body,
            } => {
                let subst: Vec<(String, Type)> = vars
                    .iter()
                    .map(|v| {
                        let ty = self.store.skolem(&self.unshadowed(&v.name, &constraints));
                        if let Type::Skolem(s) = &ty {
                            self.cx.regions.rigid_kinds.push((*s, v.kind.clone()));
                        }
                        (v.name.clone(), ty)
                    })
                    .collect();
                let (body, mut more, mut givens) = self.skolemize(&body.substitute(&subst));
                let skolem_types: Vec<Type> = subst.iter().map(|(_, t)| t.clone()).collect();
                let implicit = binder_implicit_constraints(&vars, &skolem_types);
                more.splice(0..0, subst.iter().cloned());
                givens.splice(
                    0..0,
                    constraints
                        .iter()
                        .map(|c| c.substitute(&subst))
                        .chain(implicit),
                );
                (body, more, givens)
            }
            other => (other, Vec::new(), Vec::new()),
        }
    }
}
