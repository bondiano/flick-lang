//! The types and the names a checked type-level expression holds: what an
//! interface publishes with a body, and what a relocation renames in it.

use std::sync::Arc;

use super::Type;
use super::index::{Body, Ctor, Fun, Index, Lam, Pat, Term};

/// Calls `ty` on each type and `name` on each declaration a body names.
pub struct Visit<'a> {
    pub ty: &'a mut dyn FnMut(&Type),
    pub name: &'a mut dyn FnMut(&str, &str),
}

/// Rewrites each type and each declaration's module and name in place.
pub struct Rename<'a> {
    pub ty: &'a mut dyn FnMut(&mut Type),
    pub name: &'a mut dyn FnMut(&mut String, &mut String),
}

impl Body {
    pub fn visit(&self, v: &mut Visit<'_>) {
        self.params.iter().for_each(|p| p.visit(v));
        self.term.visit(v);
    }

    pub fn rename(&mut self, r: &mut Rename<'_>) {
        self.params.iter_mut().for_each(|p| p.rename(r));
        self.term.rename(r);
    }
}

impl Term {
    pub fn visit(&self, v: &mut Visit<'_>) {
        match self {
            Term::Var(_) | Term::Lit(_) | Term::Builtin(_) => {}
            Term::Let { module, name } => (v.name)(module, name),
            Term::Ty(ty, _) => (v.ty)(ty),
            Term::List(items) | Term::Tuple(items) => items.iter().for_each(|t| t.visit(v)),
            Term::Lam(lam) => lam_visit(lam, v),
            Term::App(f, a) => {
                f.visit(v);
                a.visit(v);
            }
            Term::If(c, t, e) => {
                c.visit(v);
                t.visit(v);
                e.visit(v);
            }
            Term::Match(scrutinee, arms) => {
                scrutinee.visit(v);
                for (pat, arm) in arms {
                    pat.visit(v);
                    arm.visit(v);
                }
            }
            Term::Local(pat, value, rest) => {
                pat.visit(v);
                value.visit(v);
                rest.visit(v);
            }
            // shortcut: the module of `Truth` a comparison builds is kept as written, until a relocated module defines a comparison over its own `Truth`
            Term::Op(_, a, b, _) => {
                a.visit(v);
                b.visit(v);
            }
        }
    }

    pub fn rename(&mut self, r: &mut Rename<'_>) {
        let each = |t: &mut Arc<Term>, r: &mut Rename<'_>| Arc::make_mut(t).rename(r);
        match self {
            Term::Var(_) | Term::Lit(_) | Term::Builtin(_) => {}
            Term::Let { module, name } => (r.name)(module, name),
            Term::Ty(ty, _) => (r.ty)(ty),
            Term::List(items) | Term::Tuple(items) => items.iter_mut().for_each(|t| t.rename(r)),
            Term::Lam(lam) => lam_rename(lam, r),
            Term::App(f, a) | Term::Op(_, f, a, _) => {
                each(f, r);
                each(a, r);
            }
            Term::If(c, t, e) => {
                each(c, r);
                each(t, r);
                each(e, r);
            }
            Term::Match(scrutinee, arms) => {
                each(scrutinee, r);
                for (pat, arm) in arms {
                    pat.rename(r);
                    arm.rename(r);
                }
            }
            Term::Local(pat, value, rest) => {
                pat.rename(r);
                each(value, r);
                each(rest, r);
            }
        }
    }
}

impl Pat {
    fn visit(&self, v: &mut Visit<'_>) {
        match self {
            Pat::Any | Pat::Var => {}
            Pat::Con(ctor, fields) => {
                if let Ctor::Member { module, name }
                | Ctor::Type { module, name }
                | Ctor::Let { module, name } = ctor
                {
                    (v.name)(module, name);
                }
                for field in fields {
                    field.visit(v);
                }
            }
            Pat::Or(alternatives) => alternatives.iter().for_each(|p| p.visit(v)),
        }
    }

    fn rename(&mut self, r: &mut Rename<'_>) {
        match self {
            Pat::Any | Pat::Var => {}
            Pat::Con(ctor, fields) => {
                if let Ctor::Member { module, name }
                | Ctor::Type { module, name }
                | Ctor::Let { module, name } = ctor
                {
                    (r.name)(module, name);
                }
                for field in fields {
                    field.rename(r);
                }
            }
            Pat::Or(alternatives) => alternatives.iter_mut().for_each(|p| p.rename(r)),
        }
    }
}

impl Index {
    /// What [`Index::for_each_type`] calls `ty` on, and also the types and
    /// names inside the body of a closure or a thunk.
    pub fn visit(&self, v: &mut Visit<'_>) {
        if let Index::Apply { fun, .. } = self {
            match fun {
                Fun::Let { module, name } => (v.name)(module, name),
                Fun::Closure { lam, .. } => lam_visit(lam, v),
                Fun::Thunk { term, .. } => term.visit(v),
                Fun::Builtin(_) => {}
            }
        }
        self.for_each_type(&mut *v.ty);
    }

    /// Renames what [`Index::visit`] visits; the types the index holds are
    /// left to `r.ty`.
    pub fn rename(&mut self, r: &mut Rename<'_>) {
        if let Index::Apply { fun, .. } = self {
            match fun {
                Fun::Let { module, name } => (r.name)(module, name),
                Fun::Closure { lam, .. } => lam_rename(lam, r),
                Fun::Thunk { term, .. } => Arc::make_mut(term).rename(r),
                Fun::Builtin(_) => {}
            }
        }
    }
}

fn lam_visit(lam: &Lam, v: &mut Visit<'_>) {
    lam.pat.visit(v);
    lam.body.visit(v);
}

fn lam_rename(lam: &mut Arc<Lam>, r: &mut Rename<'_>) {
    let lam = Arc::make_mut(lam);
    lam.pat.rename(r);
    lam.body.rename(r);
}
