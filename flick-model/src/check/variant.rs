//! Constructor facts for immutable locals. A fact says nothing about fields.
use std::rc::Rc;

use super::Checker;
use crate::subst::binders;
use crate::syntax::{Con, Head, Name, Pat, Path, Term};
use crate::types::{Caps, Kind, Scheme, Type, Var};
use crate::variance::spine;

fn common(mut heads: impl Iterator<Item = Option<Rc<Con>>>) -> Option<Rc<Con>> {
    let first = heads.next()??;
    heads.all(|c| c.as_ref() == Some(&first)).then_some(first)
}

fn pattern_head(p: &Pat) -> Option<Rc<Con>> {
    match p {
        Pat::Con(c, _) => Some(c.clone()),
        Pat::As(inner, _) => pattern_head(inner),
        Pat::Or(parts) => common(parts.iter().map(pattern_head)),
        _ => None,
    }
}

fn aliases_subject(p: &Pat, name: &Name) -> bool {
    match p {
        Pat::As(inner, x) => x == name || aliases_subject(inner, name),
        Pat::Or(parts) => parts.iter().all(|p| aliases_subject(p, name)),
        _ => false,
    }
}

impl Checker<'_> {
    fn local_index(&self, x: &Name) -> Option<usize> {
        self.locals.iter().rposition(|(name, _)| name == x)
    }

    fn variant_of(&self, e: &Term, shadowed: &mut Vec<Name>) -> Option<Rc<Con>> {
        match e {
            Term::Var(x) if !shadowed.contains(x) => {
                let i = self.local_index(x)?;
                self.variants
                    .iter()
                    .rev()
                    .find(|(j, _)| *j == i)
                    .map(|(_, c)| c.clone())
            }
            Term::Match(_, arms) => common(arms.iter().map(|arm| {
                // Arm bindings are out of scope when joining the result heads.
                let saved = shadowed.len();
                binders(&arm.pat, shadowed);
                let result = self.variant_of(&arm.body, shadowed);
                shadowed.truncate(saved);
                result
            })),
            Term::App(..) | Term::Apply(..) => {
                let mut head = e;
                let mut n = 0;
                while let Term::App(f, _) = head {
                    head = f;
                    n += 1;
                }
                let Term::Apply(Head::Con(c), args) = head else {
                    return None;
                };
                (n + args.len() == c.arity).then(|| c.clone())
            }
            _ => None,
        }
    }

    fn ordinary_variant(&self, c: &Con, t: &Type) -> bool {
        c.dicts == 0
            && !self.decls.errors.contains(&c.ty)
            && spine(&self.resolve(t)).is_some_and(|(path, _)| path == &c.ty)
            && self.decls.variants.get(&c.ty).is_some_and(|vs| {
                vs.len() > 1 && vs.iter().any(|(x, n)| x == &c.name && *n == c.arity)
            })
            && self
                .decls
                .constructors
                .get(&Path::new(&c.ty.module, &c.name))
                .is_some_and(|s| !indexed(s))
    }

    pub(super) fn known_variant(&self, e: &Term, t: &Type) -> Option<Rc<Con>> {
        self.variant_of(e, &mut Vec::new())
            .filter(|c| self.ordinary_variant(c, t))
    }

    /// The subject is resolved before the pattern binds its own names.
    pub(super) fn refine_arm(&mut self, e: &Term, t: &Type, pat: &Pat, bound: &[(Name, Type)]) {
        let Some(c) = pattern_head(pat).filter(|c| self.ordinary_variant(c, t)) else {
            return;
        };
        if let Term::Var(x) = e
            && let Some(i) = self.local_index(x)
        {
            self.variants.push((i, c.clone()));
        }
        for (i, (name, _)) in bound.iter().enumerate() {
            if aliases_subject(pat, name) {
                self.variants.push((self.locals.len() + i, c.clone()));
            }
        }
    }
}

/// Whether a constructor of this scheme is one of a GADT: it builds other
/// than `T ᾱ` over its first variables, or holds a dictionary.
pub(super) fn indexed(s: &Scheme) -> bool {
    let mut t = &s.body;
    while let Type::Fun(p, _, r) = t {
        if matches!(**p, Type::Dict(..)) {
            return true;
        }
        t = r;
    }
    if let Type::Captured(inner, _) | Type::Bounded(inner, _) = t {
        t = inner;
    }
    let mut args = Vec::new();
    while let Type::App(h, a) = t {
        args.push(a);
        t = h;
    }
    args.reverse();
    let plain = args.len() <= s.vars.len()
        && args.iter().zip(&s.vars).all(|(a, (n, _))| match &***a {
            Type::Var(Var::Named(x)) => x == n,
            Type::Caps(c) => *c == Caps::var(Var::Named(n.clone())),
            _ => false,
        });
    !plain
        || s.vars[args.len().min(s.vars.len())..]
            .iter()
            .any(|(_, k)| *k != Kind::Captures)
}
