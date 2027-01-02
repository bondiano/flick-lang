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

/// The constructor that the application `e` saturates.
fn built(e: &Term) -> Option<Rc<Con>> {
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

impl Checker<'_> {
    fn local_index(&self, x: &Name) -> Option<usize> {
        self.locals.iter().rposition(|(name, _)| name == x)
    }

    fn local_variant(&self, x: &Name) -> Option<Rc<Con>> {
        let i = self.local_index(x)?;
        let (_, c) = self.variants.iter().rfind(|(j, _)| *j == i)?;
        Some(c.clone())
    }

    /// What `e` builds. `inner` holds the names bound between the locals and
    /// `e`, with what each of them builds.
    fn variant_of(
        &self,
        mut e: &Term,
        inner: &mut Vec<(Name, Option<Rc<Con>>)>,
    ) -> Option<Rc<Con>> {
        let outer = inner.len();
        // a loop, as a block has as many `let`s as it likes
        while let Term::Let(x, _, value, body) | Term::LetRec(x, _, value, body) = e {
            let known = self.variant_of(value, inner);
            inner.push((x.clone(), known));
            e = body;
        }
        let known = match e {
            Term::Var(x) => {
                if let Some((_, known)) = inner.iter().rfind(|(y, _)| y == x) {
                    known.clone()
                } else {
                    self.local_variant(x)
                }
            }
            Term::Match(_, arms) => common(arms.iter().map(|arm| {
                // Arm bindings are out of scope when joining the result heads.
                let saved = inner.len();
                let head = pattern_head(&arm.pat);
                let mut names = Vec::new();
                binders(&arm.pat, &mut names);
                inner.extend(names.into_iter().map(|x| {
                    let whole = aliases_subject(&arm.pat, &x);
                    (x, head.clone().filter(|_| whole))
                }));
                let result = self.variant_of(&arm.body, inner);
                inner.truncate(saved);
                result
            })),
            Term::App(..) | Term::Apply(..) => built(e),
            _ => None,
        };
        inner.truncate(outer);
        known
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
