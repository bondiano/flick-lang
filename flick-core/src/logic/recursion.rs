//! Structural recursion over a list. A definition that calls itself has a
//! value at every argument when one of its parameters gets shorter in each
//! call: the call passes there the rest of the list that a `match` of that
//! parameter gave, and lists are finite.

use std::iter::repeat;
use std::rc::Rc;

use super::term::{CONS, Def, LISTS, Pat, Term};

/// What a name of the body stands for.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Origin {
    Param(usize),
    /// The rest of the list parameter `i` is.
    Rest(usize),
    Other,
}

/// The parameter of `def` that every call of `def` in its `body` makes
/// shorter, or `None` when there is none. A `body` without such a call has
/// every parameter for it.
pub fn decreasing(def: &Def, body: &Term) -> Option<usize> {
    let mut scope = Vec::new();
    let mut at = body;
    while let Term::Lam(x, inner) = at {
        scope.push((x.clone(), Origin::Param(scope.len())));
        at = inner;
    }
    let mut walk = Walk {
        def,
        decreasing: (0..scope.len()).collect(),
        scope,
    };
    walk.term(at);
    walk.decreasing.first().copied()
}

struct Walk<'a> {
    def: &'a Def,
    scope: Vec<(Rc<str>, Origin)>,
    /// The parameters each call so far makes shorter.
    decreasing: Vec<usize>,
}

impl Walk<'_> {
    fn origin(&self, t: &Term) -> Origin {
        match t {
            Term::Var(x) => (self.scope.iter().rev())
                .find(|(n, _)| n == x)
                .map_or(Origin::Other, |(_, o)| *o),
            _ => Origin::Other,
        }
    }

    fn term(&mut self, t: &Term) {
        let (head, args) = spine(t);
        if let Term::Def(d) = head
            && **d == *self.def
        {
            let kept = |i: &usize| args.get(*i).map(|a| self.origin(a)) == Some(Origin::Rest(*i));
            self.decreasing = self.decreasing.iter().copied().filter(kept).collect();
        }
        for a in args {
            self.term(a);
        }
        match head {
            Term::Lam(x, b) => self.under(vec![(x.clone(), Origin::Other)], b),
            Term::Let(x, value, b) => {
                self.term(value);
                self.under(vec![(x.clone(), self.origin(value))], b);
            }
            Term::Match(s, arms) => {
                self.term(s);
                for arm in arms.iter() {
                    let mut names = Vec::new();
                    self.pattern(&arm.pat, Some(s), &mut names);
                    self.under(names, &arm.body);
                }
            }
            Term::Var(_) | Term::Lit(_) | Term::Con(_) | Term::Def(_) | Term::App(..) => {}
        }
    }

    fn under(&mut self, names: Vec<(Rc<str>, Origin)>, body: &Term) {
        let mark = self.scope.len();
        self.scope.extend(names);
        self.term(body);
        self.scope.truncate(mark);
    }

    /// The names `pat` binds when it matches `value`, where that is written.
    fn pattern(&self, pat: &Pat, value: Option<&Term>, out: &mut Vec<(Rc<str>, Origin)>) {
        let origin = value.map_or(Origin::Other, |v| self.origin(v));
        match pat {
            Pat::Wild | Pat::Lit(_) => {}
            Pat::Bind(x) => out.push((x.clone(), origin)),
            Pat::Con(c, fields) => {
                if let (Origin::Param(i), [first, Pat::Bind(rest)]) = (origin, &fields[..])
                    && c.module == LISTS
                    && c.name == CONS
                {
                    self.pattern(first, None, out);
                    out.push((rest.clone(), Origin::Rest(i)));
                    return;
                }
                // the elements of a tuple matched as it is written
                let parts = match value.map(spine) {
                    Some((Term::Con(d), args)) if d == c => args,
                    _ => Vec::new(),
                };
                let parts = parts.into_iter().map(Some).chain(repeat(None));
                (fields.iter().zip(parts)).for_each(|(f, v)| self.pattern(f, v, out));
            }
        }
    }
}

/// What `t` applies, and to which arguments.
pub fn spine(t: &Term) -> (&Term, Vec<&Term>) {
    let (mut head, mut args) = (t, Vec::new());
    while let Term::App(f, a) = head {
        args.push(&**a);
        head = f;
    }
    args.reverse();
    (head, args)
}
