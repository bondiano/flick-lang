//! `F ā ≡ F b̄` of two calls that wait, by congruence: `ā ≡ b̄` once each
//! argument is reduced (`docs/formal/type-level.md`, Conversion 3). A stuck
//! expression is congruent in its parts under the values of its scope; a
//! binder opens both sides with one new rigid variable.

use std::cell::RefCell;
use std::iter;
use std::mem::discriminant;
use std::rc::Rc;

use super::reduce::{Reducer, suspend};
use super::{Expr, Fun, Pat, Stop};
use crate::check::map_type_children;
use crate::syntax::Path;
use crate::types::{Type, Var};

/// An expression as its form, what labels the form, its patterns, and its
/// parts, each with the number of names bound in it.
struct Taken {
    label: String,
    pats: Vec<Pat>,
    parts: Vec<(Expr, usize)>,
}

impl Reducer<'_> {
    /// Whether two waiting calls are the same call.
    pub(crate) fn same_call(&self, a: &Type, b: &Type) -> Result<bool, Stop> {
        let (Type::Stuck(f, xs), Type::Stuck(g, ys)) = (a, b) else {
            return Ok(false);
        };
        if xs.len() != ys.len() || !self.same_fun(f, g)? {
            return Ok(false);
        }
        self.all_convert(xs, ys)
    }

    fn all_convert(&self, xs: &[Type], ys: &[Type]) -> Result<bool, Stop> {
        for (x, y) in xs.iter().zip(ys) {
            if !self.converts(x, y)? {
                return Ok(false);
            }
        }
        Ok(xs.len() == ys.len())
    }

    /// `a ≡ b` by their normal forms; a type outside the domain of a
    /// primitive has none and stands for itself.
    fn converts(&self, a: &Type, b: &Type) -> Result<bool, Stop> {
        if a == b {
            return Ok(true);
        }
        let normal = |t: &Type| match self.normal(t) {
            Err(Stop::Domain(_) | Stop::Limit(_)) => Ok(t.clone()),
            normal => normal,
        };
        self.nested(|| self.same_form(&normal(a)?, &normal(b)?))
    }

    fn same_form(&self, a: &Type, b: &Type) -> Result<bool, Stop> {
        if a == b {
            return Ok(true);
        }
        if matches!((a, b), (Type::Stuck(..), Type::Stuck(..))) {
            return self.same_call(a, b);
        }
        let ((a, xs), (b, ys)) = (children(a), children(b));
        Ok(a == b && self.all_convert(&xs, &ys)?)
    }

    fn same_fun(&self, f: &Fun, g: &Fun) -> Result<bool, Stop> {
        match (f, g) {
            (Fun::Thunk(e, env), Fun::Thunk(e2, env2)) => self.same_expr((e, env), (e2, env2)),
            (Fun::Closure(l, env), Fun::Closure(l2, env2)) => {
                self.same_expr((&Expr::Lam(l.clone()), env), (&Expr::Lam(l2.clone()), env2))
            }
            _ => Ok(f == g),
        }
    }

    fn same_expr(&self, (a, d): (&Expr, &[Type]), (b, e): (&Expr, &[Type])) -> Result<bool, Stop> {
        let (Some(x), Some(y)) = (taken(a), taken(b)) else {
            return Ok(false);
        };
        if discriminant(a) != discriminant(b)
            || x.label != y.label
            || x.pats != y.pats
            || x.parts.len() != y.parts.len()
        {
            return Ok(false);
        }
        for ((x, binds), (y, _)) in x.parts.iter().zip(&y.parts) {
            let new = |i| Type::Var(Var::Named(format!("\\{}.{i}", self.level()).into()));
            let opened: Vec<Type> = (0..*binds).map(new).collect();
            let x = suspend(x, &[d, &opened].concat());
            let y = suspend(y, &[e, &opened].concat());
            if !self.converts(&x, &y)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// `t` with its children cut out, and the children.
fn children(t: &Type) -> (Type, Vec<Type>) {
    let cut = RefCell::new(Vec::new());
    let shape = map_type_children(
        t,
        &|child| {
            cut.borrow_mut().push(child.clone());
            Type::Tuple(Rc::from([]))
        },
        &Path::clone,
    );
    (shape, cut.into_inner())
}

/// `None` for a value at hand and for data, whose parts wait on their own.
fn taken(e: &Expr) -> Option<Taken> {
    let part = |e: &Expr| (e.clone(), 0);
    let plain = |label: String, parts: Vec<(Expr, usize)>| Taken {
        label,
        pats: Vec::new(),
        parts,
    };
    Some(match e {
        Expr::Lam(lam) => Taken {
            pats: vec![lam.pat.clone()],
            parts: vec![(lam.body.clone(), lam.pat.binds())],
            label: String::new(),
        },
        Expr::App(f, a) => plain(String::new(), vec![part(f), part(a)]),
        Expr::If(c, yes, no) => plain(String::new(), vec![part(c), part(yes), part(no)]),
        Expr::Local(bound, value, rest) => Taken {
            label: String::new(),
            pats: vec![bound.clone()],
            parts: vec![part(value), ((**rest).clone(), bound.binds())],
        },
        Expr::Match(subject, arms) => Taken {
            label: String::new(),
            pats: arms.iter().map(|(p, _)| p.clone()).collect(),
            parts: iter::once(part(subject))
                .chain(arms.iter().map(|(p, body)| (body.clone(), p.binds())))
                .collect(),
        },
        Expr::Op(op, a, b, kind) => plain(format!("{op:?} {kind}"), vec![part(a), part(b)]),
        Expr::Union(a, b) => plain(String::new(), vec![part(a), part(b)]),
        Expr::Without(row, gone) => plain(format!("{gone:?}"), vec![part(row)]),
        Expr::Eff(r, e, a) => plain(String::new(), vec![part(r), part(e), part(a)]),
        // a template whose row waits
        Expr::Ty(t, names) => plain(
            format!(
                "{t:?} {:?}",
                names.iter().map(|(n, _)| n).collect::<Vec<_>>()
            ),
            names.iter().map(|(_, i)| (Expr::Var(*i), 0)).collect(),
        ),
        Expr::Var(_) | Expr::Let(_) | Expr::Builtin(_) | Expr::Tuple(_) | Expr::List(_) => {
            return None;
        }
    })
}
