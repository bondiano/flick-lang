//! The model's own check that the body of a `type let rec` may reduce:
//! every call of the function in it passes, at one parameter for all the
//! calls, a part a `match` took apart from that parameter, or the rest of a
//! symbol the primitive `Symbol.Uncons` gave. Each call then works on a
//! smaller finite value, so reduction ends. A call with fewer arguments
//! than the function takes is the function used as a value, which is
//! refused. flick-core checks the same rule on its checked terms
//! (`types/type_let/termination.rs`); the model is the independent side.

use std::cell::RefCell;

use flick_core::types::lang::{self, Lang};

use super::{Body, Expr, Pat};
use crate::check::map_type_children;
use crate::syntax::{Name, Path};
use crate::types::{Type, Var};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Size {
    Param(usize),
    Below(usize),
    Unknown,
}

/// Whether the body of the `type let rec` `path` may be kept to reduce.
pub fn admits(body: &Body, path: &Path) -> bool {
    let mut walk = Walk {
        path,
        arity: body.params.len(),
        env: Vec::new(),
        calls: Vec::new(),
        escapes: false,
    };
    for (p, pat) in body.params.iter().enumerate() {
        walk.bind(pat, Size::Param(p));
    }
    walk.expr(&body.expr);
    let smaller = |p: usize| walk.calls.iter().all(|call| call[p] == Size::Below(p));
    !walk.escapes && (walk.calls.is_empty() || (0..walk.arity).any(smaller))
}

struct Walk<'a> {
    path: &'a Path,
    arity: usize,
    env: Vec<Size>,
    /// What each call of the function passes, parameter by parameter.
    calls: Vec<Vec<Size>>,
    escapes: bool,
}

impl Walk<'_> {
    fn local(&self, i: u32) -> Size {
        let at = self.env.len().checked_sub(1 + i as usize);
        at.map_or(Size::Unknown, |k| self.env[k])
    }

    fn named(&self, var: &Name, names: &[(Name, u32)]) -> Size {
        let bound = names.iter().find(|(n, _)| n == var);
        bound.map_or(Size::Unknown, |(_, i)| self.local(*i))
    }

    fn bind(&mut self, pat: &Pat, size: Size) {
        let below = match size {
            Size::Param(p) | Size::Below(p) => Size::Below(p),
            Size::Unknown => Size::Unknown,
        };
        match pat {
            Pat::Var => self.env.push(size),
            Pat::Any | Pat::Zero | Pat::Lit(_) => {}
            Pat::Succ(inner) => self.bind(inner, below),
            Pat::Con(_, fields) | Pat::Tuple(fields) | Pat::Eff(fields) => {
                for field in fields {
                    self.bind(field, below);
                }
            }
        }
    }

    /// A call of the function itself with `args`.
    fn call(&mut self, args: &[Size]) {
        if args.len() < self.arity {
            self.escapes = true;
        } else {
            self.calls.push(args[..self.arity].to_vec());
        }
    }

    fn expr(&mut self, e: &Expr) {
        match e {
            Expr::Var(_) => {}
            Expr::Ty(t, names) => self.ty(t, names),
            Expr::If(c, yes, no) => {
                self.expr(c);
                self.expr(yes);
                self.expr(no);
            }
            Expr::Match(subject, arms) => {
                self.expr(subject);
                let size = match &**subject {
                    Expr::Var(i) => self.local(*i),
                    _ => Size::Unknown,
                };
                let uncons = self.uncons(subject);
                for (pat, arm) in arms {
                    let mark = self.env.len();
                    match uncons {
                        Some(p) => self.bind_uncons(pat, p),
                        None => self.bind(pat, size),
                    }
                    self.expr(arm);
                    self.env.truncate(mark);
                }
            }
            Expr::Call(fun, args) => {
                for a in args {
                    self.expr(a);
                }
                if fun == self.path {
                    let sizes: Vec<Size> = args
                        .iter()
                        .map(|a| match a {
                            Expr::Var(i) => self.local(*i),
                            _ => Size::Unknown,
                        })
                        .collect();
                    self.call(&sizes);
                }
            }
            Expr::Apply(head, args) => {
                self.expr(head);
                for a in args {
                    self.expr(a);
                }
            }
            Expr::Tuple(items) | Expr::List(items) => {
                for item in items {
                    self.expr(item);
                }
            }
            Expr::Union(a, b) | Expr::Op(_, a, b, _) => {
                self.expr(a);
                self.expr(b);
            }
            Expr::Eff(r, err, a) => {
                self.expr(r);
                self.expr(err);
                self.expr(a);
            }
            Expr::Succ(n) => self.expr(n),
        }
    }

    /// The parameter `subject` takes apart when it is `Symbol.Uncons` of a
    /// parameter or of a part of one.
    fn uncons(&self, subject: &Expr) -> Option<usize> {
        let Expr::Call(fun, args) = subject else {
            return None;
        };
        let item = lang::item(Lang::SymbolUncons);
        if *fun.module != *item.module || *fun.name != *item.name {
            return None;
        }
        match args.as_slice() {
            [Expr::Var(i)] => match self.local(*i) {
                Size::Param(p) | Size::Below(p) => Some(p),
                Size::Unknown => None,
            },
            _ => None,
        }
    }

    /// `Some (c, rest)` of `Symbol.Uncons s`: `rest` is shorter than `s`.
    fn bind_uncons(&mut self, pat: &Pat, p: usize) {
        if let Pat::Con(some, fields) = pat
            && lang::is(Lang::RowSome, &some.module, &some.name)
            && let [Pat::Tuple(parts)] = fields.as_slice()
            && let [first, rest] = parts.as_slice()
        {
            self.bind(first, Size::Unknown);
            self.bind(rest, Size::Below(p));
        } else {
            self.bind(pat, Size::Unknown);
        }
    }

    /// The calls of the function a type in the body holds.
    fn ty(&mut self, t: &Type, names: &[(Name, u32)]) {
        if let Type::Stuck(fun, args) = t
            && fun == self.path
        {
            let sizes: Vec<Size> = args
                .iter()
                .map(|a| match a {
                    Type::Var(Var::Named(n)) => self.named(n, names),
                    _ => Size::Unknown,
                })
                .collect();
            self.call(&sizes);
        }
        let children = RefCell::new(Vec::new());
        map_type_children(
            t,
            &|c| {
                children.borrow_mut().push(c.clone());
                c.clone()
            },
            &Path::clone,
        );
        for child in children.into_inner() {
            self.ty(&child, names);
        }
    }
}

#[cfg(test)]
#[path = "admit_tests.rs"]
mod tests;
