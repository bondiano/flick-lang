//! Structural recursion admission for `type let rec` in the model
//! (`docs/formal/type-level.md`).
//!
//! Every self-reference must stand at the head of a call with at least the
//! declared parameter arity (either directly or through a local `let` alias),
//! and a single parameter position across all recursive calls must receive a
//! strict structural subterm (`Size::Below`) or the `rest` of `Symbol.Uncons`.

use std::cell::RefCell;
use std::mem;

use flick_core::types::{
    self as fc,
    lang::{self, Lang},
};

use super::{Body, Expr, Fun, Pat};
use crate::check::map_type_children;
use crate::syntax::{Name, Path};
use crate::types::{Type, Var};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Size {
    Param(usize),
    Below(usize),
    Itself,
    Unknown,
}

/// Whether the body of `type let rec` `path` satisfies structural descent.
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

    fn is_itself(&self, e: &Expr) -> bool {
        match e {
            Expr::Let(p) => p == self.path,
            Expr::Var(i) => self.local(*i) == Size::Itself,
            Expr::Ty(Type::Var(Var::Named(v)), names) => self.named(v, names) == Size::Itself,
            _ => false,
        }
    }

    fn size_of(&self, e: &Expr) -> Size {
        match e {
            Expr::Var(i) => self.local(*i),
            Expr::Ty(Type::Var(Var::Named(v)), names) => self.named(v, names),
            _ => Size::Unknown,
        }
    }

    fn bind(&mut self, pat: &Pat, size: Size) {
        let below = match size {
            Size::Param(p) | Size::Below(p) => Size::Below(p),
            Size::Itself | Size::Unknown => Size::Unknown,
        };
        match pat {
            Pat::Var => self.env.push(size),
            Pat::Any | Pat::Or(_) | Pat::Zero | Pat::Lit(_) => {}
            Pat::Succ(inner) => self.bind(inner, below),
            Pat::Con(_, fields) | Pat::Tuple(fields) | Pat::Eff(fields) => {
                for field in fields {
                    self.bind(field, below);
                }
            }
        }
    }

    fn call(&mut self, args: &[Size]) {
        if args.len() < self.arity {
            self.escapes = true;
        } else {
            self.calls.push(args[..self.arity].to_vec());
        }
    }

    fn expr(&mut self, e: &Expr) {
        match e {
            Expr::App(..) => self.spine(e),
            Expr::Let(_) | Expr::Var(_) => {
                if self.is_itself(e) {
                    self.escapes = true;
                }
            }
            Expr::Builtin(_) => {}
            Expr::Ty(t, names) => self.ty(t, names),
            Expr::Lam(lam) => {
                let mark = self.env.len();
                self.bind(&lam.pat, Size::Unknown);
                self.expr(&lam.body);
                self.env.truncate(mark);
            }
            Expr::Local(pat, value, rest) => {
                let size = if self.is_itself(value) {
                    Size::Itself
                } else {
                    self.expr(value);
                    self.size_of(value)
                };
                let mark = self.env.len();
                self.bind(pat, size);
                self.expr(rest);
                self.env.truncate(mark);
            }
            Expr::If(c, yes, no) => {
                self.expr(c);
                self.expr(yes);
                self.expr(no);
            }
            Expr::Match(subject, arms) => {
                self.expr(subject);
                let size = self.size_of(subject);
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
            Expr::Tuple(items) | Expr::List(items) => {
                for item in items {
                    self.expr(item);
                }
            }
            Expr::Union(a, b) | Expr::Op(_, a, b, _) => {
                self.expr(a);
                self.expr(b);
            }
            Expr::Without(inner, _) => self.expr(inner),
            Expr::Eff(r, err, a) => {
                self.expr(r);
                self.expr(err);
                self.expr(a);
            }
        }
    }

    fn spine(&mut self, e: &Expr) {
        let mut args = Vec::new();
        let mut head = e;
        while let Expr::App(f, a) = head {
            args.push(&**a);
            head = f;
        }
        args.reverse();
        let itself = self.is_itself(head);
        if !itself {
            self.expr(head);
        }
        for arg in &args {
            self.expr(arg);
        }
        if itself {
            let sizes: Vec<Size> = args.iter().map(|a| self.size_of(a)).collect();
            self.call(&sizes);
        }
    }

    fn uncons(&self, subject: &Expr) -> Option<usize> {
        let Expr::App(f, arg) = subject else {
            return None;
        };
        if **f != Expr::Builtin(fc::Builtin::Row(Lang::SymbolUncons)) {
            return None;
        }
        match self.size_of(arg) {
            Size::Param(p) | Size::Below(p) => Some(p),
            Size::Itself | Size::Unknown => None,
        }
    }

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

    fn ty_size(&self, t: &Type, names: &[(Name, u32)]) -> Size {
        match t {
            Type::Var(Var::Named(n)) => self.named(n, names),
            _ => Size::Unknown,
        }
    }

    fn ty(&mut self, t: &Type, names: &[(Name, u32)]) {
        if let Type::Stuck(fun, args) = t {
            match fun {
                Fun::Named(p) if p == self.path => {
                    for a in args.iter() {
                        self.ty(a, names);
                    }
                    let sizes: Vec<Size> = args.iter().map(|a| self.ty_size(a, names)).collect();
                    self.call(&sizes);
                    return;
                }
                Fun::Closure(lam, env) => {
                    for x in env.iter().chain(args.iter()) {
                        self.ty(x, names);
                    }
                    let next_env: Vec<Size> = env.iter().map(|x| self.ty_size(x, names)).collect();
                    let saved = mem::replace(&mut self.env, next_env);
                    self.bind(&lam.pat, Size::Unknown);
                    self.expr(&lam.body);
                    self.env = saved;
                    return;
                }
                Fun::Thunk(expr, env) => {
                    for x in env.iter().chain(args.iter()) {
                        self.ty(x, names);
                    }
                    let next_env: Vec<Size> = env.iter().map(|x| self.ty_size(x, names)).collect();
                    let saved = mem::replace(&mut self.env, next_env);
                    self.expr(expr);
                    self.env = saved;
                    return;
                }
                _ => {}
            }
        }
        if matches!(t, Type::Var(_) | Type::App(..)) {
            let mut spine_args = Vec::new();
            let mut head = t;
            while let Type::App(h, a) = head {
                spine_args.push(&**a);
                head = h;
            }
            if let Type::Var(Var::Named(v)) = head
                && self.named(v, names) == Size::Itself
            {
                spine_args.reverse();
                for a in &spine_args {
                    self.ty(a, names);
                }
                let sizes: Vec<Size> = spine_args.iter().map(|a| self.ty_size(a, names)).collect();
                self.call(&sizes);
                return;
            }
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
