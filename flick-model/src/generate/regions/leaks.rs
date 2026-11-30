//! Generated ways for a value to escape its region.

use std::rc::Rc;

use super::{acquire, con, empty, let_, open, spawn, stmt, task, thunk, use_, var};
use crate::generate::{Gen, error_con, mono, nothing, some, unit};
use crate::syntax::{Arm, Const, Name, Pat, Term};
use crate::types::Type;

/// `e` after a leak of path `path` of `regions.md` §4: a value that holds
/// a region leaves its `scope`, or is held past it; `e` may use it as
/// `x`. Every one is rejected.
pub(in crate::generate) fn leak(g: &mut Gen, path: usize, e: impl Fn(&Name) -> Term) -> Term {
    let (s, h, x) = (g.fresh("s"), g.fresh("h"), g.fresh("v"));
    let scoped = |body: Term| Term::Scope(s.clone(), Rc::new(let_(&h, None, open(), body)));
    let leaves = |value: Term| let_(&x, None, scoped(value), e(&x));
    let lam = |body: Term| Term::lam("y", body);
    match path % 10 {
        // the result, directly or in data
        0 => leaves(var(&h)),
        1 => leaves(Term::app(Term::konst_con(con("Wrapper", 1)), var(&h))),
        // a closure or a task
        2 => leaves(task(use_(&h))),
        3 => leaves(Term::Record(Rc::from([(Name::from("go"), lam(use_(&h)))]))),
        // a closure handed to a parameter that allows no captures
        4 => {
            let f: Name = "f".into();
            let sig = mono(Type::fun(thunk(), empty(), unit()));
            let apply = Term::Lam(f.clone(), Rc::new(Term::app(var(&f), Term::unit())));
            let call = Term::app(var(&x), lam(use_(&h)));
            stmt(scoped(let_(&x, Some(sig), apply, call)), e(&x))
        }
        // opaque packaging
        5 => leaves(Term::app(Term::konst_con(con("Sealed", 1)), lam(use_(&h)))),
        // a cell made before the `scope`
        6 => {
            let cell = Term::app(Term::konst(Const::RefMake), Term::konst_con(nothing()));
            let some_h = Term::app(Term::konst_con(some()), var(&h));
            let set = Term::apps(Term::konst(Const::RefSet), [var(&x), some_h]);
            let_(&x, None, cell, stmt(scoped(set), e(&x)))
        }
        // an error that carries the capability, even one caught inside
        7 => {
            let leaked = Term::app(Term::konst_con(error_con("Leaked")), var(&h));
            let raise = Term::app(Term::konst(Const::Raise), leaked);
            let arm = Arm {
                pat: Pat::Con(error_con("Leaked"), Rc::from([Pat::Wild])),
                guard: None,
                body: Term::unit(),
            };
            stmt(scoped(Term::Try(Rc::new(raise), Rc::from([arm]))), e(&x))
        }
        // a child of the outer `scope` that holds the inner region
        8 => {
            let o = g.fresh("s");
            let child = spawn(var(&o), task(use_(&h)), Term::unit());
            stmt(Term::Scope(o, Rc::new(scoped(child))), e(&x))
        }
        // what a foreign acquisition gives (G4)
        _ => let_(&x, None, Term::Scope(s.clone(), Rc::new(acquire())), e(&x)),
    }
}
