//! The constants of cells: `Ref.*` and local `Cell.*`.

use std::rc::Rc;

use super::super::expr::{prelude, runtime, scheme, var};
use crate::syntax::Const;
use crate::types::{Caps, Kind, Row, Scheme, Stage, Type, Var};

/// Ref primitives with the capacity `c` of `regions.md` §1.5 inside the
/// invariant argument of `Ref`; `make` takes the row `alloc`, `get` and
/// `set` the row `state`.
pub(super) fn ref_constant(c: &Const, alloc: Row, state: Row) -> Scheme {
    let none = Row::none;
    let a = || var("a");
    match c {
        Const::RefMake | Const::CellMake => scheme(
            &[("c", Kind::Captures), ("a", Kind::Type)],
            Type::fun(
                bounded(a()),
                runtime(alloc, none()),
                Type::Ref(Rc::new(bounded(a()))),
            ),
        ),
        Const::RefGet | Const::CellGet => scheme(
            &[("c", Kind::Captures), ("a", Kind::Type)],
            Type::fun(
                captured(Type::Ref(Rc::new(a()))),
                runtime(state, none()),
                bounded(a()),
            ),
        ),
        // applied to a cell, `set` holds it: storage only its owner may use
        Const::RefSet | Const::CellSet => scheme(
            &[("c", Kind::Captures), ("a", Kind::Type)],
            Type::fun(
                captured(Type::Ref(Rc::new(a()))),
                Stage::Pure,
                Type::Captured(
                    Rc::new(Type::fun(
                        bounded(a()),
                        runtime(state, none()),
                        prelude("Unit"),
                    )),
                    Caps::var(Var::Named("c".into())).union(&Caps::owner()),
                ),
            ),
        ),
        _ => unreachable!("non-ref constant passed to `ref_constant`"),
    }
}

/// `τ^c`, `c` the capacity of a cell.
fn captured(t: Type) -> Type {
    Type::Captured(Rc::new(t), Caps::var(Var::Named("c".into())))
}

/// `a^c` as a value bound.
fn bounded(t: Type) -> Type {
    Type::Bounded(Rc::new(t), Caps::var(Var::Named("c".into())))
}
