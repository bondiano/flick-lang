//! The steps of local array operations: an array is a heap cell holding
//! the list of its elements, and an index is one its caller checked.

use std::rc::Rc;

use super::{Control, Machine, Step, stuck};
use crate::syntax::{ArrayOp, Lit, Term};

fn index(t: &Term, len: usize) -> Option<usize> {
    match t {
        Term::Lit(Lit::Int(i)) => usize::try_from(*i).ok().filter(|i| *i < len),
        _ => None,
    }
}

impl Machine<'_> {
    pub(super) fn local_array(&mut self, op: ArrayOp, args: &[Term]) -> Step {
        let elements = |mem: &[Term], l: usize| match mem.get(l) {
            Some(Term::List(xs)) => Ok(xs.clone()),
            _ => Err(stuck("invalid array handle")),
        };
        Ok(match (op, args) {
            (ArrayOp::Make, [Term::Lit(Lit::Int(n)), x]) => {
                let n = usize::try_from(*n).map_err(|_| stuck("negative array length"))?;
                self.mem.push(Term::List(vec![x.clone(); n].into()));
                Control::Ret(Term::Loc(self.mem.len() - 1))
            }
            (ArrayOp::FromList, [xs @ Term::List(_)]) => {
                self.mem.push(xs.clone());
                Control::Ret(Term::Loc(self.mem.len() - 1))
            }
            (ArrayOp::Length, [Term::Loc(l)]) => {
                let len = elements(&self.mem, *l)?.len();
                let len = i32::try_from(len).map_err(|_| stuck("array too long"))?;
                Control::Ret(Term::Lit(Lit::Int(len)))
            }
            (ArrayOp::Load, [Term::Loc(l), i]) => {
                let xs = elements(&self.mem, *l)?;
                let i = index(i, xs.len()).ok_or_else(|| stuck("index outside the array"))?;
                Control::Ret(xs[i].clone())
            }
            (ArrayOp::Store, [Term::Loc(l), i, x]) => {
                let Some(Term::List(xs)) = self.mem.get_mut(*l) else {
                    return Err(stuck("invalid array handle"));
                };
                let i = index(i, xs.len()).ok_or_else(|| stuck("index outside the array"))?;
                Rc::make_mut(xs)[i] = x.clone();
                Control::Ret(Term::unit())
            }
            (ArrayOp::ToList, [Term::Loc(l)]) => Control::Ret(Term::List(elements(&self.mem, *l)?)),
            (op, args) => return Err(stuck(format!("{op:?} of {args:?}"))),
        })
    }
}
