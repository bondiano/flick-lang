//! A local array operation in the model: a constant of the core primitive
//! whose body it is, so it is typed by that primitive's signature. Its
//! operands are evaluated once, in order.

use std::rc::Rc;

use super::Tr;
use crate::syntax::{ArrayOp, Const, Name, Path, Term};
use flick_ir::{Expr, StorageOp};

fn array_op(op: &StorageOp) -> Option<ArrayOp> {
    Some(match op {
        StorageOp::ArrayMake { .. } => ArrayOp::Make,
        StorageOp::ArrayFromList { .. } => ArrayOp::FromList,
        StorageOp::ArrayLength => ArrayOp::Length,
        StorageOp::ArrayLoad { .. } => ArrayOp::Load,
        StorageOp::ArrayStore { .. } => ArrayOp::Store,
        StorageOp::ArrayToList { .. } => ArrayOp::ToList,
        _ => return None,
    })
}

impl Tr<'_> {
    pub(super) fn local_array(&mut self, op: &StorageOp, operands: &[Expr]) -> Term {
        let Some(op) = array_op(op) else {
            return Term::Stuck(format!("{op:?} is not an array operation").into());
        };
        let path = Path::new(&self.module, &self.current_item);
        let names: Vec<Name> = (0..operands.len())
            .map(|i| Name::from(format!("$array{i}")))
            .collect();
        let body = Term::apps(
            Term::konst(Const::LocalArray(path, op)),
            names.iter().cloned().map(Term::Var),
        );
        let values: Vec<Term> = operands.iter().map(|e| self.expr(e)).collect();
        names
            .into_iter()
            .zip(values)
            .rev()
            .fold(body, |body, (name, value)| {
                Term::Let(name, None, Rc::new(value), Rc::new(body))
            })
    }
}
