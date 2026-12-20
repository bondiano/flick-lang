//! A local array or lent pool slot operation in the model: a constant of the
//! primitive whose body it is, so it is typed by that primitive's signature.
//! Its operands are evaluated once, in order. A slot is the arena buffer it
//! is, so its operations are those of the buffer.

use std::rc::Rc;

use super::Tr;
use crate::syntax::{ArrayOp, Const, Name, Path, RegionOp, Term};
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

fn slot_op(op: &StorageOp) -> Option<RegionOp> {
    Some(match op {
        StorageOp::SlotLength => RegionOp::ArenaCapacity,
        StorageOp::SlotLoad { .. } => RegionOp::ArenaRead,
        StorageOp::SlotStore { .. } => RegionOp::ArenaWrite,
        StorageOp::SlotToList { .. } => RegionOp::ArenaElements,
        _ => return None,
    })
}

impl Tr<'_> {
    pub(super) fn local_array(&mut self, op: &StorageOp, operands: &[Expr]) -> Term {
        let path = Path::new(&self.module, &self.current_item);
        let konst = match (array_op(op), slot_op(op)) {
            (Some(op), _) => Const::LocalArray(path, op),
            (None, Some(op)) => Const::Region(path, op),
            (None, None) => {
                return Term::Stuck(format!("{op:?} is not an array operation").into());
            }
        };
        let names: Vec<Name> = (0..operands.len())
            .map(|i| Name::from(format!("$array{i}")))
            .collect();
        let body = Term::apps(
            Term::konst(konst),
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
