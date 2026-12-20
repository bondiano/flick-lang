//! Operands a backend may evaluate out of the order they are written in.

use flick_ir::{BinOp, Expr, ExprKind};

use crate::numeric::{Arith, Num};

/// Whether `e` may be evaluated earlier or later than written among the
/// operands around it: evaluating it can do nothing observable (no effect,
/// no defect, no divergence) and it reads no `let mut` variable, whose
/// value an operand evaluated in between could change. A literal, a name,
/// a function, a field and total operators on such are; any call is not.
pub fn movable(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Lit(_)
        | ExprKind::Local(_)
        | ExprKind::Global { .. }
        | ExprKind::Con(_)
        | ExprKind::Lambda { .. } => true,
        ExprKind::Field(inner, _) | ExprKind::Not(inner) | ExprKind::Neg(_, inner) => {
            movable(inner)
        }
        // a negative power of a `BigInt` throws; every other operator is total
        ExprKind::Binary(op, l, r) => {
            *op != BinOp::Arith(Arith::Pow, Num::BigInt) && movable(l) && movable(r)
        }
        ExprKind::Tuple(items) | ExprKind::List(items) => items.iter().all(movable),
        ExprKind::Record(fields) => fields.iter().all(|(_, v)| movable(v)),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use flick_ir::{BinOp, Expr, ExprKind, FileId, Lit, Span, Stage};

    use super::movable;
    use crate::numeric::{Arith, Num};

    fn e(kind: ExprKind) -> Expr {
        Expr::new(kind, Span::new(FileId::new(0), 0, 0))
    }

    fn add(l: ExprKind, r: ExprKind, num: Num) -> Expr {
        e(ExprKind::Binary(
            BinOp::Arith(Arith::Add, num),
            Box::new(e(l)),
            Box::new(e(r)),
        ))
    }

    #[test]
    fn total_operations_on_names_move_and_calls_or_variables_do_not() {
        let local = || ExprKind::Local("at".into());
        assert!(movable(&add(local(), ExprKind::Lit(Lit::Int(1)), Num::Int)));
        assert!(!movable(&add(
            ExprKind::Var("at".into()),
            ExprKind::Lit(Lit::Int(1)),
            Num::Int
        )));
        let pow = e(ExprKind::Binary(
            BinOp::Arith(Arith::Pow, Num::BigInt),
            Box::new(e(local())),
            Box::new(e(local())),
        ));
        assert!(!movable(&pow));
        let call = e(ExprKind::App {
            func: Box::new(e(local())),
            arg: Box::new(e(local())),
            stage: Stage::Pure,
            arg_first: false,
        });
        assert!(!movable(&call));
        assert!(movable(&e(ExprKind::List(vec![e(local()), e(local())]))));
    }
}
