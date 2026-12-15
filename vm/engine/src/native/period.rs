//! Periodic remainder analysis for positive countdown loops (`divisor in 2..=8`).

use flick_core::ir::BinOp;
use flick_core::numeric::Arith;

use super::plan::{BodyStep, Condition, Expr, IntLoopPlan};

/// Comparison operator for the `while` condition of an [`IntLoopPlan`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Comparison {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl Comparison {
    pub(super) fn from_binop(op: BinOp) -> Option<Self> {
        Some(match op {
            BinOp::Eq | BinOp::Same => Self::Eq,
            BinOp::NotEq | BinOp::NotSame => Self::Ne,
            BinOp::Lt => Self::Lt,
            BinOp::Le => Self::Le,
            BinOp::Gt => Self::Gt,
            BinOp::Ge => Self::Ge,
            _ => return None,
        })
    }

    pub(super) const fn negated(self) -> Self {
        match self {
            Self::Eq => Self::Ne,
            Self::Ne => Self::Eq,
            Self::Lt => Self::Ge,
            Self::Ge => Self::Lt,
            Self::Le => Self::Gt,
            Self::Gt => Self::Le,
        }
    }
}

impl Expr {
    pub(super) fn node_count(&self) -> usize {
        match self {
            Self::Constant(_) | Self::Input(_) => 1,
            Self::Neg(inner) | Self::BitNot(inner) => 1 + inner.node_count(),
            Self::Binary(_, pair) | Self::BitBinary(_, pair) => {
                1 + pair.0.node_count() + pair.1.node_count()
            }
            Self::Select {
                condition,
                then_val,
                else_val,
            } => {
                1 + condition.left.node_count()
                    + condition.right.node_count()
                    + then_val.node_count()
                    + else_val.node_count()
            }
        }
    }
}

/// Positive countdown loop whose only counter write is a final decrement by 1
/// and whose body computes `counter % period` for a small literal `period in 2..=8`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct PeriodicRemainder {
    pub(crate) counter: usize,
    pub(crate) period: i32,
}

impl PeriodicRemainder {
    /// Detects whether `plan` is eligible for periodic remainder unrolling.
    pub(crate) fn for_loop(plan: &IntLoopPlan) -> Option<Self> {
        let Condition {
            op: Comparison::Gt,
            left: Expr::Input(counter),
            right: Expr::Constant(0),
        } = plan.condition
        else {
            return None;
        };
        let mut flat = Vec::with_capacity(plan.steps.len());
        for step in &plan.steps {
            let BodyStep::Update(update) = step else {
                return None;
            };
            flat.push(update);
        }
        let (&step, updates) = flat.split_last()?;
        let Expr::Binary(Arith::Sub, operands) = &step.value else {
            return None;
        };
        if step.cell != counter
            || !matches!(**operands, (Expr::Input(index), Expr::Constant(1)) if index == counter)
            || updates.iter().any(|update| update.cell == counter)
        {
            return None;
        }
        let period = updates
            .iter()
            .find_map(|update| find_small_period(&update.value, counter))?;
        Some(Self { counter, period })
    }
}

/// Matches `counter % divisor` with a literal `divisor`.
pub(crate) fn literal_remainder(expr: &Expr, counter: usize) -> Option<i32> {
    let Expr::Binary(Arith::Rem, operands) = expr else {
        return None;
    };
    match **operands {
        (Expr::Input(index), Expr::Constant(divisor)) if index == counter => Some(divisor),
        _ => None,
    }
}

fn find_small_period(expr: &Expr, counter: usize) -> Option<i32> {
    if let Some(period) = literal_remainder(expr, counter).filter(|period| (2..=8).contains(period))
    {
        return Some(period);
    }
    match expr {
        Expr::Binary(_, operands) | Expr::BitBinary(_, operands) => {
            find_small_period(&operands.0, counter)
                .or_else(|| find_small_period(&operands.1, counter))
        }
        Expr::Neg(value) | Expr::BitNot(value) => find_small_period(value, counter),
        Expr::Select {
            condition,
            then_val,
            else_val,
        } => find_small_period(&condition.left, counter)
            .or_else(|| find_small_period(&condition.right, counter))
            .or_else(|| find_small_period(then_val, counter))
            .or_else(|| find_small_period(else_val, counter)),
        Expr::Constant(_) | Expr::Input(_) => None,
    }
}

#[cfg(test)]
mod tests {
    use flick_core::numeric::Arith;

    use super::*;
    use crate::native::plan::{
        CellKind, Comparison, Condition, Expr, IntLoopPlan, LoopInput, Update,
    };

    fn countdown_plan(divisor: i32, step_amount: i32, double_write: bool) -> IntLoopPlan {
        let counter = 0;
        let acc = 1;
        let rem = Expr::Binary(
            Arith::Rem,
            Box::new((Expr::Input(counter), Expr::Constant(divisor))),
        );
        let acc_update = Update {
            cell: acc,
            value: Expr::Binary(Arith::Add, Box::new((Expr::Input(acc), rem))),
        };
        let dec = || Update {
            cell: counter,
            value: Expr::Binary(
                Arith::Sub,
                Box::new((Expr::Input(counter), Expr::Constant(step_amount))),
            ),
        };
        let mut updates = Vec::new();
        if double_write {
            updates.push(dec());
        }
        updates.push(acc_update);
        updates.push(dec());
        IntLoopPlan {
            exit: 0,
            inputs: vec![
                LoopInput::Cell {
                    kind: CellKind::Var,
                    written: true,
                },
                LoopInput::Cell {
                    kind: CellKind::Var,
                    written: true,
                },
            ],
            condition: Condition {
                op: Comparison::Gt,
                left: Expr::Input(counter),
                right: Expr::Constant(0),
            },
            steps: updates.into_iter().map(BodyStep::Update).collect(),
            iter_cost: 8,
        }
    }

    #[test]
    fn periodic_remainder_accepts_two_through_eight_and_rejects_invalid_patterns() {
        for period in 2..=8 {
            let plan = countdown_plan(period, 1, false);
            assert_eq!(
                PeriodicRemainder::for_loop(&plan),
                Some(PeriodicRemainder { counter: 0, period }),
                "expected period {period} to be unrolled"
            );
        }
        for rejected in [0, -1, -5, 1, 9] {
            let plan = countdown_plan(rejected, 1, false);
            assert_eq!(
                PeriodicRemainder::for_loop(&plan),
                None,
                "expected divisor {rejected} not to trigger periodic unrolling"
            );
        }
        let non_unit_step = countdown_plan(5, 2, false);
        assert_eq!(
            PeriodicRemainder::for_loop(&non_unit_step),
            None,
            "expected non-unit decrement `counter - 2` not to trigger periodic unrolling"
        );
        let double_write = countdown_plan(5, 1, true);
        assert_eq!(
            PeriodicRemainder::for_loop(&double_write),
            None,
            "expected double_write_counter not to trigger periodic unrolling"
        );
    }
}
