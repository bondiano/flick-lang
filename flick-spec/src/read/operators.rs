//! Reads operators, and the branches that only a known value chooses.

use flick_ir::{Arith, BinOp, Expr, Num, Span};

use super::form::tagged;
use super::{Env, Reader};
use crate::literal;
use crate::term::Term;

impl<'a> Reader<'a> {
    pub(super) fn choice(&mut self, test: &'a Expr, [yes, no]: [&'a Expr; 2], env: &Env) -> Term {
        let test = self.expr(test, env);
        let test = self.settled(test);
        if self.stops(&test) {
            return test;
        }
        match test.as_bool() {
            Some(true) => self.expr(yes, env),
            Some(false) => self.expr(no, env),
            None => {
                let yes = self.branch(yes.span, |reader| reader.expr(yes, env));
                let no = self.branch(no.span, |reader| reader.expr(no, env));
                Term::choose(test, yes, no)
            }
        }
    }

    pub(super) fn binary(
        &mut self,
        op: BinOp,
        [left, right]: [&'a Expr; 2],
        env: &Env,
        at: Span,
    ) -> Term {
        // how lowering compares two constructors without fields
        if let (BinOp::Same | BinOp::NotSame, Some(left), Some(right)) =
            (op, tagged(left), tagged(right))
        {
            let (left, right) = (self.expr(left, env), self.expr(right, env));
            let same = match (&left, &right) {
                (Term::Con(left, _), Term::Con(right, _))
                    if self.has_tag(left) && self.has_tag(right) =>
                {
                    Term::bool(left == right)
                }
                (Term::Con(..), Term::Con(..)) => {
                    Term::unsupported("a tag of a value without one", at)
                }
                _ => Term::binary(BinOp::Same, left, right),
            };
            return if op == BinOp::Same {
                same
            } else {
                same.negated()
            };
        }
        let left = self.expr(left, env);
        // the right side counts only where the left one asks for it
        let right = match (op, left.as_bool()) {
            (BinOp::And, Some(false)) | (BinOp::Or, Some(true)) => return left,
            (BinOp::And | BinOp::Or, None) => self.branch(at, |reader| reader.expr(right, env)),
            _ => self.expr(right, env),
        };
        if matches!(op, BinOp::Same | BinOp::NotSame) {
            if !(self.is_atom(&left) && self.is_atom(&right)) {
                return Term::unsupported("`===` of values that have parts", at);
            }
            if literal::is_nan(&left) || literal::is_nan(&right) {
                return Term::unsupported("`===` of what is no number", at);
            }
        }
        let op = if self.unbounded {
            literal::unbounded_op(op)
        } else {
            op
        };
        match Term::binary(op, left, right) {
            Term::Binary(BinOp::Arith(Arith::Pow, Num::BigInt), _, exponent)
                if !literal::is_natural(&exponent) =>
            {
                Term::unsupported("a power that may be negative", at)
            }
            term => term,
        }
    }

    pub(super) const fn num(&self, num: Num) -> Num {
        if self.unbounded {
            literal::unbounded_num(num)
        } else {
            num
        }
    }
}
