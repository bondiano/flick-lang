//! Lists of a length that is not known. A reader takes them apart only when it
//! is told how long they may be: each function over such a list is then a
//! choice between its lengths.

use flick_ir::{BinOp, Lit, Num};

use crate::literal;
use crate::read::number;
use crate::term::Term;

impl Term {
    /// The list without its first `n` items: an empty one when it has no more.
    #[must_use]
    pub fn rest(self, n: usize) -> Term {
        if n == 0 {
            return self;
        }
        self.read(&|value| match value {
            Term::List(mut items) => Term::List(items.split_off(n.min(items.len()))),
            Term::Rest(list, before) => Term::Rest(list, before + n),
            value => Term::Rest(Box::new(value), n),
        })
    }

    /// How many items the list has.
    #[must_use]
    pub(crate) fn length(self, num: Num) -> Term {
        self.read(&|value| match &value {
            Term::List(items) if let Ok(n) = i32::try_from(items.len()) => {
                let n = Lit::Int(n);
                Term::Lit(match num {
                    Num::BigInt => literal::unbounded(&n),
                    _ => n,
                })
            }
            _ => Term::Length(num, Box::new(value)),
        })
    }

    /// Whether the list has `n` items at most.
    pub(crate) fn has_most(self, n: usize) -> Term {
        Term::binary(BinOp::Eq, self.rest(n), Term::List(Vec::new()))
    }

    /// The list, and the number of items it has at most when this holds.
    pub fn most(&self) -> Option<(&Term, usize)> {
        match self {
            Term::Binary(BinOp::Eq, list, none) if **none == Term::List(Vec::new()) => {
                Some(match &**list {
                    Term::Rest(list, n) => (list, *n),
                    list => (list, 0),
                })
            }
            _ => None,
        }
    }

    /// What this says of the length of a list, when `known` holds or does not.
    pub(crate) fn of_length(&self, known: &Term, holds: bool) -> Option<Term> {
        let ((list, most), (of, known)) = self.most().zip(known.most())?;
        let decided = if holds { most >= known } else { most <= known };
        (list == of && decided).then_some(Term::Lit(Lit::Bool(holds)))
    }

    /// A comparison of the length of a list with a known number, as how many
    /// items the list has at most.
    pub(crate) fn counted(op: BinOp, left: &Term, right: &Term) -> Option<Term> {
        use BinOp::{Eq, Ge, Gt, Le, Lt, NotEq};
        let (op, list, n) = match (left, right) {
            (Term::Length(_, list), n) => (op, list, number(n)?),
            (n, Term::Length(_, list)) => {
                let turned = match op {
                    Lt => Gt,
                    Le => Ge,
                    Gt => Lt,
                    Ge => Le,
                    op => op,
                };
                (turned, list, number(n)?)
            }
            _ => return None,
        };
        let most = |n: i64| match usize::try_from(n) {
            Ok(n) => (**list).clone().has_most(n),
            Err(_) => Term::bool(false),
        };
        Some(match op {
            Le => most(n),
            Lt => most(n - 1),
            Gt => most(n).negated(),
            Ge => most(n - 1).negated(),
            Eq => Term::and(most(n), most(n - 1).negated()),
            NotEq => Term::and(most(n), most(n - 1).negated()).negated(),
            _ => return None,
        })
    }
}
