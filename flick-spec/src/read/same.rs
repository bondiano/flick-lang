//! Whether two terms are one value, functions included.

use std::collections::BTreeSet;
use std::ptr;

use super::{Code, Reader};
use crate::term::{Place, Term, Unsupported};

impl Reader<'_> {
    /// Whether two terms are one value. Functions are when they are the same
    /// code over the same values, whatever else would compute the same.
    pub fn is_same(&self, left: &Term, right: &Term) -> bool {
        self.agree(left, right, &mut BTreeSet::new())
    }

    /// `seen` has the pairs of functions that are compared already.
    fn agree(&self, left: &Term, right: &Term, seen: &mut BTreeSet<(usize, usize)>) -> bool {
        let [(left, of_left), (right, of_right)] = [left, right].map(|term| {
            let mut functions = Vec::new();
            let term = term.clone().rebuilt(&mut |term| match term {
                Term::Function(id) => {
                    functions.push(*id);
                    Some(Term::Function(0))
                }
                // unknown code is told by the call that reads it
                Term::Unsupported(_) => Some(Term::Unsupported(Unsupported {
                    what: String::new(),
                    at: Place::default(),
                })),
                _ => None,
            });
            (term, functions)
        });
        left == right
            && of_left.len() == of_right.len()
            && (of_left.into_iter().zip(of_right)).all(|(left, right)| {
                !seen.insert((left, right)) || self.agree_on(left, right, seen)
            })
    }

    fn agree_on(&self, left: usize, right: usize, seen: &mut BTreeSet<(usize, usize)>) -> bool {
        let [left, right] = [left, right].map(|id| &self.functions[id]);
        let of_code = match (&left.code, &right.code) {
            (Code::Con(left, _), Code::Con(right, _)) => left == right,
            (Code::Lambda(_, left, with), Code::Lambda(_, right, other)) => {
                ptr::eq(*left, *right)
                    && with.len() == other.len()
                    && (with.iter().zip(&**other)).all(|((name, value), (of, other))| {
                        name == of && self.agree(value, other, seen)
                    })
            }
            (Code::Perform(effect, op, _), Code::Perform(of, other, _)) => {
                (effect, op) == (of, other)
            }
            (Code::Host(left, _), Code::Host(right, _)) => left == right,
            _ => false,
        };
        of_code
            && left.taken.len() == right.taken.len()
            && (left.taken.iter().zip(&right.taken)).all(|(l, r)| self.agree(l, r, seen))
    }
}
