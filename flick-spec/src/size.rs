//! How large a term is.

use flick_ir::Lit;

use crate::term::Term;

impl Term {
    /// How many terms it is made of. A long text counts as more than one.
    pub(crate) fn size(&self) -> usize {
        1 + match self {
            Term::Lit(Lit::String(text)) => text.len() / 64,
            _ => self.children().into_iter().map(Term::size).sum(),
        }
    }

    /// About how much memory a value takes: a byte for a letter and 100 for a
    /// part, the same on every computer.
    pub fn bytes(&self) -> usize {
        100 + match self {
            Term::Lit(Lit::String(text) | Lit::BigInt(text)) => text.len(),
            _ => self.children().into_iter().map(Term::bytes).sum(),
        }
    }

    /// Whether a file can hold it. Readers of JSON stop at 128 levels, and a
    /// rule of an interface stands at the 11th.
    pub(crate) fn is_flat(&self) -> bool {
        self.levels() <= 110
    }

    /// How deep the JSON of the term nests.
    fn levels(&self) -> usize {
        let own = if matches!(self, Term::Con(..) | Term::Record(_)) {
            3
        } else {
            2
        };
        let held = self.children().into_iter().map(Term::levels).max();
        own + held.unwrap_or(0)
    }
}
