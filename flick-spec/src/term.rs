//! Terms of the first order: what a value of a machine's code is in terms of
//! the state and the input it is given. The functions that build a term keep
//! it reduced, so two terms that a reader tells apart are different terms.

use flick_ir::{BinOp, Lit, Num, Span};
use serde::{Deserialize, Serialize};

use crate::literal;

/// The product of the sizes of two terms that are still compared way by way.
const LARGE: usize = 1_000_000;

/// What a rule reads.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Given {
    State,
    Input,
}

/// Where the source has something. It is no part of what the thing is: two
/// places are equal, and none is written.
#[derive(Debug, Clone, Copy, Default)]
pub struct Place(pub Option<Span>);

impl PartialEq for Place {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for Place {}

/// A constructor by the type that declares it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Con {
    pub module: String,
    #[serde(rename = "type")]
    pub ty: String,
    pub name: String,
    /// Where the code builds this value.
    #[serde(skip)]
    pub at: Place,
}

/// Code whose meaning a term cannot say.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Unsupported {
    /// What it is, as a noun: "`List.any`, a function that calls itself".
    pub what: String,
    #[serde(skip)]
    pub at: Place,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Term {
    Given(Given),
    Lit(Lit),
    Con(Con, Vec<Term>),
    Tuple(Vec<Term>),
    List(Vec<Term>),
    /// The fields in the order of their labels.
    Record(Vec<(String, Term)>),
    Field(Box<Term>, String),
    /// Of a tuple, or of a list known to have so many.
    Item(Box<Term>, usize),
    /// A list without its first items.
    Rest(Box<Term>, usize),
    /// How many items a list has, as a whole number of one type.
    Length(Num, Box<Term>),
    /// The field of a value known to have the constructor.
    Part(Box<Term>, Con, usize),
    /// Whether a value has the constructor.
    Is(Box<Term>, Con),
    Binary(BinOp, Box<Term>, Box<Term>),
    Not(Box<Term>),
    Neg(Num, Box<Term>),
    If(Box<Term>, Box<Term>, Box<Term>),
    Unsupported(Unsupported),
    /// A function by its number in the reader that made the term. None is
    /// left in what a reader gives.
    #[serde(skip)]
    Function(usize),
}

impl Term {
    pub const fn bool(value: bool) -> Term {
        Term::Lit(Lit::Bool(value))
    }

    pub fn unsupported(what: impl Into<String>, at: Span) -> Term {
        Term::Unsupported(Unsupported {
            what: what.into(),
            at: Place(Some(at)),
        })
    }

    pub const fn as_bool(&self) -> Option<bool> {
        match self {
            Term::Lit(Lit::Bool(value)) => Some(*value),
            _ => None,
        }
    }

    pub fn record(mut fields: Vec<(String, Term)>) -> Term {
        fields.sort_by(|(a, _), (b, _)| a.cmp(b));
        Term::Record(fields)
    }

    /// Reads one part of a value, of each branch of a conditional one.
    pub(crate) fn read(self, part: &impl Fn(Term) -> Term) -> Term {
        match self {
            Term::If(test, yes, no) => Term::choose(*test, (*yes).read(part), (*no).read(part)),
            unknown @ Term::Unsupported(_) => unknown,
            value => part(value),
        }
    }

    #[must_use]
    pub fn field(self, label: &str) -> Term {
        self.read(&|value| match value {
            Term::Record(fields) if fields.iter().any(|(name, _)| name == label) => {
                let found = fields.into_iter().find(|(name, _)| name == label);
                found.map_or(Term::bool(false), |(_, value)| value)
            }
            value => Term::Field(Box::new(value), label.to_owned()),
        })
    }

    #[must_use]
    pub fn item(self, index: usize) -> Term {
        self.read(&|value| match value {
            Term::Tuple(mut items) | Term::List(mut items) if index < items.len() => {
                items.swap_remove(index)
            }
            Term::Rest(list, before) => Term::Item(list, before + index),
            value => Term::Item(Box::new(value), index),
        })
    }

    #[must_use]
    pub fn part(self, con: &Con, index: usize) -> Term {
        self.read(&|value| match value {
            Term::Con(of, mut fields) if of == *con && index < fields.len() => {
                fields.swap_remove(index)
            }
            value => Term::Part(Box::new(value), con.clone(), index),
        })
    }

    #[must_use]
    pub fn is(self, con: &Con) -> Term {
        self.read(&|value| match value {
            Term::Con(of, _) => Term::bool(of == *con),
            value => Term::Is(Box::new(value), con.clone()),
        })
    }

    #[must_use]
    pub fn negated(self) -> Term {
        match self {
            Term::Lit(Lit::Bool(value)) => Term::bool(!value),
            Term::Not(inner) => *inner,
            unknown @ Term::Unsupported(_) => unknown,
            value => Term::Not(Box::new(value)),
        }
    }

    pub fn negative(num: Num, value: Term) -> Term {
        match value {
            Term::Lit(lit) => match literal::negative(num, &lit) {
                Some(lit) => Term::Lit(lit),
                None => Term::Neg(num, Box::new(Term::Lit(lit))),
            },
            unknown @ Term::Unsupported(_) => unknown,
            value => Term::Neg(num, Box::new(value)),
        }
    }

    pub fn and(left: Term, right: Term) -> Term {
        Term::binary(BinOp::And, left, right)
    }

    pub fn binary(op: BinOp, left: Term, right: Term) -> Term {
        if let Some(known) = Term::counted(op, &left, &right) {
            return known;
        }
        match (op, left.as_bool(), right.as_bool()) {
            (BinOp::And, Some(true), _) | (BinOp::Or, Some(false), _) => return right,
            (BinOp::And, _, Some(true)) | (BinOp::Or, _, Some(false)) => return left,
            (BinOp::And, Some(false), _) => return Term::bool(false),
            (BinOp::Or, Some(true), _) => return Term::bool(true),
            // the program runs the left side whatever the right one is
            (BinOp::And, _, Some(false)) if left.unknown().is_none() => return Term::bool(false),
            (BinOp::Or, _, Some(true)) if left.unknown().is_none() => return Term::bool(true),
            _ => {}
        }
        match (op, left, right) {
            (BinOp::Eq | BinOp::Same, left, right) => compared(op, left, right),
            (BinOp::NotEq, left, right) => compared(BinOp::Eq, left, right).negated(),
            (BinOp::NotSame, left, right) => compared(BinOp::Same, left, right).negated(),
            (BinOp::ListConcat, Term::List(mut left), Term::List(right)) => {
                left.extend(right);
                Term::List(left)
            }
            (op, Term::Lit(left), Term::Lit(right)) => match literal::binary(op, &left, &right) {
                Some(lit) => Term::Lit(lit),
                None => held(op, Term::Lit(left), Term::Lit(right)),
            },
            (op, left, right) => held(op, left, right),
        }
    }

    /// `if test then yes else no`. Each branch knows how the test went.
    pub fn choose(test: Term, yes: Term, no: Term) -> Term {
        if let Some(holds) = test.as_bool() {
            return if holds { yes } else { no };
        }
        let yes = yes.assume(&test, true);
        let no = no.assume(&test, false);
        Term::joined(test, yes, no)
    }

    /// `choose` for branches that know already how the test went.
    fn joined(test: Term, yes: Term, no: Term) -> Term {
        if let Some(holds) = test.as_bool() {
            return if holds { yes } else { no };
        }
        if yes == no && test.unknown().is_none() {
            return yes;
        }
        match (yes.as_bool(), no.as_bool()) {
            (Some(true), Some(false)) => test,
            (Some(false), Some(true)) => test.negated(),
            (_, Some(false)) => Term::and(test, yes),
            (Some(true), _) => Term::binary(BinOp::Or, test, no),
            _ => Term::If(Box::new(test), Box::new(yes), Box::new(no)),
        }
    }

    /// The term where `test` is known to hold, or not to.
    #[must_use]
    pub fn assume(self, test: &Term, holds: bool) -> Term {
        // the same unknown code need not have the same value again
        if test.unknown().is_some() {
            return self;
        }
        match (test, holds) {
            (Term::Binary(BinOp::And, left, right), true)
            | (Term::Binary(BinOp::Or, left, right), false) => {
                return self.assume(left, holds).assume(right, holds);
            }
            (Term::Not(inner), _) => return self.assume(inner, !holds),
            _ => {}
        }
        self.rebuilt(&mut |term| match (term, test) {
            _ if term == test => Some(Term::bool(holds)),
            // a value has one constructor
            (Term::Is(value, con), Term::Is(of, known)) if holds && value == of => {
                Some(Term::bool(con == known))
            }
            (term, test) => term.of_length(test, holds),
        })
    }

    /// The term where the first value that `condition` chooses is the one it
    /// gives when it holds, or when it does not.
    #[must_use]
    pub fn branch(self, condition: &Term, holds: bool) -> Term {
        // known code gives the same answer wherever it stands
        if condition.unknown().is_none() {
            return self.assume(condition, holds);
        }
        let mut found = false;
        self.rebuilt(&mut |term| match term {
            Term::If(test, yes, no) if !found && **test == *condition => {
                found = true;
                Some(if holds { yes } else { no }.as_ref().clone())
            }
            _ => None,
        })
    }

    /// This term, given after the program computed `used`. Unknown code in
    /// `used` may stop the program, so it stays in the term on each way that
    /// runs it.
    #[must_use]
    pub fn after(self, used: &Term) -> Term {
        let Some(why) = used.unknown() else {
            return self;
        };
        // to tell the ways of large terms apart takes too long
        if self.size().saturating_mul(used.size()) > LARGE {
            return Term::Unsupported(why.clone());
        }
        self.after_unknown(used)
    }

    fn after_unknown(self, used: &Term) -> Term {
        if used.unknown().is_none() {
            return self;
        }
        match (self, used) {
            (Term::If(test, yes, no), _) if test.unknown().is_none() => {
                let [with, without] = [true, false].map(|holds| used.clone().assume(&test, holds));
                let [yes, no] = [yes.after_unknown(&with), no.after_unknown(&without)];
                Term::joined(*test, yes, no)
            }
            (term @ Term::Unsupported(_), _) => term,
            (term, used) if term.computes(used) => term,
            (term, Term::If(test, yes, no)) if test.unknown().is_none() => {
                let [yes, no] = [term.clone().after_unknown(yes), term.after_unknown(no)];
                Term::choose((**test).clone(), yes, no)
            }
            (_, Term::Unsupported(why)) => Term::Unsupported(why.clone()),
            // the first part is computed each time, and the others now and then
            (term, Term::If(first, ..) | Term::Binary(BinOp::And | BinOp::Or, first, _)) => {
                match used.children().into_iter().skip(1).find_map(Term::unknown) {
                    Some(why) => Term::Unsupported(why.clone()),
                    None => term.after_unknown(first),
                }
            }
            (term, used) => (used.children().into_iter()).fold(term, Term::after_unknown),
        }
    }

    /// Whether the program computes `part` each time that it computes this.
    fn computes(&self, part: &Term) -> bool {
        self == part
            || match self {
                Term::If(first, ..) | Term::Binary(BinOp::And | BinOp::Or, first, _) => {
                    first.computes(part)
                }
                _ => (self.children().into_iter()).any(|child| child.computes(part)),
            }
    }

    /// The term with the state or the input it is given.
    #[must_use]
    pub fn given(self, given: Given, value: &Term) -> Term {
        self.rebuilt(&mut |term| (*term == Term::Given(given)).then(|| value.clone()))
    }

    /// The term with each subterm `change` answers for replaced, reduced again.
    #[must_use]
    pub fn rebuilt(self, change: &mut dyn FnMut(&Term) -> Option<Term>) -> Term {
        if let Some(changed) = change(&self) {
            return changed;
        }
        let mut all = |terms: Vec<Term>| terms.into_iter().map(|t| t.rebuilt(change)).collect();
        match self {
            Term::Con(con, fields) => Term::Con(con, all(fields)),
            Term::Tuple(items) => Term::Tuple(all(items)),
            Term::List(items) => Term::List(all(items)),
            Term::Record(fields) => Term::Record(
                (fields.into_iter())
                    .map(|(label, value)| (label, value.rebuilt(change)))
                    .collect(),
            ),
            Term::Field(value, label) => value.rebuilt(change).field(&label),
            Term::Item(value, index) => value.rebuilt(change).item(index),
            Term::Rest(value, n) => value.rebuilt(change).rest(n),
            Term::Length(num, value) => value.rebuilt(change).length(num),
            Term::Part(value, con, index) => value.rebuilt(change).part(&con, index),
            Term::Is(value, con) => value.rebuilt(change).is(&con),
            Term::Binary(op, left, right) => {
                Term::binary(op, left.rebuilt(change), right.rebuilt(change))
            }
            Term::Not(value) => value.rebuilt(change).negated(),
            Term::Neg(num, value) => Term::negative(num, value.rebuilt(change)),
            // to tell the branches again would double the work at each level
            Term::If(test, yes, no) => Term::joined(
                test.rebuilt(change),
                yes.rebuilt(change),
                no.rebuilt(change),
            ),
            leaf @ (Term::Given(_) | Term::Lit(_) | Term::Unsupported(_) | Term::Function(_)) => {
                leaf
            }
        }
    }

    fn children(&self) -> Vec<&Term> {
        match self {
            Term::Given(_) | Term::Lit(_) | Term::Function(_) | Term::Unsupported(_) => Vec::new(),
            Term::Con(_, terms) | Term::Tuple(terms) | Term::List(terms) => terms.iter().collect(),
            Term::Record(fields) => fields.iter().map(|(_, value)| value).collect(),
            Term::Field(value, _)
            | Term::Item(value, _)
            | Term::Rest(value, _)
            | Term::Length(_, value)
            | Term::Part(value, ..)
            | Term::Is(value, _)
            | Term::Not(value)
            | Term::Neg(_, value) => vec![value],
            Term::Binary(_, left, right) => vec![left, right],
            Term::If(test, yes, no) => vec![test, yes, no],
        }
    }

    /// Whether nothing is left to compute.
    pub fn is_value(&self) -> bool {
        match self {
            Term::Lit(_) => true,
            Term::Con(..) | Term::Tuple(_) | Term::List(_) | Term::Record(_) => {
                self.children().into_iter().all(Term::is_value)
            }
            _ => false,
        }
    }

    /// The term where whole numbers have no size, so none wraps around.
    #[must_use]
    pub fn unbounded(self) -> Term {
        self.rebuilt(&mut |term| match term {
            Term::Lit(lit) => Some(Term::Lit(literal::unbounded(lit))),
            Term::Length(_, list) => Some(list.clone().unbounded().length(Num::BigInt)),
            _ => None,
        })
    }

    /// The first code in the term whose meaning it cannot say.
    pub fn unknown(&self) -> Option<&Unsupported> {
        match self {
            Term::Unsupported(why) => Some(why),
            term => term.children().into_iter().find_map(Term::unknown),
        }
    }

    pub(crate) fn holds_function(&self) -> bool {
        matches!(self, Term::Function(_)) || self.children().into_iter().any(Term::holds_function)
    }

    /// How many terms it is made of.
    pub(crate) fn size(&self) -> usize {
        1 + self.children().into_iter().map(Term::size).sum::<usize>()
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

fn held(op: BinOp, left: Term, right: Term) -> Term {
    match (left, right) {
        (unknown @ Term::Unsupported(_), _) | (_, unknown @ Term::Unsupported(_)) => unknown,
        (left, right) => Term::Binary(op, Box::new(left), Box::new(right)),
    }
}

/// `equal`, but for unknown code that the answer does not need: the program
/// runs it all the same.
fn compared(op: BinOp, left: Term, right: Term) -> Term {
    if left.unknown().or_else(|| right.unknown()).is_none() {
        return equal(op, left, right);
    }
    let ran = Term::Tuple(vec![left.clone(), right.clone()]);
    equal(op, left, right).after(&ran)
}

/// Equality of values, by their parts where those are known.
fn equal(op: BinOp, left: Term, right: Term) -> Term {
    let all = |left: Vec<Term>, right: Vec<Term>| {
        (left.into_iter().zip(right)).fold(Term::bool(true), |known, (left, right)| {
            Term::and(known, equal(BinOp::Eq, left, right))
        })
    };
    match (left, right) {
        (Term::Lit(left), Term::Lit(right)) => match literal::binary(BinOp::Eq, &left, &right) {
            Some(lit) => Term::Lit(lit),
            None => held(op, Term::Lit(left), Term::Lit(right)),
        },
        (Term::Con(left, _), Term::Con(right, _)) if left != right => Term::bool(false),
        (Term::Con(_, left), Term::Con(_, right)) | (Term::Tuple(left), Term::Tuple(right)) => {
            all(left, right)
        }
        (Term::List(left), Term::List(right)) if left.len() != right.len() => Term::bool(false),
        (Term::List(left), Term::List(right)) => all(left, right),
        (Term::Record(left), Term::Record(right)) => {
            let values = |fields: Vec<(String, Term)>| fields.into_iter().map(|(_, v)| v).collect();
            all(values(left), values(right))
        }
        // a constructor without fields is a question about the other value
        (Term::Con(con, fields), value) | (value, Term::Con(con, fields)) if fields.is_empty() => {
            value.is(&con)
        }
        (left, right) => held(op, left, right),
    }
}
