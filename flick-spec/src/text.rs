//! Terms as a reader of the source would write them. What generated code
//! wraps a value in has no name there, so it is left out.

use std::fmt;

use flick_ir::{BinOp, Lit};

use crate::term::{Given, Term};

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Term::Given(Given::State) => f.write_str("state"),
            Term::Given(Given::Input) => f.write_str("input"),
            Term::Lit(lit) => literal(lit, f),
            Term::Con(con, fields) => {
                f.write_str(&con.name)?;
                fields
                    .iter()
                    .try_for_each(|field| write!(f, " {}", Atom(field)))
            }
            Term::Tuple(items) => all("(", items, ", ", ")", f),
            Term::List(items) => all("[", items, ", ", "]", f),
            Term::Record(fields) => {
                f.write_str("{ ")?;
                for (i, (label, value)) in fields.iter().enumerate() {
                    let before = if i == 0 { "" } else { "; " };
                    write!(f, "{before}{label} = {value}")?;
                }
                f.write_str(" }")
            }
            Term::Field(value, label) => write!(f, "{}.{label}", Atom(value)),
            Term::Item(value, index) => write!(f, "{}.{index}", Atom(value)),
            Term::Rest(value, n) => write!(f, "{}[{n}..]", Atom(value)),
            Term::Length(_, value) => write!(f, "{}.length", Atom(value)),
            // a value and the record it holds read the same
            Term::Part(value, con, index) if con.name.contains('$') => match index {
                0 => write!(f, "{}.phase", Atom(value)),
                _ => write!(f, "{}", Atom(value)),
            },
            // the rule names the input
            Term::Part(value, _, 0) if **value == Term::Given(Given::Input) => write!(f, "input"),
            Term::Part(value, con, 0) => write!(f, "{}.{}", Atom(value), con.name),
            Term::Part(value, con, index) => write!(f, "{}.{}.{index}", Atom(value), con.name),
            Term::Is(value, con) => write!(f, "{} is {}", Atom(value), con.name),
            Term::Binary(op, left, right) => {
                let op = if *op == BinOp::ListConcat {
                    "++"
                } else {
                    op.symbol()
                };
                write!(f, "{} {op} {}", Atom(left), Atom(right))
            }
            Term::Not(value) => write!(f, "not {}", Atom(value)),
            Term::Neg(_, value) => write!(f, "-{}", Atom(value)),
            Term::If(test, yes, no) => write!(f, "if {test} then {yes} else {no}"),
            Term::Unsupported(why) => write!(f, "<{}>", why.what),
            Term::Function(_) => f.write_str("<a function>"),
        }
    }
}

/// A phase as a machine names it: one inside another is `Open.Dirty`.
pub struct Path<'a>(pub &'a Term);

impl fmt::Display for Path<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match (self.0, inside(self.0)) {
            (Term::Con(con, _), Some(held)) => write!(f, "{}.{}", con.name, Path(held)),
            (Term::Con(con, _), None) => f.write_str(&con.name),
            (other, _) => other.fmt(f),
        }
    }
}

/// The one of `phases` that a value is in, and the part of the value that says
/// so. What the last state of a path holds is no part of its name.
pub fn innermost<'t>(phases: &[String], value: &'t Term) -> (String, &'t Term) {
    let mut name = String::new();
    let mut at = value;
    while let Term::Con(con, fields) = at {
        name.push_str(&con.name);
        match &fields[..] {
            [held] if !phases.contains(&name) => at = held,
            _ => break,
        }
        name.push('.');
    }
    (name, at)
}

pub fn phase_of(phases: &[String], value: &Term) -> String {
    innermost(phases, value).0
}

/// The phase inside this one: what a constructor holds whose one field is of
/// a type with its name.
// shortcut: `Failed Failed` with a type `Failed` of the user shows as
// `Failed.Lost`; ask the layout when a tool compares these names
fn inside(phase: &Term) -> Option<&Term> {
    let Term::Con(con, fields) = phase else {
        return None;
    };
    let [held] = &fields[..] else {
        return None;
    };
    let mut value = held;
    while let Term::If(_, yes, _) = value {
        value = yes;
    }
    let is_phase =
        matches!(value, Term::Con(of, _) if of.module == con.module && of.ty == con.name);
    is_phase.then_some(held)
}

/// A term inside another one.
struct Atom<'a>(&'a Term);

impl fmt::Display for Atom<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let alone = match self.0 {
            Term::Con(_, fields) => fields.is_empty(),
            Term::Is(..) | Term::Binary(..) | Term::Not(_) | Term::Neg(..) | Term::If(..) => false,
            _ => true,
        };
        if alone {
            self.0.fmt(f)
        } else {
            write!(f, "({})", self.0)
        }
    }
}

fn all(
    open: &str,
    items: &[Term],
    between: &str,
    close: &str,
    f: &mut fmt::Formatter<'_>,
) -> fmt::Result {
    f.write_str(open)?;
    for (i, item) in items.iter().enumerate() {
        write!(f, "{}{item}", if i == 0 { "" } else { between })?;
    }
    f.write_str(close)
}

fn literal(lit: &Lit, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match lit {
        Lit::Int(x) => write!(f, "{x}"),
        Lit::Int8(x) => write!(f, "{x}i8"),
        Lit::Int16(x) => write!(f, "{x}i16"),
        Lit::Int64(x) => write!(f, "{x}i64"),
        Lit::UInt8(x) => write!(f, "{x}u8"),
        Lit::UInt16(x) => write!(f, "{x}u16"),
        Lit::UInt32(x) => write!(f, "{x}u32"),
        Lit::UInt64(x) => write!(f, "{x}u64"),
        Lit::Float(x) => write!(f, "{x:?}"),
        Lit::Float32(x) => write!(f, "{x:?}f32"),
        Lit::BigInt(digits) => write!(f, "{digits}n"),
        Lit::String(text) => write!(f, "{text:?}"),
        Lit::Bool(value) => write!(f, "{value}"),
        Lit::Unit => f.write_str("()"),
    }
}
