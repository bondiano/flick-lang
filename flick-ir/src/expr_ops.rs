//! Helper methods on [`Pat`] and [`Lit`].

use super::{Lit, Pat};

impl Pat {
    /// Names the pattern binds, in order.
    pub fn binders<'a>(&'a self, out: &mut Vec<&'a str>) {
        match self {
            Pat::Bind(name) => out.push(name),
            Pat::Wild | Pat::Lit(_) => {}
            Pat::Tuple(items) | Pat::Con(_, items) => {
                for p in items {
                    p.binders(out);
                }
            }
            Pat::List(items, rest) => {
                for p in items.iter().chain(rest.as_deref()) {
                    p.binders(out);
                }
            }
            Pat::Record(fields) => {
                for (_, p) in fields {
                    p.binders(out);
                }
            }
            // every alternative binds the same names
            Pat::Or(alternatives) => {
                if let Some(first) = alternatives.first() {
                    first.binders(out);
                }
            }
            Pat::As(inner, name) => {
                inner.binders(out);
                out.push(name);
            }
        }
    }

    /// Whether every value matches.
    pub fn irrefutable(&self) -> bool {
        match self {
            Pat::Wild | Pat::Bind(_) | Pat::Lit(Lit::Unit) => true,
            Pat::Tuple(items) => items.iter().all(Pat::irrefutable),
            Pat::Record(fields) => fields.iter().all(|(_, p)| p.irrefutable()),
            Pat::Or(alternatives) => alternatives.iter().any(Pat::irrefutable),
            Pat::As(inner, _) => inner.irrefutable(),
            Pat::List(items, rest) => items.is_empty() && rest.is_some(),
            Pat::Lit(_) | Pat::Con(..) => false,
        }
    }
}

// equality is of bits, so a literal equals itself, also a NaN
impl Eq for Lit {}

impl PartialEq for Lit {
    fn eq(&self, other: &Lit) -> bool {
        match (self, other) {
            (Lit::Int(a), Lit::Int(b)) => a == b,
            (Lit::Int8(a), Lit::Int8(b)) => a == b,
            (Lit::Int16(a), Lit::Int16(b)) => a == b,
            (Lit::Int64(a), Lit::Int64(b)) => a == b,
            (Lit::UInt8(a), Lit::UInt8(b)) => a == b,
            (Lit::UInt16(a), Lit::UInt16(b)) => a == b,
            (Lit::UInt32(a), Lit::UInt32(b)) => a == b,
            (Lit::UInt64(a), Lit::UInt64(b)) => a == b,
            (Lit::Float(a), Lit::Float(b)) => {
                a.to_bits() == b.to_bits() || a.is_nan() && b.is_nan()
            }
            (Lit::Float32(a), Lit::Float32(b)) => {
                a.to_bits() == b.to_bits() || a.is_nan() && b.is_nan()
            }
            (Lit::BigInt(a), Lit::BigInt(b)) | (Lit::String(a), Lit::String(b)) => a == b,
            (Lit::Bool(a), Lit::Bool(b)) => a == b,
            (Lit::Unit, Lit::Unit) => true,
            _ => false,
        }
    }
}
