//! Pattern structure and literals shared with expression translation.

use std::rc::Rc;

use flick_core::ir;

use super::con;
use crate::syntax::{Lit, Name, Pat};

pub fn pat(p: &ir::Pat) -> Pat {
    match p {
        ir::Pat::Wild => Pat::Wild,
        ir::Pat::Bind(x) => Pat::Var(x.as_str().into()),
        ir::Pat::Lit(l) => lit(l).map_or(Pat::Or(Rc::from([])), Pat::Lit),
        ir::Pat::Tuple(ps) if ps.is_empty() => Pat::Lit(Lit::Unit),
        ir::Pat::Tuple(ps) => Pat::Tuple(ps.iter().map(pat).collect()),
        ir::Pat::List(ps, rest) => Pat::List(
            ps.iter().map(pat).collect(),
            rest.as_ref().map(|r| Rc::new(pat(r))),
        ),
        ir::Pat::Record(fs) => Pat::Record(
            fs.iter()
                .map(|(l, p)| (Name::from(l.as_str()), pat(p)))
                .collect(),
        ),
        // the IR binds a value's dictionaries after its fields; the model
        // holds them first
        ir::Pat::Con(c, ps) => {
            let (fields, dicts) = ps.split_at(ps.len() - c.dicts.min(ps.len()));
            Pat::Con(con(c), dicts.iter().chain(fields).map(pat).collect())
        }
        ir::Pat::Or(ps) => Pat::Or(ps.iter().map(pat).collect()),
        ir::Pat::As(inner, x) => Pat::As(Rc::new(pat(inner)), x.as_str().into()),
    }
}

pub(super) fn lit(l: &ir::Lit) -> Option<Lit> {
    Some(match l {
        ir::Lit::Int(i) => Lit::Int(*i),
        ir::Lit::Int8(i) => Lit::Int8(*i),
        ir::Lit::Int16(i) => Lit::Int16(*i),
        ir::Lit::Int64(i) => Lit::Int64(*i),
        ir::Lit::UInt8(i) => Lit::UInt8(*i),
        ir::Lit::UInt16(i) => Lit::UInt16(*i),
        ir::Lit::UInt32(i) => Lit::UInt32(*i),
        ir::Lit::UInt64(i) => Lit::UInt64(*i),
        ir::Lit::Float(x) => Lit::Float(*x),
        ir::Lit::Float32(x) => Lit::Float32(*x),
        ir::Lit::String(s) => Lit::String(s.as_str().into()),
        ir::Lit::Bool(b) => Lit::Bool(*b),
        ir::Lit::Unit => Lit::Unit,
        ir::Lit::BigInt(text) => Lit::BigInt(big_literal(text)?),
    })
}

fn big_literal(text: &str) -> Option<num_bigint::BigInt> {
    let (negative, digits) = text.strip_prefix('-').map_or((false, text), |s| (true, s));
    let (radix, digits) = match digits.get(..2).map(str::to_ascii_lowercase).as_deref() {
        Some("0x") => (16, &digits[2..]),
        Some("0o") => (8, &digits[2..]),
        Some("0b") => (2, &digits[2..]),
        _ => (10, digits),
    };
    num_bigint::BigInt::parse_bytes(digits.as_bytes(), radix).map(|n| if negative { -n } else { n })
}
