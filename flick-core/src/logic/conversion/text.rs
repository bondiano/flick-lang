//! The kernel's own operations of `Symbol` on text: cases, code points,
//! slices and splits in UTF-16 code units. They follow the checker's
//! `types/row_functions.rs` step for step and share only the case table,
//! `String.CaseData`, which an exhaustive test holds to the runtime's.

use flick_ir::Lang;

use super::reduce::{Kernel, MAX_SYMBOL_BYTES, Stop};
use super::values::index;
use crate::types::symbol_case::{lower, upper};
use crate::types::{Index, Type};

impl Kernel<'_> {
    pub(super) fn text_primitive(&mut self, op: Lang, args: &[Type]) -> Result<Type, Stop> {
        match (op, args) {
            (Lang::SymbolUpper | Lang::SymbolLower, [s]) => {
                let s = self.symbol(s)?;
                let cased = if op == Lang::SymbolUpper {
                    upper(&s)
                } else {
                    lower(&s)
                };
                if cased.len() > MAX_SYMBOL_BYTES {
                    return Err(Stop::Limit(format!(
                        "a cased symbol of more than {MAX_SYMBOL_BYTES} UTF-8 bytes"
                    )));
                }
                Ok(Type::Symbol(cased))
            }
            (Lang::SymbolCodePoint, [c]) => match self.unfolded(c)? {
                Type::Index(i) => match *i {
                    Index::Char(c) => Ok(index(Index::Int(u32::from(c).into()))),
                    _ => Err(Stop::Stuck),
                },
                _ => Err(Stop::Stuck),
            },
            (Lang::SymbolSlice, [start, end, s]) => {
                let start = self.number(start)?;
                let end = self.number(end)?;
                let s = self.symbol(s)?;
                slice(&s, start, end).map(Type::Symbol)
            }
            (Lang::SymbolSplit, [separator, s]) => {
                let separator = self.symbol(separator)?;
                let s = self.symbol(s)?;
                let parts = if separator.is_empty() {
                    if s.chars().any(|c| c.len_utf16() == 2) {
                        return Err(Stop::Domain(
                            "`Symbol.Split \"\"` cuts a surrogate pair".to_owned(),
                        ));
                    }
                    s.chars().map(|c| Type::Symbol(c.to_string())).collect()
                } else {
                    s.split(separator.as_str())
                        .map(|p| Type::Symbol(p.to_owned()))
                        .collect()
                };
                Ok(index(Index::List(parts)))
            }
            _ => Err(Stop::Stuck),
        }
    }

    fn symbol(&mut self, t: &Type) -> Result<String, Stop> {
        match self.unfolded(t)? {
            Type::Symbol(s) => Ok(s),
            _ => Err(Stop::Stuck),
        }
    }

    fn number(&mut self, t: &Type) -> Result<i128, Stop> {
        match self.unfolded(t)? {
            Type::Index(i) => match *i {
                Index::Int(n) => Ok(n),
                _ => Err(Stop::Stuck),
            },
            _ => Err(Stop::Stuck),
        }
    }
}

/// The units of `s` from `start` up to `end`, each clamped to the length: a
/// bound between the two units of a scalar is outside the domain.
fn slice(s: &str, start: i128, end: i128) -> Result<String, Stop> {
    let mut bounds = vec![0_i128];
    for c in s.chars() {
        let last = *bounds.last().unwrap_or(&0);
        bounds.push(last + if c.len_utf16() == 2 { 2 } else { 1 });
    }
    let units = *bounds.last().unwrap_or(&0);
    let (start, end) = (start.clamp(0, units), end.clamp(0, units));
    if start >= end {
        return Ok(String::new());
    }
    let at = |bound: i128| bounds.iter().position(|&b| b == bound);
    match (at(start), at(end)) {
        (Some(from), Some(to)) => Ok(s.chars().skip(from).take(to - from).collect()),
        _ => Err(Stop::Domain(
            "`Symbol.Slice` cuts a surrogate pair".to_owned(),
        )),
    }
}
