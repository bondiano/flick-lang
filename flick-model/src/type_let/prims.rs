//! The primitives of type-level data in the model, specified on their own
//! rather than borrowed from flick-core: arithmetic is exact on `BigInt`,
//! and a value outside the 128 bits of an index, a `Nat` below 0 or a zero
//! divisor gives no value, so the call waits; `/` and `%` are Euclidean,
//! their remainder never negative. A symbol is taken apart and joined by
//! Unicode scalars, as written, and measured in UTF-16 code units; only
//! its case comes from flick-core, whose reading of `String.CaseData` is
//! the runtime's table.

use flick_core::types::{self as fc, lang::Lang};
use num_bigint::BigInt;

use crate::syntax::Path;
use crate::translate::types::Types;
use crate::translate::types::index::INDEX;
use crate::types::{Type, Var};

/// The size flick-core gives a computed symbol.
const MAX_SYMBOL_BYTES: usize = 1024 * 1024;

/// `a op b` of the numbers `a` and `b`, `None` outside the domain; `nat`
/// when the result is a natural number.
pub(super) fn arithmetic(op: fc::Op, a: &BigInt, b: &BigInt, nat: bool) -> Option<BigInt> {
    let zero = BigInt::from(0);
    let result = match op {
        fc::Op::Add => a + b,
        fc::Op::Sub => a - b,
        fc::Op::Mul => a * b,
        fc::Op::Div | fc::Op::Rem if *b == zero => return None,
        fc::Op::Div | fc::Op::Rem => {
            // truncated, then moved so the remainder is at least 0
            let (mut q, mut r) = (a / b, a % b);
            if r < zero {
                if *b > zero {
                    q -= 1;
                    r += b;
                } else {
                    q += 1;
                    r -= b;
                }
            }
            if op == fc::Op::Div { q } else { r }
        }
        _ => return None,
    };
    let limit = BigInt::from(1) << 127;
    let inside = -&limit <= result && result < limit;
    (inside && !(nat && result < zero)).then_some(result)
}

/// The number a constant of index data stands for.
pub(super) fn number(t: &Type) -> Option<BigInt> {
    match t {
        Type::Con(p) if &*p.module == INDEX => p.name.parse().ok(),
        _ => None,
    }
}

/// The constant of the number `n`.
pub(super) fn constant(n: &BigInt) -> Type {
    Type::con(INDEX, &n.to_string())
}

/// An operation of `Symbol` applied to `args`, if `fun` is one and its
/// arguments are known. Cases follow flick-core's reading of
/// `String.CaseData`, the runtime's table; lengths and positions count
/// UTF-16 code units, and one inside a surrogate pair gives no value.
pub(super) fn symbol_call(fun: &Path, args: &[Type]) -> Option<Type> {
    let op = [
        Lang::SymbolUncons,
        Lang::SymbolCons,
        Lang::SymbolAppend,
        Lang::SymbolUpper,
        Lang::SymbolLower,
        Lang::SymbolCodePoint,
        Lang::SymbolSlice,
        Lang::SymbolSplit,
    ]
    .into_iter()
    .find(|op| {
        let item = fc::lang::item(*op);
        *fun.module == *item.module && *fun.name == *item.name
    })?;
    let joined = |a: String, b: String| {
        (a.len() + b.len() <= MAX_SYMBOL_BYTES).then(|| Types::symbol(&(a + &b)))
    };
    match (op, args) {
        (Lang::SymbolUncons, [s]) => {
            let s = text(s, '"')?;
            let mut chars = s.chars();
            let lang = |l| {
                let item = fc::lang::item(l);
                Type::con(&item.module, &item.name)
            };
            Some(match chars.next() {
                None => lang(Lang::RowNone),
                Some(c) => Type::app(
                    lang(Lang::RowSome),
                    Type::Tuple([Types::char(c), Types::symbol(chars.as_str())].into()),
                ),
            })
        }
        (Lang::SymbolCons, [c, s]) => joined(text(c, '\'')?, text(s, '"')?),
        (Lang::SymbolAppend, [a, b]) => joined(text(a, '"')?, text(b, '"')?),
        (Lang::SymbolUpper, [s]) => joined(fc::symbol_case::upper(&text(s, '"')?), String::new()),
        (Lang::SymbolLower, [s]) => joined(fc::symbol_case::lower(&text(s, '"')?), String::new()),
        (Lang::SymbolCodePoint, [c]) => {
            let c = text(c, '\'')?.chars().next()?;
            Some(constant(&BigInt::from(u32::from(c))))
        }
        (Lang::SymbolSlice, [start, end, s]) => {
            let s = text(s, '"')?;
            // the UTF-16 position each scalar starts at, and the end
            let mut starts = vec![0_usize];
            for c in s.chars() {
                starts.push(starts[starts.len() - 1] + c.len_utf16());
            }
            let units = starts[starts.len() - 1];
            let clamp = |t: &Type| {
                let n = number(t)?;
                Some(if n > BigInt::from(units) {
                    units
                } else {
                    usize::try_from(n).ok()?
                })
            };
            let (start, end) = (clamp(start)?, clamp(end)?);
            if start >= end {
                return Some(Types::symbol(""));
            }
            let from = starts.iter().position(|&u| u == start)?;
            let to = starts.iter().position(|&u| u == end)?;
            Some(Types::symbol(
                &s.chars().skip(from).take(to - from).collect::<String>(),
            ))
        }
        (Lang::SymbolSplit, [separator, s]) => {
            let (separator, s) = (text(separator, '"')?, text(s, '"')?);
            let parts: Vec<String> = if separator.is_empty() {
                if s.chars().any(|c| c.len_utf16() == 2) {
                    return None;
                }
                s.chars().map(String::from).collect()
            } else {
                s.split(separator.as_str()).map(str::to_owned).collect()
            };
            let item = |name: &str| Type::con(INDEX, name);
            Some(parts.iter().rev().fold(item("Nil"), |tail, part| {
                Type::app(Type::app(item("Cons"), Types::symbol(part)), tail)
            }))
        }
        _ => None,
    }
}

/// `Services.HasName` or `Errors.HasName` applied to rows, if `fun` is one
/// and the answer is known: `Yes` when the row holds the one name of the
/// query, `No` when each unknown part of it lacks the name. A query of no
/// name or several is outside the domain, and gives nothing either.
pub(super) fn has_name(fun: &Path, args: &[Type]) -> Option<Type> {
    let is = |op| {
        let item = fc::lang::item(op);
        *fun.module == *item.module && *fun.name == *item.name
    };
    if !is(Lang::ServicesHasName) && !is(Lang::ErrorsHasName) {
        return None;
    }
    let [Type::Errors(query), Type::Errors(row)] = args else {
        return None;
    };
    let mut names = query.elems.keys();
    let (Some(name), None, true) = (names.next(), names.next(), query.vars.is_empty()) else {
        return None;
    };
    let answer = |l| {
        let item = fc::lang::item(l);
        Some(Type::con(&item.module, &item.name))
    };
    if row.elems.contains_key(name) {
        return answer(Lang::RowYes);
    }
    let lacks = |v| row.less.contains(&(Var::clone(v), name.clone()));
    if row.vars.iter().all(lacks) {
        answer(Lang::RowNo)
    } else {
        None
    }
}

/// The text of a character or a symbol constant, which holds it as `{:?}`
/// writes it between `quote`s.
fn text(t: &Type, quote: char) -> Option<String> {
    let Type::Con(p) = t else { return None };
    if *p.module != *INDEX {
        return None;
    }
    let inner = p.name.strip_prefix(quote)?.strip_suffix(quote)?;
    let mut out = String::new();
    let mut chars = inner.chars();
    while let Some(c) = chars.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        out.push(match chars.next()? {
            'n' => '\n',
            't' => '\t',
            'r' => '\r',
            '0' => '\0',
            'u' => {
                let rest = chars.as_str();
                let close = rest.find('}')?;
                let code = u32::from_str_radix(rest.get(1..close)?, 16).ok()?;
                chars = rest[close + 1..].chars();
                char::from_u32(code)?
            }
            // `\\`, `\"` and `\'`
            c => c,
        });
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn n(v: i128) -> BigInt {
        BigInt::from(v)
    }

    #[test]
    fn arithmetic_is_exact_within_128_bits() {
        let max = (BigInt::from(1) << 127) - 1;
        let big = n(i128::from(u64::MAX));
        assert_eq!(arithmetic(fc::Op::Add, &big, &n(1), true), Some(big + 1));
        assert_eq!(arithmetic(fc::Op::Add, &max, &n(1), false), None);
        assert_eq!(arithmetic(fc::Op::Sub, &n(0), &n(1), true), None);
        assert_eq!(arithmetic(fc::Op::Sub, &n(0), &n(1), false), Some(n(-1)));
        assert_eq!(arithmetic(fc::Op::Rem, &n(-7), &n(4), false), Some(n(1)));
        assert_eq!(arithmetic(fc::Op::Div, &n(-7), &n(4), false), Some(n(-2)));
        assert_eq!(arithmetic(fc::Op::Rem, &n(7), &n(-4), false), Some(n(3)));
        assert_eq!(arithmetic(fc::Op::Div, &n(7), &n(-4), false), Some(n(-1)));
        assert_eq!(arithmetic(fc::Op::Rem, &n(5), &n(0), false), None);
    }

    #[test]
    fn symbols_split_and_join_by_scalars() {
        let s = |t: &str| Types::symbol(t);
        let uncons = Path::new("Symbol", "Uncons");
        let split = symbol_call(&uncons, &[s("e\u{301}\n")]).expect("a symbol");
        let Type::App(_, pair) = split else {
            panic!("`Some` of a pair")
        };
        let parts = Type::Tuple([Types::char('e'), s("\u{301}\n")].into());
        assert_eq!(*pair, parts);
        let cons = Path::new("Symbol", "Cons");
        assert_eq!(
            symbol_call(&cons, &[Types::char('🙂'), s("ё")]),
            Some(s("🙂ё"))
        );
        assert_eq!(text(&Types::char('\''), '\''), Some("'".to_owned()));
    }
}
