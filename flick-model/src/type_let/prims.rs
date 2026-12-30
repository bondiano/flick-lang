//! Primitives of type-level index reduction in the model, specified
//! independently of `flick-core`: exact 128-bit `BigInt` arithmetic with
//! Euclidean `/` and `%`, Unicode-scalar `Symbol.{Uncons,Cons,Append,CodePoint}`,
//! UTF-16 `Symbol.{Slice,Split}` and `String.CaseData` `Symbol.{Upper,Lower}`,
//! `Services.HasName` / `Errors.HasName`, and closed structural-record
//! `Row.{Labels,Lookup,HasKey,MapTypes,FilterKeys,RenameKeys,Overlay}` in
//! canonical UTF-16 label order.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use flick_core::source::SourceMap;
use flick_core::syntax::kind::SyntaxKind;
use flick_core::syntax::lexer::lex;
use flick_core::types::{self as fc, lang::Lang};
use num_bigint::BigInt;

use super::Stop;
use super::matching::is_neutral;
use crate::syntax::{Name, Path};
use crate::translate::types::Types;
use crate::translate::types::index::{GAP, INDEX};
use crate::types::{Fields, Row, Type, Var};

/// Maximum UTF-8 byte length of a computed symbol (`docs/formal/type-level.md`).
const MAX_SYMBOL_BYTES: usize = 1024 * 1024;

/// Exact arithmetic on 128-bit signed or non-negative (`nat`) integers.
pub(super) fn arithmetic(op: fc::Op, a: &BigInt, b: &BigInt, nat: bool) -> Result<BigInt, Stop> {
    let zero = BigInt::from(0);
    let result = match op {
        fc::Op::Add => a + b,
        fc::Op::Sub if nat && a < b => {
            return Err(Stop::Domain(format!("`{a} - {b}` is below 0 for a `Nat`")));
        }
        fc::Op::Sub => a - b,
        fc::Op::Mul => a * b,
        fc::Op::Div | fc::Op::Rem if *b == zero => {
            return Err(Stop::Domain(format!("`{a}` is divided by zero")));
        }
        fc::Op::Div | fc::Op::Rem => {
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
        _ => {
            return Err(Stop::Domain(format!(
                "`{op:?}` is not an arithmetic operator"
            )));
        }
    };
    let limit: BigInt = BigInt::from(1) << 127;
    if -&limit <= result && result < limit {
        Ok(result)
    } else {
        Err(Stop::Limit(format!(
            "`{op:?}` of {a} and {b} leaves 128 bits"
        )))
    }
}

/// The integer an index constant stands for.
pub(super) fn number(t: &Type) -> Option<BigInt> {
    match t {
        Type::Con(p) if &*p.module == INDEX => p.name.parse().ok(),
        _ => None,
    }
}

/// The constant representing integer `n`.
pub(super) fn constant(n: &BigInt) -> Type {
    Type::con(INDEX, &n.to_string())
}

/// `Succ n`, folding into an integer constant when `n` is a known integer.
pub(super) fn succ(n: Type) -> Result<Type, Stop> {
    match number(&n) {
        Some(v) => arithmetic(fc::Op::Add, &v, &BigInt::from(1), false).map(|next| constant(&next)),
        None => Ok(Type::app(Type::con(INDEX, "Succ"), n)),
    }
}

/// `Cons head tail` in the model's rigid index list spine.
pub(super) fn cons(head: Type, tail: Type) -> Type {
    Type::app(Type::app(Type::con(INDEX, "Cons"), head), tail)
}

fn lang_con(item: Lang) -> Type {
    let info = fc::lang::item(item);
    Type::con(&info.module, &info.name)
}

/// Resolves a module/name path to a built-in type-level primitive, if any.
pub(super) fn primitive_by_path(path: &Path) -> Option<Lang> {
    [
        Lang::SymbolUncons,
        Lang::SymbolCons,
        Lang::SymbolAppend,
        Lang::SymbolUpper,
        Lang::SymbolLower,
        Lang::SymbolCodePoint,
        Lang::SymbolSlice,
        Lang::SymbolSplit,
        Lang::ServicesHasName,
        Lang::ErrorsHasName,
        Lang::RowLabels,
        Lang::RowLookup,
        Lang::RowHasKey,
        Lang::RowOverlay,
        Lang::RowMapTypes,
        Lang::RowFilterKeys,
        Lang::RowRenameKeys,
    ]
    .into_iter()
    .find(|op| {
        let item = fc::lang::item(*op);
        *path.module == *item.module && *path.name == *item.name
    })
}

/// Evaluates a saturated `Builtin::Row(op)` call using `normal` to normalize
/// and unfold head aliases of arguments and callback results.
pub(super) fn primitive(
    op: Lang,
    args: &[Type],
    normal: &mut dyn FnMut(&Type) -> Result<Type, Stop>,
) -> Result<Type, Stop> {
    match op {
        Lang::SymbolUncons
        | Lang::SymbolCons
        | Lang::SymbolAppend
        | Lang::SymbolUpper
        | Lang::SymbolLower
        | Lang::SymbolCodePoint
        | Lang::SymbolSlice
        | Lang::SymbolSplit => symbol_op(op, args, normal),
        Lang::ServicesHasName | Lang::ErrorsHasName => has_name_op(op, args, normal),
        Lang::RowLabels
        | Lang::RowLookup
        | Lang::RowHasKey
        | Lang::RowOverlay
        | Lang::RowMapTypes
        | Lang::RowFilterKeys
        | Lang::RowRenameKeys => row_op(op, args, normal),
        _ => Err(Stop::Domain(format!(
            "`{}` is not a type-level primitive",
            fc::lang::item(op).label
        ))),
    }
}

fn symbol_arg(t: &Type) -> Result<String, Stop> {
    if let Some(s) = text(t, '"') {
        Ok(s)
    } else if is_neutral(t) {
        Err(Stop::Stuck)
    } else {
        Err(Stop::Domain(format!("expected a `Symbol`, found `{t}`")))
    }
}

fn char_arg(t: &Type) -> Result<char, Stop> {
    if let Some(s) = text(t, '\'')
        && let Some(c) = s.chars().next()
        && s.chars().nth(1).is_none()
    {
        Ok(c)
    } else if is_neutral(t) {
        Err(Stop::Stuck)
    } else {
        Err(Stop::Domain(format!("expected a `Char`, found `{t}`")))
    }
}

fn number_arg(t: &Type) -> Result<BigInt, Stop> {
    if let Some(n) = number(t) {
        Ok(n)
    } else if is_neutral(t) {
        Err(Stop::Stuck)
    } else {
        Err(Stop::Domain(format!("expected a number, found `{t}`")))
    }
}

fn joined(a: &str, b: &str, label: &str) -> Result<Type, Stop> {
    if a.len().saturating_add(b.len()) > MAX_SYMBOL_BYTES {
        return Err(Stop::Limit(format!(
            "{label} makes a symbol of more than {MAX_SYMBOL_BYTES} UTF-8 bytes"
        )));
    }
    Ok(Types::symbol(&format!("{a}{b}")))
}

fn symbol_op(
    op: Lang,
    args: &[Type],
    normal: &mut dyn FnMut(&Type) -> Result<Type, Stop>,
) -> Result<Type, Stop> {
    match (op, args) {
        (Lang::SymbolUncons, [s]) => {
            let s = symbol_arg(&normal(s)?)?;
            let mut chars = s.chars();
            Ok(match chars.next() {
                None => lang_con(Lang::RowNone),
                Some(c) => Type::app(
                    lang_con(Lang::RowSome),
                    Type::Tuple([Types::char(c), Types::symbol(chars.as_str())].into()),
                ),
            })
        }
        (Lang::SymbolCons, [c, s]) => {
            let c = char_arg(&normal(c)?)?;
            let s = symbol_arg(&normal(s)?)?;
            joined(c.encode_utf8(&mut [0; 4]), &s, "Symbol.Cons")
        }
        (Lang::SymbolAppend, [a, b]) => {
            let a = symbol_arg(&normal(a)?)?;
            let b = symbol_arg(&normal(b)?)?;
            joined(&a, &b, "Symbol.Append")
        }
        (Lang::SymbolUpper | Lang::SymbolLower, [s]) => {
            let s = symbol_arg(&normal(s)?)?;
            let cased = if op == Lang::SymbolUpper {
                fc::symbol_case::upper(&s)
            } else {
                fc::symbol_case::lower(&s)
            };
            joined(&cased, "", &fc::lang::item(op).label)
        }
        (Lang::SymbolCodePoint, [c]) => {
            let c = char_arg(&normal(c)?)?;
            Ok(constant(&BigInt::from(u32::from(c))))
        }
        (Lang::SymbolSlice, [start, end, s]) => {
            let start = number_arg(&normal(start)?)?;
            let end = number_arg(&normal(end)?)?;
            let s = symbol_arg(&normal(s)?)?;
            let mut starts = vec![0_usize];
            for c in s.chars() {
                starts.push(starts[starts.len() - 1] + c.len_utf16());
            }
            let units = starts[starts.len() - 1];
            let clamp = |n: &BigInt| -> Result<usize, Stop> {
                if n > &BigInt::from(units) {
                    Ok(units)
                } else {
                    usize::try_from(n).map_err(|_| {
                        Stop::Domain(format!("`Symbol.Slice` index `{n}` is negative"))
                    })
                }
            };
            let (start, end) = (clamp(&start)?, clamp(&end)?);
            if start >= end {
                return Ok(Types::symbol(""));
            }
            let Some(from) = starts.iter().position(|&u| u == start) else {
                return Err(Stop::Domain(format!(
                    "`Symbol.Slice` start {start} cuts a surrogate pair"
                )));
            };
            let Some(to) = starts.iter().position(|&u| u == end) else {
                return Err(Stop::Domain(format!(
                    "`Symbol.Slice` end {end} cuts a surrogate pair"
                )));
            };
            Ok(Types::symbol(
                &s.chars().skip(from).take(to - from).collect::<String>(),
            ))
        }
        (Lang::SymbolSplit, [separator, s]) => {
            let separator = symbol_arg(&normal(separator)?)?;
            let s = symbol_arg(&normal(s)?)?;
            let parts: Vec<String> = if separator.is_empty() {
                if s.chars().any(|c| c.len_utf16() == 2) {
                    return Err(Stop::Domain(
                        "`Symbol.Split` with empty separator cuts a surrogate pair".to_owned(),
                    ));
                }
                s.chars().map(String::from).collect()
            } else {
                s.split(separator.as_str()).map(str::to_owned).collect()
            };
            Ok(parts
                .iter()
                .rev()
                .fold(Type::con(INDEX, "Nil"), |tail, part| {
                    cons(Types::symbol(part), tail)
                }))
        }
        _ => Err(Stop::Stuck),
    }
}

fn as_row(t: &Type) -> Result<Row, Stop> {
    match t {
        Type::Errors(r) => Ok(r.clone()),
        Type::Var(v) => Ok(Row::var(v.clone())),
        other if is_neutral(other) => Err(Stop::Stuck),
        other => Err(Stop::Domain(format!("expected a row, found `{other}`"))),
    }
}

fn has_name_op(
    op: Lang,
    args: &[Type],
    normal: &mut dyn FnMut(&Type) -> Result<Type, Stop>,
) -> Result<Type, Stop> {
    let [query, row] = args else {
        return Err(Stop::Stuck);
    };
    let query = as_row(&normal(query)?)?;
    if !query.vars.is_empty() {
        return Err(Stop::Stuck);
    }
    let mut names = query.elems.keys();
    let (Some(name), None) = (names.next(), names.next()) else {
        return Err(Stop::Domain(format!(
            "`{}` asks for one name, and its first row names {}",
            fc::lang::item(op).label,
            query.elems.len()
        )));
    };
    let row = as_row(&normal(row)?)?;
    if row.elems.contains_key(name) {
        return Ok(lang_con(Lang::RowYes));
    }
    let lacks = |v: &Var| {
        !matches!(v, Var::Named(n) if n.starts_with(GAP))
            && row.less.contains(&(v.clone(), name.clone()))
    };
    if row.vars.iter().all(lacks) {
        Ok(lang_con(Lang::RowNo))
    } else {
        Err(Stop::Stuck)
    }
}

fn visible_record(
    op: Lang,
    record: &Type,
    normal: &mut dyn FnMut(&Type) -> Result<Type, Stop>,
) -> Result<Option<Fields>, Stop> {
    let mut current = record.clone();
    while let Type::Captured(inner, _) | Type::Bounded(inner, _) = &current {
        current = normal(inner)?;
    }
    match &current {
        Type::Record(fields) => Ok(Some(fields.clone())),
        Type::App(head, val) => {
            if let Type::App(con, lbl) = normal(head)?
                && matches!(&*con, Type::Con(p) if fc::lang::is(Lang::Field, &p.module, &p.name))
            {
                let lbl_norm = normal(&lbl)?;
                if let Some(label) = text(&lbl_norm, '"') {
                    return Ok(Some(Fields {
                        fields: BTreeMap::from([(Name::from(label.as_str()), (**val).clone())]),
                        tail: None,
                        excluded: BTreeSet::new(),
                    }));
                }
                if is_neutral(&lbl_norm) {
                    return Ok(None);
                }
            }
            if is_neutral(&current) {
                Ok(None)
            } else {
                Err(Stop::Domain(format!(
                    "`{}` requires a visible structural record, found `{current}`",
                    fc::lang::item(op).label
                )))
            }
        }
        other if is_neutral(other) => Ok(None),
        other => Err(Stop::Domain(format!(
            "`{}` requires a visible structural record, found `{other}`",
            fc::lang::item(op).label
        ))),
    }
}

fn row_op(
    op: Lang,
    args: &[Type],
    normal: &mut dyn FnMut(&Type) -> Result<Type, Stop>,
) -> Result<Type, Stop> {
    let (param, record_arg) = match (op, args) {
        (Lang::RowLabels, [record]) => (None, record),
        (_, [param, record]) => (Some(param), record),
        _ => return Err(Stop::Stuck),
    };
    let record = normal(record_arg)?;
    let visible = visible_record(op, &record, normal)?;
    if let (Lang::RowOverlay, Some(left_arg)) = (op, param) {
        let left = normal(left_arg)?;
        let (Some(l), Some(r)) = (visible_record(op, &left, normal)?, visible) else {
            return Err(Stop::Stuck);
        };
        return overlay(l, r, &record);
    }
    if let (Lang::RowLookup | Lang::RowHasKey, Some(label_arg)) = (op, param) {
        let key = symbol_arg(&normal(label_arg)?)?;
        let Some(row) = visible else {
            return Err(Stop::Stuck);
        };
        let lookup = op == Lang::RowLookup;
        if let Some(field) = row.fields.get(key.as_str()) {
            return Ok(if lookup {
                Type::app(lang_con(Lang::RowSome), field.clone())
            } else {
                lang_con(Lang::RowYes)
            });
        }
        if row.tail.is_none() || row.excluded.contains(key.as_str()) {
            return Ok(lang_con(if lookup { Lang::RowNone } else { Lang::RowNo }));
        }
        return Err(Stop::Stuck);
    }
    let Some(row) = visible.filter(|r| r.tail.is_none()) else {
        return Err(Stop::Stuck);
    };
    if op == Lang::RowLabels {
        let mut labels: Vec<String> = row.fields.keys().map(ToString::to_string).collect();
        flick_ir::sort_strings_utf16(&mut labels);
        return Ok(labels
            .into_iter()
            .rev()
            .fold(Type::con(INDEX, "Nil"), |tail, l| {
                cons(Types::symbol(&l), tail)
            }));
    }
    let Some(callback) = param else {
        return Err(Stop::Stuck);
    };
    transform_fields(op, row, callback, normal)
}

fn overlay(left: Fields, right: Fields, written_right: &Type) -> Result<Type, Stop> {
    if right.tail.is_some() {
        if left.fields.is_empty() && left.tail.is_none() {
            return Ok(written_right.clone());
        }
        return Err(Stop::Stuck);
    }
    let mut excluded = left.excluded;
    if left.tail.is_some() {
        for label in right.fields.keys() {
            if !left.fields.contains_key(label) {
                excluded.insert(label.clone());
            }
        }
    }
    let mut fields: BTreeMap<Name, Type> = left
        .fields
        .into_iter()
        .filter(|(k, _)| !right.fields.contains_key(k))
        .collect();
    fields.extend(right.fields);
    Ok(Type::Record(Fields {
        fields,
        tail: left.tail,
        excluded,
    }))
}

fn transform_fields(
    op: Lang,
    row: Fields,
    callback: &Type,
    normal: &mut dyn FnMut(&Type) -> Result<Type, Stop>,
) -> Result<Type, Stop> {
    let mut entries: Vec<(Name, Type)> = row.fields.into_iter().collect();
    flick_ir::sort_by_utf16(&mut entries, |(k, _)| &**k);
    let mut fields = BTreeMap::new();
    let mut origins: HashMap<String, String> = HashMap::new();
    for (label, field) in entries {
        let argument = if op == Lang::RowMapTypes {
            field.clone()
        } else {
            Types::symbol(&label)
        };
        let changed = normal(&Type::app(callback.clone(), argument))?;
        match op {
            Lang::RowMapTypes => {
                fields.insert(label, changed);
            }
            Lang::RowFilterKeys if changed == lang_con(Lang::RowYes) => {
                fields.insert(label, field);
            }
            Lang::RowFilterKeys if changed == lang_con(Lang::RowNo) => {}
            Lang::RowRenameKeys => {
                let name = symbol_arg(&changed)?;
                if !valid_field_name(&name) {
                    return Err(Stop::Domain(format!(
                        "renaming field `{label}` produced invalid record label {name:?}"
                    )));
                }
                if let Some(first) = origins.insert(name.clone(), label.to_string()) {
                    return Err(Stop::Domain(format!(
                        "fields `{first}` and `{label}` both rename to {name:?}"
                    )));
                }
                fields.insert(Name::from(name.as_str()), field);
            }
            _ => return Err(Stop::Stuck),
        }
    }
    Ok(Type::Record(Fields {
        fields,
        tail: None,
        excluded: BTreeSet::new(),
    }))
}

fn valid_field_name(name: &str) -> bool {
    let mut sources = SourceMap::default();
    let file = sources.add("label.fl", "");
    let snippet = format!("{{ {name} :");
    let (tokens, errors) = lex(&snippet, file);
    errors.is_empty()
        && tokens.get(2).is_some_and(|token| {
            token.start == 2
                && token.end as usize == name.len() + 2
                && (token.kind == SyntaxKind::Ident || token.kind.is_record_label())
        })
}

/// Decodes a character or symbol constant stored as `{:?}` in `$index`.
pub(crate) fn text(t: &Type, quote: char) -> Option<String> {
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
        let min = n(i128::MIN);
        let max = n(i128::MAX);
        let big = n(i128::from(u64::MAX));
        assert_eq!(arithmetic(fc::Op::Add, &big, &n(1), true), Ok(big + 1));
        assert_eq!(
            arithmetic(fc::Op::Add, &min, &n(0), false),
            Ok(n(i128::MIN))
        );
        assert_eq!(
            arithmetic(fc::Op::Add, &max, &n(0), false),
            Ok(n(i128::MAX))
        );
        assert!(matches!(
            arithmetic(fc::Op::Sub, &min, &n(1), false),
            Err(Stop::Limit(_))
        ));
        assert!(matches!(
            arithmetic(fc::Op::Add, &max, &n(1), false),
            Err(Stop::Limit(_))
        ));
        assert!(matches!(
            arithmetic(fc::Op::Sub, &n(0), &n(1), true),
            Err(Stop::Domain(_))
        ));
        assert_eq!(arithmetic(fc::Op::Sub, &n(0), &n(1), false), Ok(n(-1)));
        assert_eq!(arithmetic(fc::Op::Rem, &n(-7), &n(4), false), Ok(n(1)));
        assert_eq!(arithmetic(fc::Op::Div, &n(-7), &n(4), false), Ok(n(-2)));
        assert_eq!(arithmetic(fc::Op::Rem, &n(7), &n(-4), false), Ok(n(3)));
        assert_eq!(arithmetic(fc::Op::Div, &n(7), &n(-4), false), Ok(n(-1)));
        assert!(matches!(
            arithmetic(fc::Op::Rem, &n(5), &n(0), false),
            Err(Stop::Domain(_))
        ));
    }

    #[test]
    fn symbols_split_and_join_by_scalars() {
        let s = |t: &str| Types::symbol(t);
        let mut id = |t: &Type| Ok(t.clone());
        let split = primitive(Lang::SymbolUncons, &[s("e\u{301}\n")], &mut id).expect("a symbol");
        let Type::App(_, pair) = split else {
            panic!("`Some` of a pair")
        };
        let parts = Type::Tuple([Types::char('e'), s("\u{301}\n")].into());
        assert_eq!(*pair, parts);
        assert_eq!(
            primitive(Lang::SymbolCons, &[Types::char('🙂'), s("ё")], &mut id),
            Ok(s("🙂ё"))
        );
        assert_eq!(text(&Types::char('\''), '\''), Some("'".to_owned()));
    }

    #[test]
    fn row_primitives_order_labels_by_utf16_and_reject_non_records() {
        let mut id = |t: &Type| Ok(t.clone());
        // UTF-16 order: U+10000 (0xD800 0xDC00) comes before U+E000 (0xE000),
        // opposite to UTF-8 / Unicode scalar order.
        let rec = Type::Record(Fields {
            fields: BTreeMap::from([
                (Name::from("\u{E000}"), Type::con("Prelude", "Int")),
                (Name::from("\u{10000}"), Type::con("Prelude", "String")),
            ]),
            tail: None,
            excluded: BTreeSet::new(),
        });
        let labels = primitive(Lang::RowLabels, &[rec], &mut id).expect("closed labels");
        let expected = cons(
            Types::symbol("\u{10000}"),
            cons(Types::symbol("\u{E000}"), Type::con(INDEX, "Nil")),
        );
        assert_eq!(labels, expected);

        let bad = primitive(
            Lang::RowMapTypes,
            &[Type::con("Option", "Option"), Type::con("Prelude", "Int")],
            &mut id,
        );
        assert!(matches!(bad, Err(Stop::Domain(_))));

        // `Record.Field "tenant" T` reduces as a single-field closed record in `Row.Overlay`.
        let empty = Type::Record(Fields {
            fields: BTreeMap::new(),
            tail: None,
            excluded: BTreeSet::new(),
        });
        let field_ty = Type::app(
            Type::app(Type::con("Record", "Field"), Types::symbol("tenant")),
            Type::con("Prelude", "Int"),
        );
        let overlaid = primitive(Lang::RowOverlay, &[empty, field_ty], &mut id)
            .expect("Row.Overlay accepts Record.Field with known symbol");
        assert_eq!(
            overlaid,
            Type::Record(Fields {
                fields: BTreeMap::from([(Name::from("tenant"), Type::con("Prelude", "Int"))]),
                tail: None,
                excluded: BTreeSet::new(),
            })
        );
    }
}
