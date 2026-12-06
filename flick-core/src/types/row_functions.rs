//! Type-level computations over a structural record. A missing reduction
//! keeps its application available for the next closing substitution.

use std::borrow::Cow;
use std::collections::HashMap;

use super::classes::args_of;
use super::lang::{self, Lang};
use super::symbol_case;
use super::ty::{Index, Row, Type};
use super::type_let::Stop;
use super::{Checker, Elem};
use crate::syntax::kind::SyntaxKind;
use crate::syntax::lexer::lex;

/// Bound the materialized result of repeated symbol concatenations.
const MAX_SYMBOL_BYTES: usize = 1024 * 1024;

#[cold]
#[inline(never)]
fn stuck(blocked: &mut Option<Type>, scrutinee: Type) -> Stop {
    if blocked.is_none() {
        *blocked = Some(scrutinee);
    }
    Stop::Stuck
}

#[inline(never)]
fn expect_symbol(ty: Type, blocked: &mut Option<Type>) -> Result<String, Stop> {
    match ty {
        Type::Symbol(s) => Ok(s),
        other => Err(stuck(blocked, other)),
    }
}

#[inline(never)]
fn expect_char(ty: Type, blocked: &mut Option<Type>) -> Result<char, Stop> {
    match &ty {
        Type::Index(i) => match **i {
            Index::Char(c) => Ok(c),
            _ => Err(stuck(blocked, ty)),
        },
        _ => Err(stuck(blocked, ty)),
    }
}

#[inline(never)]
fn expect_int(ty: Type, blocked: &mut Option<Type>) -> Result<i128, Stop> {
    match &ty {
        Type::Index(i) => match **i {
            Index::Int(n) => Ok(n),
            _ => Err(stuck(blocked, ty)),
        },
        _ => Err(stuck(blocked, ty)),
    }
}

fn unmask(mut ty: &Type) -> Type {
    while let Type::Without { row, .. } = ty {
        ty = row;
    }
    ty.clone()
}

impl Checker<'_> {
    /// `op` applied to `args`: `Err(Stop::Stuck)` while it waits for what it reads.
    pub(super) fn reduce_row_function(
        &self,
        op: Lang,
        args: &[Type],
        normalize: &mut dyn FnMut(&Type) -> Result<Type, Stop>,
        blocked: &mut Option<Type>,
    ) -> Result<Option<Type>, Stop> {
        let args: Vec<&Type> = args.iter().collect();
        if matches!(
            op,
            Lang::SymbolAppend
                | Lang::SymbolUncons
                | Lang::SymbolCons
                | Lang::SymbolUpper
                | Lang::SymbolLower
                | Lang::SymbolCodePoint
                | Lang::SymbolSlice
                | Lang::SymbolSplit
        ) {
            return symbol_function(op, &args, normalize, blocked);
        }
        if let (Lang::ServicesHasName | Lang::ErrorsHasName, [query, row]) = (op, &args[..]) {
            return self.has_name(op, query, row, normalize, blocked);
        }
        let (param, record) = match (op, &args[..]) {
            (Lang::RowLabels, [record]) => (None, *record),
            (_, [param, record]) => (Some(*param), *record),
            _ => return Ok(None),
        };
        let record = normalize(record)?;
        let visible = self.visible_row(op, &record, normalize)?;
        if let (Lang::RowOverlay, Some(left)) = (op, param) {
            let left = normalize(left)?;
            let left_vis = self.visible_row(op, &left, normalize)?;
            if left_vis.is_none() {
                return Err(stuck(blocked, left));
            }
            if visible.is_none() {
                return Err(stuck(blocked, record));
            }
            if let Some(out) = self.known_record_overlay(&left, &record) {
                return Ok(Some(out));
            }
            let scrutinee = left_vis
                .and_then(|r| r.tail.map(|t| *t))
                .or_else(|| visible.and_then(|r| r.tail.map(|t| *t)))
                .unwrap_or(record);
            return Err(stuck(blocked, scrutinee));
        }
        if let (Lang::RowLookup | Lang::RowHasKey, Some(label)) = (op, param) {
            let label = expect_symbol(normalize(label)?, blocked)?;
            return self.lookup_field(op, &label, &record, visible.as_ref(), normalize, blocked);
        }
        let Some(row) = visible else {
            return Err(stuck(blocked, record));
        };
        if let Some(tail) = row.tail {
            return Err(stuck(blocked, *tail));
        }
        if op == Lang::RowLabels {
            let labels = row.field_labels().into_iter().map(Type::Symbol);
            return Ok(Some(Type::Index(Box::new(Index::List(labels.collect())))));
        }
        let Some(callback) = param else {
            return Ok(None);
        };
        self.transform_fields(op, row, callback, normalize, blocked)
    }

    fn lookup_field(
        &self,
        op: Lang,
        label: &str,
        record: &Type,
        row: Option<&Row>,
        normalize: &mut dyn FnMut(&Type) -> Result<Type, Stop>,
        blocked: &mut Option<Type>,
    ) -> Result<Option<Type>, Stop> {
        if let Some(field) = row.and_then(|r| r.get(label)) {
            return Ok(Some(if op == Lang::RowLookup {
                Type::app(Type::lang(Lang::RowSome), field.clone())
            } else {
                Type::lang(Lang::RowYes)
            }));
        }
        if row.is_some_and(|r| r.tail.is_none())
            || self.given_lacks(label, record, row, normalize)?
        {
            return Ok(Some(Type::lang(if op == Lang::RowLookup {
                Lang::RowNone
            } else {
                Lang::RowNo
            })));
        }
        let scrutinee = row
            .and_then(|r| r.tail.as_deref().cloned())
            .unwrap_or_else(|| record.clone());
        Err(stuck(blocked, scrutinee))
    }

    fn transform_fields(
        &self,
        op: Lang,
        row: Row,
        callback: &Type,
        normalize: &mut dyn FnMut(&Type) -> Result<Type, Stop>,
        blocked: &mut Option<Type>,
    ) -> Result<Option<Type>, Stop> {
        let mut entries = Vec::with_capacity(row.entries.len());
        let mut origins = HashMap::new();
        for (label, field) in row.entries {
            let argument = if op == Lang::RowMapTypes {
                field.clone()
            } else {
                Type::Symbol(label.to_string())
            };
            let changed = normalize(&Type::app(callback.clone(), argument))?;
            match op {
                Lang::RowMapTypes => entries.push((label, changed)),
                Lang::RowFilterKeys if changed.is_lang(Lang::RowYes) => {
                    entries.push((label, field));
                }
                Lang::RowFilterKeys if changed.is_lang(Lang::RowNo) => {}
                Lang::RowRenameKeys => {
                    let name = expect_symbol(changed, blocked)?;
                    if !self.valid_field_name(&name) {
                        return Err(Stop::Domain(format!(
                            "renaming field `{label}` produced invalid record label {name:?}"
                        )));
                    }
                    if let Some(first) = origins.insert(name.clone(), label.to_string()) {
                        return Err(Stop::Domain(format!(
                            "fields `{first}` and `{label}` both rename to {name:?}"
                        )));
                    }
                    entries.push((Elem::Named(name), field));
                }
                _ => return Err(stuck(blocked, changed)),
            }
        }
        Ok(Some(Type::Record(Row::closed(entries))))
    }

    /// Keep a nominal type opaque, and propagate any enclosing capture bound
    /// into fields when extracting their types.
    fn visible_row(
        &self,
        op: Lang,
        record: &Type,
        normalize: &mut dyn FnMut(&Type) -> Result<Type, Stop>,
    ) -> Result<Option<Row>, Stop> {
        let mut head = Cow::Borrowed(record);
        let mut bound = None;
        while let Type::Captured { ty, captures, .. } | Type::Bounded { ty, captures } =
            head.as_ref()
        {
            bound = Some(match bound {
                Some(outer) => Type::Union(Box::new(outer), captures.clone()),
                None => (**captures).clone(),
            });
            head = Cow::Owned(normalize(ty)?);
        }
        let record = head.as_ref();
        if let Type::Record(row) = record {
            let mut row = self.store.zonk_row(row);
            if let Some(captures) = bound {
                for (_, field) in &mut row.entries {
                    *field = self.data_field(field, &captures);
                }
            }
            return Ok(Some(row));
        }
        let head = record.spine().0;
        if matches!(
            head,
            Type::Var(_) | Type::Skolem(_) | Type::Meta(_) | Type::Error
        ) || self.is_type_computation(record)
            || head.is_lang(Lang::Field)
        {
            return Ok(None);
        }
        Err(Stop::Domain(format!(
            "`{}` requires a visible structural record, found `{}`",
            lang::item(op).label,
            self.show(record)
        )))
    }

    fn given_lacks(
        &self,
        label: &str,
        record: &Type,
        row: Option<&Row>,
        normalize: &mut dyn FnMut(&Type) -> Result<Type, Stop>,
    ) -> Result<bool, Stop> {
        for constraint in &self.classes.givens {
            let Some(args) = args_of(constraint, Lang::Lacks) else {
                continue;
            };
            let [given_label, given_record] = args[..] else {
                continue;
            };
            if !matches!(normalize(given_label)?, Type::Symbol(item) if item == label) {
                continue;
            }
            if self.zonk(given_record) == self.zonk(record) {
                return Ok(true);
            }
            if let (Some(row), Type::Record(given)) = (row, normalize(given_record)?) {
                let given = self.store.zonk_row(&given);
                if row.tail.is_some() && row.tail == given.tail && given.get(label).is_none() {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    fn valid_field_name(&self, name: &str) -> bool {
        // Lex in field position: contextual keywords (e.g. `catch` and
        // `echo`) remain legal here. A single token must cover the name.
        let field = format!("{{ {name} :");
        let (tokens, errors) = lex(&field, self.file);
        errors.is_empty()
            && tokens.get(2).is_some_and(|token| {
                token.start == 2
                    && token.end as usize == name.len() + 2
                    && (token.kind == SyntaxKind::Ident || token.kind.is_record_label())
            })
    }
}

#[cfg(test)]
mod tests;

/// `Symbol.Append`, `Symbol.Uncons` and `Symbol.Cons`: they take symbols
/// apart and join them by Unicode scalars, which they keep as written,
/// without normalization. `None` while an argument is unknown.
fn symbol_function(
    op: Lang,
    args: &[&Type],
    normalize: &mut dyn FnMut(&Type) -> Result<Type, Stop>,
    blocked: &mut Option<Type>,
) -> Result<Option<Type>, Stop> {
    match (op, args) {
        (Lang::SymbolUncons, [s]) => {
            let s = expect_symbol(normalize(s)?, blocked)?;
            let mut chars = s.chars();
            Ok(Some(match chars.next() {
                None => Type::lang(Lang::RowNone),
                Some(c) => Type::app(
                    Type::lang(Lang::RowSome),
                    Type::Tuple(vec![
                        Type::Index(Box::new(Index::Char(c))),
                        Type::Symbol(chars.as_str().to_owned()),
                    ]),
                ),
            }))
        }
        (Lang::SymbolCons, [c, s]) => {
            let ch = expect_char(normalize(c)?, blocked)?;
            let s = expect_symbol(normalize(s)?, blocked)?;
            joined(ch.encode_utf8(&mut [0; 4]), &s, "Symbol.Cons").map(Some)
        }
        (Lang::SymbolAppend, [a, b]) => {
            let a = expect_symbol(normalize(a)?, blocked)?;
            let b = expect_symbol(normalize(b)?, blocked)?;
            joined(&a, &b, "Symbol.Append").map(Some)
        }
        (Lang::SymbolUpper | Lang::SymbolLower, [s]) => {
            let s = expect_symbol(normalize(s)?, blocked)?;
            let cased = if op == Lang::SymbolUpper {
                symbol_case::upper(&s)
            } else {
                symbol_case::lower(&s)
            };
            joined(&cased, "", &lang::item(op).label).map(Some)
        }
        (Lang::SymbolCodePoint, [c]) => {
            let ch = expect_char(normalize(c)?, blocked)?;
            Ok(Some(Type::Index(Box::new(Index::Int(
                u32::from(ch).into(),
            )))))
        }
        (Lang::SymbolSlice, [start, end, s]) => {
            let start = expect_int(normalize(start)?, blocked)?;
            let end = expect_int(normalize(end)?, blocked)?;
            let s = expect_symbol(normalize(s)?, blocked)?;
            sliced(&s, start, end).map(|s| Some(Type::Symbol(s)))
        }
        (Lang::SymbolSplit, [separator, s]) => {
            let separator = expect_symbol(normalize(separator)?, blocked)?;
            let s = expect_symbol(normalize(s)?, blocked)?;
            split(&separator, &s).map(Some)
        }
        _ => Ok(None),
    }
}

/// The UTF-16 code units of `s` from `start` up to `end`, as
/// `String.slice` takes them with positions that are not negative: each
/// position past the end is the end, and a start at or past the end gives
/// `""`. A position inside the surrogate pair of a scalar above U+FFFF is
/// outside the domain, since a symbol holds no lone surrogate.
fn sliced(s: &str, start: i128, end: i128) -> Result<String, Stop> {
    let units: i128 = s
        .chars()
        .map(|c| i128::try_from(c.len_utf16()).unwrap_or(1))
        .sum();
    let (start, end) = (start.clamp(0, units), end.clamp(0, units));
    if start >= end {
        return Ok(String::new());
    }
    let mut out = String::new();
    let mut at = 0;
    for c in s.chars() {
        let width = i128::try_from(c.len_utf16()).unwrap_or(1);
        let next = at + width;
        let inside = |p: i128| at < p && p < next;
        if inside(start) || inside(end) {
            return Err(Stop::Domain(format!(
                "`Symbol.Slice` cuts the surrogate pair of {c:?} at unit {}",
                if inside(start) { start } else { end }
            )));
        }
        if start <= at && next <= end {
            out.push(c);
        }
        at = next;
    }
    Ok(out)
}

/// The parts of `s` between the separators, as `String.split`: the empty
/// separator gives each UTF-16 code unit, so a scalar above U+FFFF is
/// outside the domain.
fn split(separator: &str, s: &str) -> Result<Type, Stop> {
    let parts: Vec<String> = if separator.is_empty() {
        if let Some(c) = s.chars().find(|c| c.len_utf16() > 1) {
            return Err(Stop::Domain(format!(
                "`Symbol.Split \"\"` cuts the surrogate pair of {c:?}"
            )));
        }
        s.chars().map(String::from).collect()
    } else {
        s.split(separator).map(str::to_owned).collect()
    };
    Ok(Type::Index(Box::new(Index::List(
        parts.into_iter().map(Type::Symbol).collect(),
    ))))
}

/// `a` then `b`, within the size a computed symbol may reach.
fn joined(a: &str, b: &str, op: &str) -> Result<Type, Stop> {
    if a.len().saturating_add(b.len()) > MAX_SYMBOL_BYTES {
        return Err(Stop::Limit(format!(
            "{op} makes a symbol of more than {MAX_SYMBOL_BYTES} UTF-8 bytes"
        )));
    }
    Ok(Type::Symbol(format!("{a}{b}")))
}

impl Checker<'_> {
    /// `Services.HasName` and `Errors.HasName`: whether `row` names the one
    /// element `query` names, by its declaration. An unknown part of the
    /// row may hold it unless a mask takes it out, so the answer waits.
    fn has_name(
        &self,
        op: Lang,
        query: &Type,
        row: &Type,
        normalize: &mut dyn FnMut(&Type) -> Result<Type, Stop>,
        blocked: &mut Option<Type>,
    ) -> Result<Option<Type>, Stop> {
        let query = self.store.normalize(&normalize(query)?);
        if let Some(tail) = query.tails.first() {
            return Err(stuck(blocked, unmask(tail)));
        }
        let [(label, _)] = &query.entries[..] else {
            return Err(Stop::Domain(format!(
                "`{}` asks for one name, and its first row names {}",
                lang::item(op).label,
                query.entries.len()
            )));
        };
        let row = self.store.normalize(&normalize(row)?);
        if row.entries.iter().any(|(l, _)| l == label) {
            return Ok(Some(Type::lang(Lang::RowYes)));
        }
        // each unknown part must have the name taken out
        let masked = |tail: &Type| matches!(tail, Type::Without { gone, .. } if super::elem::gone_excludes(gone, label));
        if let Some(tail) = row.tails.iter().find(|tail| !masked(tail)) {
            return Err(stuck(blocked, unmask(tail)));
        }
        Ok(Some(Type::lang(Lang::RowNo)))
    }
}
