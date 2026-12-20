//! Type-level computations over a structural record or symbol. A missing
//! reduction keeps its application available for the next closing substitution.

use std::borrow::Cow;
use std::collections::HashMap;

use super::classes::args_of;
use super::lang::{self, Lang};
use super::symbol_case;
use super::ty::{Index, Row, Type};
use super::type_let::{Fuel, Stop};
use super::{Checker, Elem};
use crate::syntax::kind::SyntaxKind;
use crate::syntax::lexer::lex;

#[cold]
#[inline(never)]
fn stuck(fuel: &mut Fuel<'_>, scrutinee: Type) -> Stop {
    if fuel.blocked.is_none() {
        fuel.blocked = Some(scrutinee);
    }
    Stop::Stuck
}

#[inline(never)]
fn expect_symbol(ty: Type, fuel: &mut Fuel<'_>) -> Result<String, Stop> {
    match ty {
        Type::Symbol(s) => Ok(s),
        other => Err(stuck(fuel, other)),
    }
}

#[inline(never)]
fn expect_char(ty: Type, fuel: &mut Fuel<'_>) -> Result<char, Stop> {
    match &ty {
        Type::Index(i) => match **i {
            Index::Char(c) => Ok(c),
            _ => Err(stuck(fuel, ty)),
        },
        _ => Err(stuck(fuel, ty)),
    }
}

#[inline(never)]
fn expect_int(ty: Type, fuel: &mut Fuel<'_>) -> Result<i128, Stop> {
    match &ty {
        Type::Index(i) => match **i {
            Index::Int(n) => Ok(n),
            _ => Err(stuck(fuel, ty)),
        },
        _ => Err(stuck(fuel, ty)),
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
        fuel: &mut Fuel<'_>,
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
            return self.symbol_function(op, &args, fuel);
        }
        if let (Lang::ServicesHasName | Lang::ErrorsHasName, [query, row]) = (op, &args[..]) {
            return self.has_name(op, query, row, fuel);
        }
        let (param, record) = match (op, &args[..]) {
            (Lang::RowLabels, [record]) => (None, *record),
            (_, [param, record]) => (Some(*param), *record),
            _ => return Ok(None),
        };
        let record = self.index_unfolded(record, fuel)?;
        let visible = self.visible_row(op, &record, fuel)?;
        if let (Lang::RowOverlay, Some(left)) = (op, param) {
            let left = self.index_unfolded(left, fuel)?;
            let left_vis = self.visible_row(op, &left, fuel)?;
            if left_vis.is_none() {
                return Err(stuck(fuel, left));
            }
            if visible.is_none() {
                return Err(stuck(fuel, record));
            }
            if let Some(out) = self.known_record_overlay(&left, &record) {
                let extra = match &out {
                    Type::Record(r) => {
                        u32::try_from(r.entries.len().saturating_add(1)).unwrap_or(u32::MAX)
                    }
                    _ => 1,
                };
                fuel.charge_nodes(extra)?;
                return Ok(Some(out));
            }
            let scrutinee = left_vis
                .and_then(|r| r.tail.map(|t| *t))
                .or_else(|| visible.and_then(|r| r.tail.map(|t| *t)))
                .unwrap_or(record);
            return Err(stuck(fuel, scrutinee));
        }
        if let (Lang::RowLookup | Lang::RowHasKey, Some(label)) = (op, param) {
            let label = expect_symbol(self.index_unfolded(label, fuel)?, fuel)?;
            return self.lookup_field(op, &label, &record, visible.as_ref(), fuel);
        }
        let Some(row) = visible else {
            return Err(stuck(fuel, record));
        };
        if let Some(tail) = row.tail {
            return Err(stuck(fuel, *tail));
        }
        if op == Lang::RowLabels {
            let labels = row.field_labels();
            let count = u32::try_from(labels.len().saturating_add(1)).unwrap_or(u32::MAX);
            fuel.charge_nodes(count)?;
            let total_bytes: usize = labels.iter().map(String::len).sum();
            let max_len = labels.iter().map(String::len).max().unwrap_or(0);
            fuel.charge_symbol_bytes(max_len, total_bytes)?;
            return Ok(Some(Type::Index(Box::new(Index::List(
                labels.into_iter().map(Type::Symbol).collect(),
            )))));
        }
        let Some(callback) = param else {
            return Ok(None);
        };
        self.transform_fields(op, row, callback, fuel)
    }

    fn lookup_field(
        &self,
        op: Lang,
        label: &str,
        record: &Type,
        row: Option<&Row>,
        fuel: &mut Fuel<'_>,
    ) -> Result<Option<Type>, Stop> {
        if let Some(field) = row.and_then(|r| r.get(label)) {
            fuel.charge_nodes(2)?;
            return Ok(Some(if op == Lang::RowLookup {
                Type::app(Type::lang(Lang::RowSome), field.clone())
            } else {
                Type::lang(Lang::RowYes)
            }));
        }
        if row.is_some_and(|r| r.tail.is_none()) || self.given_lacks(label, record, row, fuel)? {
            fuel.charge_nodes(1)?;
            return Ok(Some(Type::lang(if op == Lang::RowLookup {
                Lang::RowNone
            } else {
                Lang::RowNo
            })));
        }
        let scrutinee = row
            .and_then(|r| r.tail.as_deref().cloned())
            .unwrap_or_else(|| record.clone());
        Err(stuck(fuel, scrutinee))
    }

    fn transform_fields(
        &self,
        op: Lang,
        row: Row,
        callback: &Type,
        fuel: &mut Fuel<'_>,
    ) -> Result<Option<Type>, Stop> {
        let count = u32::try_from(row.entries.len().saturating_add(1)).unwrap_or(u32::MAX);
        fuel.charge_nodes(count)?;
        let mut entries = Vec::with_capacity(row.entries.len());
        let mut optional = Vec::new();
        let mut origins = HashMap::new();
        let src_optional = row.optional.as_deref().map_or(&[][..], Vec::as_slice);
        for (label, field) in row.entries {
            let was_opt = src_optional.binary_search_by(|l| l.cmp(&label)).is_ok();
            let argument = if op == Lang::RowMapTypes {
                field.clone()
            } else {
                Type::Symbol(label.to_string())
            };
            let changed = self.index_unfolded(&Type::app(callback.clone(), argument), fuel)?;
            match op {
                Lang::RowMapTypes => entries.push((label, changed)),
                Lang::RowFilterKeys if changed.is_lang(Lang::RowYes) => {
                    if was_opt {
                        optional.push(label.clone());
                    }
                    entries.push((label, field));
                }
                Lang::RowFilterKeys if changed.is_lang(Lang::RowNo) => {}
                Lang::RowRenameKeys => {
                    let name = expect_symbol(changed, fuel)?;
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
                    let renamed = Elem::Named(name);
                    if was_opt {
                        optional.push(renamed.clone());
                    }
                    entries.push((renamed, field));
                }
                _ => return Err(stuck(fuel, changed)),
            }
        }
        Row::sort_entries(&mut entries);
        Ok(Some(Type::Record(Row {
            entries,
            tail: None,
            optional: Row::box_optional(optional),
            ..Row::default()
        })))
    }

    /// Keep a nominal type opaque, and propagate any enclosing capture bound
    /// into fields when extracting their types.
    fn visible_row(
        &self,
        op: Lang,
        record: &Type,
        fuel: &mut Fuel<'_>,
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
            head = Cow::Owned(self.index_unfolded(ty, fuel)?);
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
        fuel: &mut Fuel<'_>,
    ) -> Result<bool, Stop> {
        for constraint in &self.classes.givens {
            let Some(args) = args_of(constraint, Lang::Lacks) else {
                continue;
            };
            let [given_label, given_record] = args[..] else {
                continue;
            };
            if !matches!(self.index_unfolded(given_label, fuel)?, Type::Symbol(item) if item == label)
            {
                continue;
            }
            if self.zonk(given_record) == self.zonk(record) {
                return Ok(true);
            }
            if let (Some(row), Type::Record(given)) =
                (row, self.index_unfolded(given_record, fuel)?)
            {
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

    /// `Symbol.Append`, `Symbol.Uncons`, `Symbol.Cons`, casing, slicing and
    /// splitting: they take symbols apart and join them by Unicode scalars,
    /// charging symbol bytes and nodes before allocation.
    fn symbol_function(
        &self,
        op: Lang,
        args: &[&Type],
        fuel: &mut Fuel<'_>,
    ) -> Result<Option<Type>, Stop> {
        match (op, args) {
            (Lang::SymbolUncons, [s]) => {
                let s = expect_symbol(self.index_unfolded(s, fuel)?, fuel)?;
                let mut chars = s.chars();
                Ok(Some(match chars.next() {
                    None => {
                        fuel.charge_nodes(1)?;
                        Type::lang(Lang::RowNone)
                    }
                    Some(c) => {
                        let rest = chars.as_str();
                        fuel.charge_symbol_bytes(rest.len(), rest.len())?;
                        fuel.charge_nodes(4)?;
                        Type::app(
                            Type::lang(Lang::RowSome),
                            Type::Tuple(vec![
                                Type::Index(Box::new(Index::Char(c))),
                                Type::Symbol(rest.to_owned()),
                            ]),
                        )
                    }
                }))
            }
            (Lang::SymbolCons, [c, s]) => {
                let ch = expect_char(self.index_unfolded(c, fuel)?, fuel)?;
                let s = expect_symbol(self.index_unfolded(s, fuel)?, fuel)?;
                joined(ch.encode_utf8(&mut [0; 4]), &s, fuel).map(Some)
            }
            (Lang::SymbolAppend, [a, b]) => {
                let a = expect_symbol(self.index_unfolded(a, fuel)?, fuel)?;
                let b = expect_symbol(self.index_unfolded(b, fuel)?, fuel)?;
                joined(&a, &b, fuel).map(Some)
            }
            (Lang::SymbolUpper | Lang::SymbolLower, [s]) => {
                let s = expect_symbol(self.index_unfolded(s, fuel)?, fuel)?;
                fuel.charge_symbol_bytes(s.len(), 0)?;
                let cased = if op == Lang::SymbolUpper {
                    symbol_case::upper(&s)
                } else {
                    symbol_case::lower(&s)
                };
                fuel.charge_symbol_bytes(cased.len(), cased.len())?;
                fuel.charge_nodes(1)?;
                Ok(Some(Type::Symbol(cased)))
            }
            (Lang::SymbolCodePoint, [c]) => {
                let ch = expect_char(self.index_unfolded(c, fuel)?, fuel)?;
                let code = fuel.check_int_bits(u32::from(ch).into())?;
                fuel.charge_nodes(1)?;
                Ok(Some(Type::Index(Box::new(Index::Int(code)))))
            }
            (Lang::SymbolSlice, [start, end, s]) => {
                let start = expect_int(self.index_unfolded(start, fuel)?, fuel)?;
                let end = expect_int(self.index_unfolded(end, fuel)?, fuel)?;
                let s = expect_symbol(self.index_unfolded(s, fuel)?, fuel)?;
                sliced(&s, start, end, fuel).map(|s| Some(Type::Symbol(s)))
            }
            (Lang::SymbolSplit, [separator, s]) => {
                let separator = expect_symbol(self.index_unfolded(separator, fuel)?, fuel)?;
                let s = expect_symbol(self.index_unfolded(s, fuel)?, fuel)?;
                split(&separator, &s, fuel).map(Some)
            }
            _ => Ok(None),
        }
    }

    /// `Services.HasName` and `Errors.HasName`: whether `row` names the one
    /// element `query` names, by its declaration. An unknown part of the
    /// row may hold it unless a mask takes it out, so the answer waits.
    fn has_name(
        &self,
        op: Lang,
        query: &Type,
        row: &Type,
        fuel: &mut Fuel<'_>,
    ) -> Result<Option<Type>, Stop> {
        let query = self.store.normalize(&self.index_unfolded(query, fuel)?);
        if let Some(tail) = query.tails.first() {
            return Err(stuck(fuel, unmask(tail)));
        }
        let [(label, _)] = &query.entries[..] else {
            return Err(Stop::Domain(format!(
                "`{}` asks for one name, and its first row names {}",
                lang::item(op).label,
                query.entries.len()
            )));
        };
        let row = self.store.normalize(&self.index_unfolded(row, fuel)?);
        if row.entries.iter().any(|(l, _)| l == label) {
            fuel.charge_nodes(1)?;
            return Ok(Some(Type::lang(Lang::RowYes)));
        }
        // each unknown part must have the name taken out
        let masked = |tail: &Type| matches!(tail, Type::Without { gone, .. } if super::elem::gone_excludes(gone, label));
        if let Some(tail) = row.tails.iter().find(|tail| !masked(tail)) {
            return Err(stuck(fuel, unmask(tail)));
        }
        fuel.charge_nodes(1)?;
        Ok(Some(Type::lang(Lang::RowNo)))
    }
}

#[cfg(test)]
mod tests;

/// The UTF-16 code units of `s` from `start` up to `end`, charging symbol
/// bytes and nodes before allocation.
fn sliced(s: &str, start: i128, end: i128, fuel: &mut Fuel<'_>) -> Result<String, Stop> {
    let units: i128 = s
        .chars()
        .map(|c| i128::try_from(c.len_utf16()).unwrap_or(1))
        .sum();
    let (start, end) = (start.clamp(0, units), end.clamp(0, units));
    if start >= end {
        fuel.charge_nodes(1)?;
        return Ok(String::new());
    }
    let mut at = 0;
    let mut byte_start = None;
    let mut byte_end = s.len();
    for (byte_idx, c) in s.char_indices() {
        let width = i128::try_from(c.len_utf16()).unwrap_or(1);
        let next = at + width;
        let inside = |p: i128| at < p && p < next;
        if inside(start) || inside(end) {
            return Err(Stop::Domain(format!(
                "`Symbol.Slice` cuts the surrogate pair of {c:?} at unit {}",
                if inside(start) { start } else { end }
            )));
        }
        if at == start {
            byte_start = Some(byte_idx);
        }
        if next == end {
            byte_end = byte_idx + c.len_utf8();
        }
        at = next;
    }
    let slice = &s[byte_start.unwrap_or(0)..byte_end];
    fuel.charge_symbol_bytes(slice.len(), slice.len())?;
    fuel.charge_nodes(1)?;
    Ok(slice.to_owned())
}

/// The parts of `s` between the separators, charging bytes and nodes before
/// allocation.
fn split(separator: &str, s: &str, fuel: &mut Fuel<'_>) -> Result<Type, Stop> {
    if separator.is_empty() {
        if let Some(c) = s.chars().find(|c| c.len_utf16() > 1) {
            return Err(Stop::Domain(format!(
                "`Symbol.Split \"\"` cuts the surrogate pair of {c:?}"
            )));
        }
        let count = s.chars().count();
        let max_len = s.chars().map(char::len_utf8).max().unwrap_or(0);
        fuel.charge_symbol_bytes(max_len, s.len())?;
        fuel.charge_nodes(u32::try_from(count.saturating_add(1)).unwrap_or(u32::MAX))?;
        let parts = s.chars().map(|c| Type::Symbol(c.to_string())).collect();
        return Ok(Type::Index(Box::new(Index::List(parts))));
    }
    let mut count: usize = 0;
    let mut total_bytes: usize = 0;
    let mut max_len: usize = 0;
    for part in s.split(separator) {
        count += 1;
        total_bytes = total_bytes.saturating_add(part.len());
        max_len = max_len.max(part.len());
    }
    fuel.charge_symbol_bytes(max_len, total_bytes)?;
    fuel.charge_nodes(u32::try_from(count.saturating_add(1)).unwrap_or(u32::MAX))?;
    let parts = s
        .split(separator)
        .map(|p| Type::Symbol(p.to_owned()))
        .collect();
    Ok(Type::Index(Box::new(Index::List(parts))))
}

/// `a` then `b`, charging the combined UTF-8 length before allocation.
fn joined(a: &str, b: &str, fuel: &mut Fuel<'_>) -> Result<Type, Stop> {
    let total = a.len().saturating_add(b.len());
    fuel.charge_symbol_bytes(total, total)?;
    fuel.charge_nodes(1)?;
    let mut out = String::with_capacity(total);
    out.push_str(a);
    out.push_str(b);
    Ok(Type::Symbol(out))
}
