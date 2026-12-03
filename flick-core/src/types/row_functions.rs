//! Type-level computations over a structural record. A missing reduction
//! keeps its application available for the next closing substitution.

use std::borrow::Cow;
use std::collections::HashMap;

use super::classes::args_of;
use super::lang::{self, Lang};
use super::ty::{Row, Type};
use super::{Checker, Elem};
use crate::syntax::kind::SyntaxKind;
use crate::syntax::lexer::lex;

/// Bound the materialized result of repeated symbol concatenations.
const MAX_SYMBOL_BYTES: usize = 1024 * 1024;

fn operation(head: &Type) -> Option<Lang> {
    let Type::Con { module, name } = head else {
        return None;
    };
    lang::table().row_operation(module, name)
}

pub(super) fn is_row_function(head: &Type) -> bool {
    operation(head).is_some()
}

impl Checker<'_> {
    pub(super) fn reduce_row_function(
        &self,
        head: &Type,
        args: &[&Type],
        normalize: &mut impl FnMut(&Type) -> Result<Type, String>,
    ) -> Result<Option<Type>, String> {
        let Some(op) = operation(head) else {
            return Ok(None);
        };
        if op == Lang::SymbolAppend {
            let [prefix, suffix] = args else {
                return Ok(None);
            };
            return Ok(match (normalize(prefix)?, normalize(suffix)?) {
                (Type::Symbol(mut prefix), Type::Symbol(suffix)) => {
                    if prefix.len().saturating_add(suffix.len()) > MAX_SYMBOL_BYTES {
                        return Err(format!(
                            "Symbol.Append exceeds {MAX_SYMBOL_BYTES} UTF-8 bytes"
                        ));
                    }
                    prefix.push_str(&suffix);
                    Some(Type::Symbol(prefix))
                }
                _ => None,
            });
        }
        let (param, record) = match (op, args) {
            (Lang::RowLabels, [record]) => (None, *record),
            (_, [param, record]) => (Some(*param), *record),
            _ => return Ok(None),
        };
        let record = normalize(record)?;
        let visible = self.visible_row(op, &record, normalize)?;
        if let (Lang::RowOverlay, Some(left)) = (op, param) {
            let left = normalize(left)?;
            if self.visible_row(op, &left, normalize)?.is_none() || visible.is_none() {
                return Ok(None);
            }
            return Ok(self.known_record_overlay(&left, &record));
        }
        if let (Lang::RowLookup | Lang::RowHasKey, Some(label)) = (op, param) {
            let Type::Symbol(label) = normalize(label)? else {
                return Ok(None);
            };
            return self.lookup_field(op, &label, &record, visible.as_ref(), normalize);
        }
        let Some(row) = visible.filter(|row| row.tail.is_none()) else {
            return Ok(None);
        };
        if op == Lang::RowLabels {
            return Ok(Some(
                row.field_labels().into_iter().rev().fold(
                    Type::lang(Lang::RowNil),
                    |tail, label| {
                        Type::apps(Type::lang(Lang::RowCons), [Type::Symbol(label), tail])
                    },
                ),
            ));
        }
        let Some(callback) = param else {
            return Ok(None);
        };
        self.transform_fields(op, row, callback, normalize)
    }

    fn lookup_field(
        &self,
        op: Lang,
        label: &str,
        record: &Type,
        row: Option<&Row>,
        normalize: &mut impl FnMut(&Type) -> Result<Type, String>,
    ) -> Result<Option<Type>, String> {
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
        Ok(None)
    }

    fn transform_fields(
        &self,
        op: Lang,
        row: Row,
        callback: &Type,
        normalize: &mut impl FnMut(&Type) -> Result<Type, String>,
    ) -> Result<Option<Type>, String> {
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
                    let Type::Symbol(name) = changed else {
                        return Ok(None);
                    };
                    if !self.valid_field_name(&name) {
                        return Err(format!(
                            "renaming field `{label}` produced invalid record label {name:?}"
                        ));
                    }
                    if let Some(first) = origins.insert(name.clone(), label.to_string()) {
                        return Err(format!(
                            "fields `{first}` and `{label}` both rename to {name:?}"
                        ));
                    }
                    entries.push((Elem::Named(name), field));
                }
                _ => return Ok(None),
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
        normalize: &mut impl FnMut(&Type) -> Result<Type, String>,
    ) -> Result<Option<Row>, String> {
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
        Err(format!(
            "`{}` requires a visible structural record, found `{}`",
            lang::item(op).label,
            self.show(record)
        ))
    }

    fn given_lacks(
        &self,
        label: &str,
        record: &Type,
        row: Option<&Row>,
        normalize: &mut impl FnMut(&Type) -> Result<Type, String>,
    ) -> Result<bool, String> {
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
