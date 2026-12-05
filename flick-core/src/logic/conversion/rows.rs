//! Rows in the kernel. It has its own versions of the core library's
//! operations on records and on rows of services and errors, and one form
//! that any two rows with the same elements reduce to. They follow the
//! checker's `types/row_functions.rs` and its row normalization, step for
//! step, but share no code with them.

use std::collections::HashMap;

use flick_ir::Lang;

use super::reduce::{Kernel, Stop};
use crate::source::FileId;
use crate::syntax::kind::SyntaxKind;
use crate::syntax::lexer::lex;
use crate::types::{Elem, Index, Row, Type, lang, show_type};

/// A row of services or errors: its elements and the unknown rows it
/// extends.
#[derive(Default)]
struct Flat {
    entries: Vec<(Elem, Type)>,
    tails: Vec<Type>,
}

impl Kernel<'_> {
    /// `ty` with its aliases unfolded and each row in its one form: elements
    /// sorted, each once, and the unknown rows sorted after them.
    pub(super) fn canonical(&self, ty: &Type) -> Type {
        let ty = self
            .unalias(ty.clone())
            .map_children(&mut |t| self.canonical(t));
        match ty {
            Type::Row(_) | Type::Union(..) | Type::Without { .. } => {
                let mut flat = flat(&ty);
                flat.tails.sort_by_cached_key(|t| format!("{t:?}"));
                let tail =
                    (flat.tails.into_iter()).reduce(|a, b| Type::Union(Box::new(a), Box::new(b)));
                match tail {
                    Some(tail) if flat.entries.is_empty() => tail,
                    tail => Type::Row(Row {
                        entries: flat.entries,
                        tail: tail.map(Box::new),
                        ..Row::default()
                    }),
                }
            }
            Type::Record(row) => Type::Record(record(&row)),
            other => other,
        }
    }

    /// The operations of the core library on rows.
    pub(super) fn row_primitive(&mut self, op: Lang, args: &[Type]) -> Result<Type, Stop> {
        if matches!(op, Lang::ServicesHasName | Lang::ErrorsHasName) {
            return self.has_name(op, &args[0], &args[1]);
        }
        let (param, record) = match (op, args) {
            (Lang::RowLabels, [record]) => (None, record),
            (_, [param, record]) => (Some(param), record),
            _ => return Err(Stop::Stuck),
        };
        let record = self.unfolded(record)?;
        let visible = visible_row(op, &record)?;
        if let (Lang::RowOverlay, Some(left)) = (op, param) {
            let left = self.unfolded(left)?;
            let (Some(left), Some(right)) = (visible_row(op, &left)?, visible) else {
                return Err(Stop::Stuck);
            };
            return overlay(left, right, &record);
        }
        if let (Lang::RowLookup | Lang::RowHasKey, Some(label)) = (op, param) {
            let Type::Symbol(label) = self.unfolded(label)? else {
                return Err(Stop::Stuck);
            };
            let lookup = op == Lang::RowLookup;
            let field = visible.as_ref().and_then(|row| row.get(label.as_str()));
            return match (field, &visible) {
                (Some(field), _) if lookup => {
                    Ok(Type::app(Type::lang(Lang::RowSome), field.clone()))
                }
                (Some(_), _) => Ok(Type::lang(Lang::RowYes)),
                (None, Some(row)) if row.tail.is_none() => {
                    Ok(Type::lang(if lookup { Lang::RowNone } else { Lang::RowNo }))
                }
                _ => Err(Stop::Stuck),
            };
        }
        let Some(row) = visible.filter(|row| row.tail.is_none()) else {
            return Err(Stop::Stuck);
        };
        if op == Lang::RowLabels {
            let mut labels: Vec<String> = row.entries.iter().map(|(l, _)| l.to_string()).collect();
            flick_ir::sort_strings_utf16(&mut labels);
            return Ok(Type::Index(Box::new(Index::List(
                labels.into_iter().map(Type::Symbol).collect(),
            ))));
        }
        let Some(callback) = param else {
            return Err(Stop::Stuck);
        };
        self.fields(op, row, callback)
    }

    /// `Row.MapTypes`, `Row.FilterKeys` and `Row.RenameKeys` over a closed
    /// record: the callback runs on each field in the order of the labels.
    fn fields(&mut self, op: Lang, row: Row, callback: &Type) -> Result<Type, Stop> {
        let mut entries = Vec::with_capacity(row.entries.len());
        let mut origins = HashMap::new();
        for (label, field) in row.entries {
            let argument = if op == Lang::RowMapTypes {
                field.clone()
            } else {
                Type::Symbol(label.to_string())
            };
            let changed = self.unfolded(&Type::app(callback.clone(), argument))?;
            match op {
                Lang::RowMapTypes => entries.push((label, changed)),
                Lang::RowFilterKeys if changed.is_lang(Lang::RowYes) => {
                    entries.push((label, field));
                }
                Lang::RowFilterKeys if changed.is_lang(Lang::RowNo) => {}
                Lang::RowRenameKeys => {
                    let Type::Symbol(name) = changed else {
                        return Err(Stop::Stuck);
                    };
                    if !field_name(&name, self.file) {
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
                _ => return Err(Stop::Stuck),
            }
        }
        Ok(Type::Record(Row::closed(entries)))
    }

    /// `Services.HasName` and `Errors.HasName`: `Yes` when the row holds the
    /// one name of the query, `No` when every unknown part of the row masks
    /// it, and waiting otherwise.
    fn has_name(&mut self, op: Lang, query: &Type, row: &Type) -> Result<Type, Stop> {
        let query = flat(&self.unfolded(query)?);
        if !query.tails.is_empty() {
            return Err(Stop::Stuck);
        }
        let [(label, _)] = &query.entries[..] else {
            return Err(Stop::Domain(format!(
                "`{}` asks for one name, and its first row names {}",
                lang::item(op).label,
                query.entries.len()
            )));
        };
        let row = flat(&self.unfolded(row)?);
        if row.entries.iter().any(|(l, _)| l == label) {
            return Ok(Type::lang(Lang::RowYes));
        }
        let masked =
            |tail: &Type| matches!(tail, Type::Without { gone, .. } if excludes(gone, label));
        if row.tails.iter().all(masked) {
            Ok(Type::lang(Lang::RowNo))
        } else {
            Err(Stop::Stuck)
        }
    }
}

/// A row of services or errors as its elements, sorted and each once, and
/// its unknown parts, each once: a mask takes its names out of a known row
/// and stays on an unknown one.
fn flat(ty: &Type) -> Flat {
    fn collect(ty: &Type, out: &mut Flat) {
        match ty {
            Type::Row(row) => {
                out.entries.extend(row.entries.iter().cloned());
                if let Some(tail) = &row.tail {
                    collect(tail, out);
                }
            }
            Type::Union(a, b) => {
                collect(a, out);
                collect(b, out);
            }
            Type::Without { row, gone } => {
                let mut inner = Flat::default();
                collect(row, &mut inner);
                let kept = (inner.entries.into_iter()).filter(|(label, _)| !excludes(gone, label));
                out.entries.extend(kept);
                for tail in inner.tails {
                    let tail = without(tail, gone);
                    if !out.tails.contains(&tail) {
                        out.tails.push(tail);
                    }
                }
            }
            other => {
                if !out.tails.contains(other) {
                    out.tails.push(other.clone());
                }
            }
        }
    }
    let mut out = Flat::default();
    collect(ty, &mut out);
    Row::sort_entries(&mut out.entries);
    out.entries.dedup();
    out
}

/// Whether the names `gone` take `label` out of a row.
fn excludes(gone: &[Elem], label: &Elem) -> bool {
    gone.contains(label)
        || (matches!(label, Elem::Provided(_)) && gone.contains(&Elem::ProvidedAny))
}

/// An unknown row without the elements named `gone`.
fn without(tail: Type, gone: &[Elem]) -> Type {
    let (row, mut all) = match tail {
        Type::Error => return Type::Error,
        Type::Without { row, gone } => (row, gone),
        other => (Box::new(other), Vec::new()),
    };
    all.extend(gone.iter().cloned());
    all.sort();
    all.dedup();
    Type::Without { row, gone: all }
}

/// A record's row with the rows its tail names merged in, its fields sorted.
fn record(row: &Row) -> Row {
    let mut entries = row.entries.clone();
    let mut tail = row.tail.as_deref().cloned();
    while let Some(Type::Row(inner)) = tail {
        entries.extend(inner.entries);
        tail = inner.tail.map(|t| *t);
    }
    Row::sort_entries(&mut entries);
    entries.dedup();
    Row {
        entries,
        tail: tail.map(Box::new),
        ..Row::default()
    }
}

/// The row of a record an operation reads: none while the record waits.
fn visible_row(op: Lang, ty: &Type) -> Result<Option<Row>, Stop> {
    match ty {
        Type::Record(row) => Ok(Some(record(row))),
        Type::Captured { .. } | Type::Bounded { .. } => Err(Stop::Outside(format!(
            "the kernel does not reduce `{}` over a record with captures",
            lang::item(op).label
        ))),
        _ => {
            let head = ty.spine().0;
            let waits = matches!(
                head,
                Type::Var(_) | Type::Skolem(_) | Type::Meta(_) | Type::Error
            ) || matches!(head, Type::Index(i) if matches!(**i, Index::Apply { .. }))
                || head.is_lang(Lang::Field);
            if waits {
                return Ok(None);
            }
            Err(Stop::Domain(format!(
                "`{}` requires a visible structural record, found `{}`",
                lang::item(op).label,
                show_type(ty)
            )))
        }
    }
}

/// `Row.Overlay left right`: the fields of `right`, and those of `left`
/// it lacks.
fn overlay(left: Row, right: Row, written: &Type) -> Result<Type, Stop> {
    if right.tail.is_some() {
        if left.entries.is_empty() && left.tail.is_none() {
            return Ok(written.clone());
        }
        return Err(Stop::Stuck);
    }
    let labels: Vec<Elem> = (right.entries.iter())
        .filter(|(label, _)| left.get(label).is_none())
        .map(|(label, _)| label.clone())
        .collect();
    let mut entries: Vec<(Elem, Type)> = (left.entries.into_iter())
        .filter(|(label, _)| right.get(label).is_none())
        .collect();
    entries.extend(right.entries);
    Row::sort_entries(&mut entries);
    Ok(Type::Record(Row {
        entries,
        // a left label is already outside the rest of its row
        tail: left.tail.map(|tail| {
            if labels.is_empty() {
                tail
            } else {
                Box::new(without(*tail, &labels))
            }
        }),
        ..Row::default()
    }))
}

/// Whether `name` is a record label: one token in field position, where a
/// contextual keyword is a label too.
fn field_name(name: &str, file: FileId) -> bool {
    let field = format!("{{ {name} :");
    let (tokens, errors) = lex(&field, file);
    errors.is_empty()
        && tokens.get(2).is_some_and(|token| {
            token.start == 2
                && token.end as usize == name.len() + 2
                && (token.kind == SyntaxKind::Ident || token.kind.is_record_label())
        })
}
