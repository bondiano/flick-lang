//! A record query may remain in an interface when it depends on an
//! enclosing `Record.Lacks` constraint. Interpret it in that scheme's scope.
use flick_core::types::{self as fc, Binder, lang::Lang};

use super::Types;
use crate::types::Type;

#[derive(Clone)]
pub(super) struct Absence {
    label: String,
    subject: fc::Type,
}

/// The known fields of an open record do not affect a fact about its tail.
/// Keep its wrapper to distinguish the tail from a record variable. A
/// suspended operand is identified by its complete type expression.
fn subject(label: &str, record: &fc::Type) -> Option<fc::Type> {
    match record {
        fc::Type::Record(row) if row.get(label).is_none() && row.tail.is_some() => {
            Some(fc::Type::Record(fc::Row {
                tail: row.tail.clone(),
                ..fc::Row::default()
            }))
        }
        fc::Type::Record(_) => None,
        operand => Some(operand.clone()),
    }
}

impl Absence {
    pub(super) fn given(constraint: &fc::Type) -> Option<Self> {
        let (head, args) = constraint.spine();
        let [fc::Type::Symbol(label), record] = args.as_slice() else {
            return None;
        };
        if !head.is_lang(Lang::Lacks) {
            return None;
        }
        Some(Self {
            label: label.clone(),
            subject: subject(label, record)?,
        })
    }

    pub(super) fn shadowed_by(&self, vars: &[Binder]) -> bool {
        self.subject
            .contains(&mut |t| matches!(t, fc::Type::Var(n) if vars.iter().any(|v| &v.name == n)))
    }
}

impl Types<'_> {
    pub(super) fn record_query(
        &self,
        lookup: bool,
        label: &str,
        record: &fc::Type,
    ) -> Option<Type> {
        let answer = |item| self.ty(&fc::Type::lang(item));
        if let fc::Type::Record(row) = record {
            if let Some(field) = row.get(label) {
                return Some(if lookup {
                    Type::app(answer(Lang::RowSome), self.ty(field))
                } else {
                    answer(Lang::RowYes)
                });
            }
            if row.tail.is_none() {
                return Some(answer(if lookup { Lang::RowNone } else { Lang::RowNo }));
            }
        }
        let subject = subject(label, record)?;
        self.lacks
            .iter()
            .any(|a| a.label == label && a.subject == subject)
            .then(|| answer(if lookup { Lang::RowNone } else { Lang::RowNo }))
    }
}
