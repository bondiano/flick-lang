//! Reads records: their fields, and one written over another.

use std::collections::BTreeMap;

use flick_ir::{Expr, ExprKind, IrType, Span};

use super::{Env, Reader};
use crate::term::Term;

impl<'a> Reader<'a> {
    pub(super) fn of_record(&mut self, e: &'a Expr, env: &Env) -> Term {
        match &e.kind {
            ExprKind::Update(base, fields) => {
                let base = self.wide(base, env);
                let fields = self.fields(fields, env);
                overlaid(base, fields, e.span)
            }
            ExprKind::RecordOverlay(base, over) => {
                let base = self.wide(base, env);
                let over = self.wide(over, env);
                overlay(base, over, e.span)
            }
            ExprKind::Field(record, field) => {
                let record = self.expr(record, env);
                record.clone().field(&field.label).after(&record)
            }
            _ => self.expr(e, env),
        }
    }

    pub(super) fn fields(
        &mut self,
        fields: &'a [(String, Expr)],
        env: &Env,
    ) -> Vec<(String, Term)> {
        (fields.iter())
            .map(|(label, value)| (label.clone(), self.expr(value, env)))
            .collect()
    }

    /// A record with its fields named, as its type names them when its value
    /// does not.
    fn wide(&mut self, e: &'a Expr, env: &Env) -> Term {
        let value = self.expr(e, env);
        match (value, e.ty.as_deref()) {
            (value @ (Term::Record(_) | Term::Unsupported(_)), _) => value,
            (value, Some(IrType::Record { fields, tail: None })) => Term::record(
                (fields.iter())
                    .map(|(label, _)| (label.clone(), value.clone().field(label)))
                    .collect(),
            ),
            _ => Term::unsupported("a record whose fields its type does not name", e.span),
        }
    }
}

/// The record with `fields` in place of its own.
fn overlaid(base: Term, fields: Vec<(String, Term)>, at: Span) -> Term {
    match base {
        Term::Record(own) => {
            let mut all: BTreeMap<String, Term> = own.iter().cloned().collect();
            all.extend(fields);
            // what was computed for a field that is replaced has run too
            Term::record(all.into_iter().collect()).after(&Term::Record(own))
        }
        unknown @ Term::Unsupported(_) => unknown,
        _ => Term::unsupported("a record that is no record", at),
    }
}

/// The record with the fields of another one in place of its own.
fn overlay(base: Term, over: Term, at: Span) -> Term {
    match over {
        Term::Record(fields) => overlaid(base, fields, at),
        unknown @ Term::Unsupported(_) => unknown,
        _ => Term::unsupported("fields that one branch chooses", at),
    }
}
