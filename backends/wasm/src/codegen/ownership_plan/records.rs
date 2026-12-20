use std::collections::BTreeMap;
use std::ptr;

use flick_backend_support::perceus::CandidateShape;
use flick_backend_support::specialize::{SpecExpr, SpecExprKind as E};
use flick_ir::memory::{Local, Operation, ValueRep};
use flick_ir::{IrType, TypeRef};

use super::super::aggregate::{typed, uncoerced};
use super::{Env, Graph, Result};

fn fields(expr: &SpecExpr) -> Option<&[(String, TypeRef)]> {
    match &**typed(expr).ok()? {
        IrType::Record { fields, tail: None } => Some(fields),
        _ => None,
    }
}

impl Graph {
    fn rebuild_start(&mut self, object: Local, layout: &[(String, TypeRef)]) {
        // The source is now an owned parameter of the construction. Its shape
        // is known even if every old field will be overwritten.
        self.hints
            .insert(object, CandidateShape::RecordExact(layout.len()));
        let block = self.new_block();
        self.continue_at(block);
        self.current().inputs.insert(object);
    }

    fn rebuilt(
        &mut self,
        result: &SpecExpr,
        lhs: &SpecExpr,
        object: Local,
        values: Vec<(String, Local)>,
    ) -> Result<Local> {
        let record = self.emit(Operation::Record {
            fields: values,
            rep: ValueRep::Cell,
        })?;
        if fields(lhs) == fields(result) {
            self.rebuilds.insert(record, (object, ptr::from_ref(lhs)));
        }
        Ok(record)
    }

    pub(super) fn update<'a>(
        &mut self,
        result: &SpecExpr,
        lhs: &SpecExpr,
        changed: impl Iterator<Item = (&'a str, &'a SpecExpr)>,
        env: &Env,
    ) -> Result<Local> {
        // An immutable slot can be read after its replacement fields. This
        // leaves it available for borrows on the RHS and lets Perceus move it
        // directly into reconstruction. An effectful or mutable base is read first.
        let delay = matches!(&uncoerced(lhs).kind, E::Local(name) if env.get(name).is_some_and(|b| b.movable));
        let before = if delay {
            self.delayed_record_reads.insert(ptr::from_ref(lhs));
            None
        } else {
            Some(self.expr(lhs, env)?)
        };
        let mut updates = BTreeMap::new();
        for (name, value) in changed {
            updates.insert(name, self.expr(value, env)?);
        }
        let object = match before {
            Some(object) => object,
            None => self.expr(lhs, env)?,
        };
        let (Some(src), Some(dest)) = (fields(lhs), fields(result)) else {
            return self.emit(Operation::Update {
                object,
                fields: updates
                    .into_iter()
                    .map(|(name, local)| (name.into(), local))
                    .collect(),
            });
        };
        self.rebuild_start(object, src);
        let mut rebuilt = Vec::with_capacity(dest.len());
        for (field, _) in dest {
            let value = if let Some(&v) = updates.get(field.as_str()) {
                v
            } else {
                self.emit(Operation::Field {
                    object,
                    field: field.clone(),
                })?
            };
            rebuilt.push((field.clone(), value));
        }
        self.rebuilt(result, lhs, object, rebuilt)
    }

    pub(super) fn overlay(
        &mut self,
        result: &SpecExpr,
        lhs: &SpecExpr,
        rhs: &SpecExpr,
        env: &Env,
    ) -> Result<Local> {
        if let E::Record { fields, .. } = &uncoerced(rhs).kind
            && let (Ok(left_ty), Ok(result_ty)) = (typed(lhs), typed(result))
            && left_ty == result_ty
        {
            return self.update(
                result,
                lhs,
                fields.iter().map(|(name, e)| (name.as_str(), e)),
                env,
            );
        }
        let object = self.expr(lhs, env)?;
        let right = self.expr(rhs, env)?;
        let (Some(src), Some(overlay), Some(dest)) = (fields(lhs), fields(rhs), fields(result))
        else {
            return self.consume(vec![object, right]);
        };
        self.rebuild_start(object, src);
        self.hints
            .insert(right, CandidateShape::RecordExact(overlay.len()));
        let mut rebuilt = Vec::with_capacity(dest.len());
        for (field, _) in dest {
            let owner = if overlay.iter().any(|(label, _)| label == field) {
                right
            } else {
                object
            };
            let value = self.emit(Operation::Field {
                object: owner,
                field: field.clone(),
            })?;
            rebuilt.push((field.clone(), value));
        }
        self.rebuilt(result, lhs, object, rebuilt)
    }
}
