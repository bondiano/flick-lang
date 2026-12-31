//! Reads local state: a record of a `mut` block that code writes in place.

use flick_ir::{Lit, Span, StorageExpr, StorageOp, StorageOwner};

use super::{Code, Env, Reader};
use crate::term::Term;

impl<'a> Reader<'a> {
    /// What an operation on memory gives, when it is one on local state.
    pub(super) fn storage(&mut self, storage: &'a StorageExpr, env: &Env, at: Span) -> Term {
        use StorageOp::{Alloc, AtOnce, Load, Region, RegionParam, Store};
        use StorageOwner::Local;
        match (&storage.op, &storage.operands[..]) {
            // the body of a handler, which has no effect left, or of a block,
            // whose state its value does not hold
            (AtOnce | Region { .. } | RegionParam { .. }, [body]) => self.expr(body, env),
            (
                Alloc {
                    owner: Local(_),
                    labels,
                },
                fields,
            ) => {
                let fields = self.all(fields, env);
                self.code(
                    Code::Cells(labels.iter().cloned().zip(fields).collect()),
                    None,
                )
            }
            (
                Load {
                    owner: Local(_),
                    field,
                },
                [cells],
            ) => {
                let cells = self.expr(cells, env);
                let held = self.cell(&cells, field).map(|(_, held)| held.clone());
                held.map_or_else(|| unknown(&cells, at), |held| self.known(&held, at))
            }
            (
                Store {
                    owner: Local(_),
                    field,
                },
                [cells, value],
            ) => {
                let cells = self.expr(cells, env);
                let value = self.expr(value, env);
                if self.left.is_some() {
                    return super::effects::gone(at);
                }
                let shared = self.shared;
                let Some((id, held)) = self.cell(&cells, field) else {
                    return unknown(&cells, at);
                };
                // the other branch does not write it, so no later code knows it
                *held = if id < shared {
                    Term::unsupported("a write that only one branch makes", at)
                } else {
                    value
                };
                Term::Lit(Lit::Unit).after(held)
            }
            _ => Term::unsupported("an operation on memory", at),
        }
    }

    /// The cell `field` of a record in local state, and the number of the record.
    fn cell(&mut self, cells: &Term, field: &str) -> Option<(usize, &mut Term)> {
        let Term::Function(id) = cells else {
            return None;
        };
        let Code::Cells(fields) = &mut self.functions[*id].code else {
            return None;
        };
        let (_, held) = fields.iter_mut().find(|(label, _)| label == field)?;
        Some((*id, held))
    }
}

fn unknown(cells: &Term, at: Span) -> Term {
    Term::unsupported("local state that one branch chooses", at).after(cells)
}
