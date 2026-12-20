//! Fresh shallow updates (`{ ...r; f = v }`) of mutable and atomic storage
//! records (#1286).
//!
//! Allocates a fresh top-level storage object with separate writable slots
//! while preserving shared identity for legally `Dup` nested references.
//! Copied non-overridden slots must satisfy `Dup`; atomic slots copy via
//! per-slot `SeqCst` atomic loads rather than claiming a multi-slot snapshot.

use super::{Checker, K, Node, ShapeOwner, Span, StorageShape, Type, codes, slot_parts};
use crate::syntax::fields::FieldMode;
use crate::types::effects::sealed::SealedEffect;
use crate::types::typing::{StorageSpreadInfo, range};

impl Checker<'_> {
    /// Checked entry point (`check_storage_literal`) when the expected type is
    /// a storage handle (`Local s R`, `Owned R`, or confined mutable record).
    pub(super) fn check_storage_spread(&mut self, node: &Node, expected: &Type) {
        let items: Vec<&Node> = node.nodes().collect();
        let at = self.span(node);
        let Some(first) = items.first().copied() else {
            return;
        };
        if first.kind != K::RecordSpread {
            self.error(
                codes::T003,
                at,
                "mutable record spread must start with a single `...source` operand",
            );
            return;
        }
        let Some(operand) = first.nodes().next() else {
            return;
        };
        let source_ty = self.infer_field_receiver(operand);
        if matches!(self.store.resolve(&source_ty), Type::Error) {
            return;
        }
        if self.storage_shape(&source_ty).is_none() {
            self.expect_storage_value(&source_ty, expected, self.span(operand));
            return;
        }
        self.expect_storage_value(&source_ty, expected, at);
        let Some(shape) = self
            .storage_shape(expected)
            .or_else(|| self.storage_shape(&source_ty))
        else {
            return;
        };
        self.finish_storage_spread(node, &items, operand, &source_ty, &shape, Some(expected));
    }

    /// Completes checking a mutable-record spread for both checked (`expected`
    /// is `Some`) and inferred (`expected` is `None`) positions.
    #[allow(clippy::too_many_lines)]
    pub(in crate::types) fn finish_storage_spread(
        &mut self,
        node: &Node,
        items: &[&Node],
        operand: &Node,
        source_ty: &Type,
        shape: &StorageShape,
        expected: Option<&Type>,
    ) -> Type {
        let at = self.span(node);
        if let Some(extra) = items[1..].iter().find(|item| item.kind == K::RecordSpread) {
            self.error(
                codes::T003,
                self.span(extra),
                "mutable record spread supports only a single spread source",
            );
            return Type::Error;
        }
        let row = self.store.zonk_row(&shape.row);
        if row.tail.is_some() {
            self.error(
                codes::T003,
                self.span(operand),
                "mutable record spread requires a closed storage record",
            );
            return Type::Error;
        }
        let owner = self.resolve_storage_owner(shape, at, Some(SealedEffect::Alloc));
        if shape.owner == ShapeOwner::Exclusive {
            self.check_exclusive_fields(&row, items, self.span(operand));
        }
        let result_ty = expected.unwrap_or(source_ty).clone();
        let region = shape.region().cloned();
        self.check_storage_store(source_ty, region.as_ref(), self.span(operand));

        let mut overridden: Vec<String> = Vec::new();
        for item in &items[1..] {
            if item.kind != K::RecordField {
                continue;
            }
            let path = item.record_field_path();
            let Some(&label) = path.first() else {
                continue;
            };
            if path.len() > 1 {
                let joined: Vec<&str> = path.iter().map(|t| t.text(self.text)).collect();
                let path_span = Span::new(
                    self.file,
                    label.start,
                    path.last().expect("non-empty path").end,
                );
                self.error(
                    codes::T003,
                    path_span,
                    format!(
                        "nested record update path `{}` is not supported on mutable storage records",
                        joined.join(".")
                    ),
                );
                if let Some(value) = item.nodes().next() {
                    let _ = self.infer(value);
                }
                continue;
            }
            let name = label.text(self.text).to_owned();
            let label_span = self.token_span(label);
            let duplicate = overridden.contains(&name);
            if duplicate {
                self.duplicate_label(&name, label_span);
            }
            let Some(value) = item.nodes().next() else {
                continue;
            };
            let Some(slot_ty) = row.get(&name) else {
                self.error(
                    codes::T003,
                    label_span,
                    format!("storage record has no field `{name}`; mutable record spread cannot add fields"),
                );
                let _ = self.infer(value);
                continue;
            };
            let (_, field_ty) = slot_parts(slot_ty);
            self.field_path.push(name.clone());
            let actual = self.check_value(value, field_ty);
            self.field_path.pop();
            self.check_storage_store(&actual, region.as_ref(), self.span(value));
            #[cfg(feature = "ide")]
            self.note_field(label_span, &result_ty);
            if !duplicate {
                overridden.push(name);
            }
        }

        let operand_span: Span = self.span(operand);
        let mut slots = Vec::with_capacity(row.entries.len());
        let mut reads_cell = false;
        for (elem, slot_ty) in &row.entries {
            let name = elem.to_string();
            let (mode, field_ty) = slot_parts(slot_ty);
            if !overridden.contains(&name) {
                self.ownership_read_storage_field(&name, field_ty, operand_span);
                reads_cell |= mode != FieldMode::Plain;
            }
            slots.push((name, mode));
        }
        // copying a mutable or atomic slot reads it, which takes `State` as a
        // field load does; a `Local` owner's read is a local step instead
        if reads_cell && !matches!(shape.owner, ShapeOwner::Local(_)) {
            self.perform(&SealedEffect::State.row(), &Type::empty_row(), at);
        }

        self.typing
            .storage_spreads
            .insert(range(at), StorageSpreadInfo { owner, slots });
        self.note_value(node.range(), &result_ty);
        result_ty
    }
}
