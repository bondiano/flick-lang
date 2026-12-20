//! Field read and write checking for storage records (`Local`, `Owned`, and
//! confined mutable records).

use crate::types::effects::sealed::SealedEffect;
use crate::types::ownership::DiscardReason;

use super::{Checker, FieldMode, K, Node, Span, StorageShape, Type, codes, mode_name, slot_parts};

impl Checker<'_> {
    pub(in crate::types) fn read_storage_field(
        &mut self,
        shape: &StorageShape,
        label: &str,
        at: Span,
        label_span: Span,
        pure_accessor: bool,
    ) -> Type {
        let Some(slot) = shape.row.get(label) else {
            self.error(
                codes::T003,
                label_span,
                format!("storage record has no field `{label}`"),
            );
            return Type::Error;
        };
        let (mode, ty) = slot_parts(slot);
        if pure_accessor && mode != FieldMode::Plain {
            self.error(
                codes::T003,
                label_span,
                format!(
                    "field `{label}` requires immutable access, but it is {}",
                    mode_name(mode)
                ),
            );
            return Type::Error;
        }
        if mode == FieldMode::Atomic {
            self.error(
                codes::T003,
                label_span,
                format!("field `{label}` is atomic; ordinary field access requires immutable or mutable access (use an atomic load)"),
            );
            return Type::Error;
        }
        let mutable = mode == FieldMode::Mutable && !self.shared_read(shape.region());
        self.storage_operation(shape, at, mutable.then_some(SealedEffect::State));
        let value = self.instantiate(ty, at);
        self.ownership_read_storage_field(label, &value, label_span);
        // a lent path goes into its loan alone, which gives nothing of it back
        if self.reads_lent_path(label_span) {
            return value;
        }
        // An alias may have stored a value in this field. Its abstract payload
        // can still reach the cell's region, even after a later projection.
        self.retain_storage(&value, shape.region())
    }

    pub(in crate::types) fn write_storage_field(
        &mut self,
        assignment: &Node,
        target: &Node,
        value: Option<&Node>,
        compound: Option<(K, &'static str)>,
    ) {
        let Some(receiver) = target.nodes().next() else {
            return;
        };
        let Some(label) = target.child_tokens().find(|t| t.kind == K::Ident) else {
            return;
        };
        let name = label.text(self.text);
        let at = self.token_span(label);
        let ty = self.infer_field_receiver(receiver);
        if matches!(self.store.resolve(&ty), Type::Error) {
            return;
        }
        let Some(shape) = self.storage_shape(&ty) else {
            if let Type::Record(row) = self.whnf(&ty) {
                if row.get(name).is_some() {
                    self.error(
                        codes::T069,
                        at,
                        format!("field `{name}` is immutable; assignment requires mutable access"),
                    );
                } else {
                    self.error(codes::T003, at, format!("record has no field `{name}`"));
                }
            } else {
                self.error(
                    codes::T069,
                    at,
                    format!("assignment requires a mutable field `{name}`"),
                );
            }
            return;
        };
        let Some(field) = shape.row.get(name) else {
            self.error(
                codes::T003,
                at,
                format!("storage record has no field `{name}`"),
            );
            return;
        };
        let (mode, field) = slot_parts(field);
        if mode != FieldMode::Mutable {
            let message = if mode == FieldMode::Atomic {
                if compound.is_some() {
                    "is atomic; compound assignment is not atomic (use an explicit atomic operation)"
                } else {
                    "is atomic; assignment requires mutable access (use an atomic store)"
                }
            } else {
                "is immutable; assignment requires mutable access"
            };
            self.error(codes::T069, at, format!("field `{name}` {message}"));
            return;
        }
        self.storage_operation(&shape, self.span(assignment), Some(SealedEffect::State));
        if let Some((base_op, op_str)) = compound {
            self.ownership_read_storage_field(name, field, at);
            self.note_ir_value(target.range(), field);
            self.record_compound_operator(assignment, field, base_op, op_str);
        }
        self.ownership_discard_type(field, at, DiscardReason::OverwriteStorageField);
        if let Some(value) = value {
            let since = self.diagnostics.len();
            let actual = self.check_value(value, field);
            if self.diagnostics[since..]
                .iter()
                .all(|d| d.code != codes::G002)
            {
                self.check_storage_store(&actual, shape.region(), self.span(value));
            }
        }
    }
}
