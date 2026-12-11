//! Lowering open and closed record rows, peeling `Type::Without` tails.

use flick_ir::TypeRef;

use super::IrTypeLower;
use crate::types::kinds::Kind;
use crate::types::ty::{Norm, Row, Type};

pub(super) enum RecordTail {
    Closed,
    Open(String),
    Erased,
}

impl IrTypeLower<'_, '_> {
    pub(super) fn record_tail(&self, tails: &[Type]) -> RecordTail {
        let mut tail = None;
        for t in tails {
            let mut cur = t;
            while let Type::Without { row, .. } = cur {
                cur = row;
            }
            match cur {
                Type::Var(v) if tail.is_none() => tail = Some(v.clone()),
                Type::Skolem(id) if tail.is_none() => {
                    tail = Some(self.checker.store.skolem_name(*id).to_owned());
                }
                Type::Meta(_) | Type::Error => return RecordTail::Erased,
                _ => {}
            }
        }
        match tail {
            Some(name) => RecordTail::Open(name),
            None => RecordTail::Closed,
        }
    }

    pub(super) fn convert_norm_record(&mut self, norm: &Norm, depth: u8) -> Option<TypeRef> {
        let mut fields = Vec::with_capacity(norm.entries.len());
        for (elem, fty) in &norm.entries {
            let Some(label) = elem.name() else {
                continue;
            };
            fields.push((label.to_owned(), self.convert_slot(fty, depth + 1)?));
        }
        let tail = match self.record_tail(&norm.tails) {
            RecordTail::Closed => None,
            RecordTail::Open(name) => Some(name),
            RecordTail::Erased => return None,
        };
        Some(self.interner.record(fields, tail))
    }

    /// Lowers a layout-relevant type argument, peeling `Type::Without` when
    /// `kind` is a layout row kind.
    pub(super) fn convert_layout_arg(
        &mut self,
        kind: &Kind,
        ty: &Type,
        depth: u8,
    ) -> Option<TypeRef> {
        if matches!(kind, Kind::Row(_)) {
            let mut bare = ty;
            while let Type::Captured { ty: inner, .. } | Type::Bounded { ty: inner, .. } = bare {
                bare = inner;
            }
            if matches!(bare, Type::Without { .. }) {
                let norm = self.checker.store.normalize(bare);
                if norm.entries.is_empty() {
                    if norm.tails.is_empty() {
                        return Some(self.interner.record(Vec::new(), None));
                    }
                    match self.record_tail(&norm.tails) {
                        RecordTail::Open(tail) => return Some(self.interner.var(tail)),
                        RecordTail::Erased => return None,
                        RecordTail::Closed => {}
                    }
                    if let [only] = norm.tails.as_slice() {
                        let mut cur = only;
                        while let Type::Without { row, .. } = cur {
                            cur = row;
                        }
                        return self.convert(cur, depth + 1);
                    }
                    return None;
                }
                return self.convert_norm_record(&norm, depth);
            }
        }
        self.convert(ty, depth)
    }

    pub(super) fn convert_record(&mut self, row: &Row, depth: u8) -> Option<TypeRef> {
        let norm = self.checker.store.normalize(&Type::Row(row.clone()));
        self.convert_norm_record(&norm, depth)
    }
}
