use crate::Expr;
use std::collections::BTreeSet;

use super::{PRIVATE_STORAGE_CAPABILITIES, StorageFieldMode, StorageLayout, StorageOp, slot_type};

impl crate::Module {
    /// Enumerate storage instructions in this module that are not supported on
    /// single-owner private storage handles (e.g. `Shared`, RMW atomics,
    /// `Publication`, `Transfer`).
    pub fn each_unsupported_private_storage(&self, mut f: impl FnMut(&'static str, crate::Span)) {
        fn walk(expr: &Expr, f: &mut dyn FnMut(&'static str, crate::Span)) {
            if let crate::ExprKind::Storage(storage) = &expr.kind {
                if !storage.op.is_private_operation() {
                    f(storage.op.capability(), expr.span);
                }
                if matches!(storage.op, StorageOp::Alloc { .. })
                    && let Some(layout) = expr.ty.as_deref().and_then(StorageLayout::from_type)
                {
                    for (_, ty) in layout.fields {
                        if slot_type(ty).0 == StorageFieldMode::Publication {
                            f("storage.publication", expr.span);
                        }
                    }
                }
            }
            expr.each_child(&mut |child| walk(child, f));
        }
        for item in &self.items {
            item.each_body(&mut |body| walk(body, &mut f));
        }
    }

    /// Enumerate instruction requirements and source locations from the actual IR.
    pub fn each_storage_requirement(&self, mut f: impl FnMut(&'static str, crate::Span)) {
        fn walk(expr: &Expr, f: &mut dyn FnMut(&'static str, crate::Span)) {
            if let crate::ExprKind::Storage(storage) = &expr.kind {
                f(storage.op.capability(), expr.span);
                if storage.validate_memory().is_err() {
                    f("memory.invalid-evidence", expr.span);
                } else if let Some(contract) = &storage.evidence {
                    for property in &contract.required {
                        if let Some(name) = property.capability() {
                            f(name, expr.span);
                        }
                    }
                }
                if matches!(storage.op, StorageOp::Alloc { .. })
                    && let Some(layout) = expr.ty.as_deref().and_then(StorageLayout::from_type)
                {
                    for (_, ty) in layout.fields {
                        match slot_type(ty).0 {
                            StorageFieldMode::Atomic => f("storage.atomic", expr.span),
                            StorageFieldMode::Publication => f("storage.publication", expr.span),
                            StorageFieldMode::Plain | StorageFieldMode::Mutable => {}
                        }
                    }
                }
            }
            expr.each_child(&mut |child| walk(child, f));
        }
        for item in &self.items {
            item.each_body(&mut |body| walk(body, &mut f));
        }
        let item_span = |name: &str| {
            self.items
                .iter()
                .find(|item| match &item.kind {
                    crate::ItemKind::Value { name: n, .. } => n == name,
                    crate::ItemKind::Foreign(foreign) => foreign.name == name,
                    _ => false,
                })
                .map_or_else(|| crate::Span::new(crate::FileId::new(0), 0, 0), |i| i.span)
        };
        for claim in &self.exports.ownership_evidence {
            let span = item_span(&claim.item);
            if claim.validate_shape().is_err() {
                f("ownership.invalid-evidence", span);
            } else if let Some(cap) = claim.required_capability {
                f(cap.as_str(), span);
            }
        }
        for exported in &self.exports.values {
            if let Some(summary) = &exported.ownership {
                let span = item_span(&exported.name);
                if summary.validate_shape().is_err() {
                    f("ownership.invalid-evidence", span);
                } else {
                    for cap in &summary.required_capabilities {
                        f(cap.as_str(), span);
                    }
                }
            }
        }
    }
}

impl crate::Program {
    /// The storage capabilities of the modules the program runs: a built-in
    /// module it never reaches demands none. The host and request validation
    /// both count them so.
    pub fn storage_requirements(&self) -> BTreeSet<&'static str> {
        let mut names = BTreeSet::new();
        self.each_storage_requirement(|name, _| {
            names.insert(name);
        });
        names
    }

    /// Keep the introducing span for diagnostics on all execution paths.
    pub fn each_storage_requirement(&self, mut f: impl FnMut(&'static str, crate::Span)) {
        for (module, reached) in self.modules.iter().zip(self.reached_modules()) {
            if reached {
                module.each_storage_requirement(&mut f);
            }
        }
    }

    /// A descriptor can advertise a storage class without implementing every
    /// atomic operation. Recheck the instruction set independently.
    pub fn unsupported_private_operation(&self) -> Option<(&'static str, crate::Span)> {
        let mut unsupported = None;
        for (module, reached) in self.modules.iter().zip(self.reached_modules()) {
            if reached {
                module.each_unsupported_private_storage(|name, span| {
                    unsupported.get_or_insert((name, span));
                });
            }
        }
        unsupported
    }

    /// Returns the first capability name in this program that is not supported
    /// on single-owner private storage handles (`Local`, `Confined`,
    /// `Exclusive`), checking both required capabilities and unsupported
    /// operations (such as `Shared` storage, atomic RMW/stores, `Publication`,
    /// or `Transfer`).
    pub fn unsupported_private_storage(&self) -> Option<&'static str> {
        self.storage_requirements()
            .into_iter()
            .find(|name| !PRIVATE_STORAGE_CAPABILITIES.contains(name))
            .or_else(|| self.unsupported_private_operation().map(|(name, _)| name))
    }
}

/// Transform hooks can rewrite unrelated code, but cannot mint a host
/// obligation or silently drop one. Keep the module, enclosing item, source
/// site, exact operation and range operands together across the boundary.
fn requests(program: &crate::Program) -> Vec<(&str, crate::Span, &Expr)> {
    fn visit<'a>(expr: &'a Expr, emit: &mut impl FnMut(&'a Expr)) {
        if let crate::ExprKind::Storage(storage) = &expr.kind
            && storage.evidence.is_some()
        {
            emit(expr);
        }
        expr.each_child(&mut |child| visit(child, emit));
    }
    let mut out = vec![];
    for module in &program.modules {
        for item in &module.items {
            item.each_body(&mut |body| {
                visit(body, &mut |expr| {
                    out.push((module.name.as_str(), item.span, expr));
                });
            });
        }
    }
    out
}

impl crate::Program {
    pub fn same_memory_requests(&self, transformed: &Self) -> bool {
        requests(self) == requests(transformed)
    }
}
