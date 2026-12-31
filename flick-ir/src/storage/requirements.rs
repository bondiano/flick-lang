use crate::Expr;
use std::collections::BTreeSet;

use super::{
    NO_ALLOC_CAPABILITY, PRIVATE_STORAGE_CAPABILITIES, STORAGE_REUSE_CAPABILITY, StorageFieldMode,
    StorageLayout, StorageOp, slot_type,
};

/// The functions of `OwnedArray` that give its storage away as a list.
fn hands_storage_over(module: &str, name: &str) -> bool {
    module == "OwnedArray.Core" && matches!(name, "share" | "freeze_zero_copy")
}

impl crate::Module {
    /// Enumerate storage instructions in this module that are not supported on
    /// single-owner private storage handles (e.g. `Shared`, RMW atomics,
    /// `Publication`, `Transfer`).
    pub fn each_unsupported_private_storage(&self, f: impl FnMut(&'static str, crate::Span)) {
        self.each_unsupported_private_storage_where(&|_| true, f);
    }

    /// [`Self::each_unsupported_private_storage`] of the items `reached`
    /// marks, as [`crate::Program::reached_items`] gives them.
    pub fn each_unsupported_private_storage_in(
        &self,
        reached: &[bool],
        f: impl FnMut(&'static str, crate::Span),
    ) {
        self.each_unsupported_private_storage_where(
            &|i| reached.get(i).copied().unwrap_or(true),
            f,
        );
    }

    fn each_unsupported_private_storage_where(
        &self,
        keep: &dyn Fn(usize) -> bool,
        mut f: impl FnMut(&'static str, crate::Span),
    ) {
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
        for (_, item) in self.items.iter().enumerate().filter(|(i, _)| keep(*i)) {
            item.each_body(&mut |body| walk(body, &mut f));
        }
    }

    /// Enumerate instruction requirements and source locations from the actual IR.
    pub fn each_storage_requirement(&self, f: impl FnMut(&'static str, crate::Span)) {
        self.each_storage_requirement_where(&|_| true, f);
    }

    /// [`Self::each_storage_requirement`] of the items `reached` marks, as
    /// [`crate::Program::reached_items`] gives them: an item that does not
    /// run demands nothing, nor does an ownership claim about it.
    pub fn each_storage_requirement_in(
        &self,
        reached: &[bool],
        f: impl FnMut(&'static str, crate::Span),
    ) {
        self.each_storage_requirement_where(&|i| reached.get(i).copied().unwrap_or(true), f);
    }

    fn each_storage_requirement_where(
        &self,
        keep: &dyn Fn(usize) -> bool,
        mut f: impl FnMut(&'static str, crate::Span),
    ) {
        fn walk(expr: &Expr, f: &mut dyn FnMut(&'static str, crate::Span)) {
            if let crate::ExprKind::Global { module, name, .. } = &expr.kind
                && hands_storage_over(module, name)
            {
                f(STORAGE_REUSE_CAPABILITY, expr.span);
            }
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
        for (_, item) in self.items.iter().enumerate().filter(|(i, _)| keep(*i)) {
            item.each_body(&mut |body| walk(body, &mut f));
        }
        let item_at = |name: &str| {
            self.items.iter().position(|item| match &item.kind {
                crate::ItemKind::Value { name: n, .. } => n == name,
                crate::ItemKind::Foreign(foreign) => foreign.name == name,
                _ => false,
            })
        };
        let span_at = |at: Option<usize>| {
            at.map_or_else(
                || crate::Span::new(crate::FileId::new(0), 0, 0),
                |i| self.items[i].span,
            )
        };
        // a claim about an item of no other kind is kept, as before
        let counts = |at: Option<usize>| at.is_none_or(keep);
        for claim in &self.exports.ownership_evidence {
            let at = item_at(&claim.item);
            if !counts(at) {
                continue;
            }
            let span = span_at(at);
            if claim.validate_shape().is_err() {
                f("ownership.invalid-evidence", span);
            } else if let Some(cap) = claim.required_capability {
                f(cap.as_str(), span);
            }
        }
        for demand in &self.exports.no_alloc {
            if counts(item_at(&demand.item)) {
                f(NO_ALLOC_CAPABILITY, demand.span);
            }
        }
        for exported in &self.exports.values {
            let at = item_at(&exported.name);
            if let Some(summary) = &exported.ownership
                && counts(at)
            {
                let span = span_at(at);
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
    /// The storage capabilities of the items the program runs: an item of a
    /// built-in module it never reaches demands none. The host and request
    /// validation both count them so.
    pub fn storage_requirements(&self) -> BTreeSet<&'static str> {
        let mut names = BTreeSet::new();
        self.each_storage_requirement(|name, _| {
            names.insert(name);
        });
        names
    }

    /// Keep the introducing span for diagnostics on all execution paths.
    pub fn each_storage_requirement(&self, mut f: impl FnMut(&'static str, crate::Span)) {
        for (module, reached) in self.modules.iter().zip(self.reached_items()) {
            module.each_storage_requirement_in(&reached, &mut f);
        }
    }

    /// A descriptor can advertise a storage class without implementing every
    /// atomic operation. Recheck the instruction set independently.
    pub fn unsupported_private_operation(&self) -> Option<(&'static str, crate::Span)> {
        let mut unsupported = None;
        for (module, reached) in self.modules.iter().zip(self.reached_items()) {
            module.each_unsupported_private_storage_in(&reached, |name, span| {
                unsupported.get_or_insert((name, span));
            });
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
