//! Deterministic pre-order site indexing for branches, matches, and indirect
//! applications across typed Flick IR bodies.

use std::collections::BTreeMap;

use crate::{Expr, ExprKind, Item, ItemKind, Module, Span};

/// Pre-order site tables extracted from one typed IR item before VM rewrites.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct IrSiteInfo {
    /// `(site_index, span)` for conditional branches (`If`, `Loop`, conditional `ControlLoop`).
    pub branch_spans: Vec<(u32, Span)>,
    /// `(site_index, span)` for `Match` expressions.
    pub match_spans: Vec<(u32, Span)>,
    /// `(site_index, span)` for application sites (`App`).
    pub apply_spans: Vec<(u32, Span)>,
}

impl IrSiteInfo {
    /// Resolves a bytecode span `(start, end)` to the innermost enclosing IR
    /// branch site index, when spans are non-empty.
    #[must_use]
    pub fn find_branch_site_for_range(&self, start: u32, end: u32) -> Option<u32> {
        if start == 0 && end == 0 {
            return None;
        }
        self.branch_spans
            .iter()
            .filter(|(_, sp)| sp.start <= start && end <= sp.end && sp.end > sp.start)
            .min_by_key(|(_, sp)| sp.end.saturating_sub(sp.start))
            .map(|(site, _)| *site)
    }

    /// Resolves a bytecode span `(start, end)` to the innermost enclosing IR
    /// match site index, when spans are non-empty.
    #[must_use]
    pub fn find_match_site_for_range(&self, start: u32, end: u32) -> Option<u32> {
        if start == 0 && end == 0 {
            return None;
        }
        self.match_spans
            .iter()
            .filter(|(_, sp)| sp.start <= start && end <= sp.end && sp.end > sp.start)
            .min_by_key(|(_, sp)| sp.end.saturating_sub(sp.start))
            .map(|(site, _)| *site)
    }
}

/// Collects deterministic pre-order branch, match, and application site tables
/// for one typed IR [`Item`].
#[must_use]
pub fn collect_item_sites(item: &Item) -> IrSiteInfo {
    let mut info = IrSiteInfo::default();
    item.each_body(&mut |expr| collect_expr_sites(expr, &mut info));
    info
}

/// Collects `(module, name) -> IrSiteInfo` across borrowed [`Module`]s.
#[must_use]
pub fn collect_modules_sites<'a>(
    modules: impl IntoIterator<Item = &'a Module>,
) -> BTreeMap<(String, String), IrSiteInfo> {
    let mut out = BTreeMap::new();
    for module in modules {
        for item in &module.items {
            if let ItemKind::Value { name, .. } = &item.kind {
                let info = collect_item_sites(item);
                out.insert((module.name.clone(), name.clone()), info);
            }
        }
    }
    out
}

fn collect_expr_sites(root: &Expr, info: &mut IrSiteInfo) {
    let mut branch_idx = u32::try_from(info.branch_spans.len()).unwrap_or(u32::MAX);
    let mut match_idx = u32::try_from(info.match_spans.len()).unwrap_or(u32::MAX);
    let mut apply_idx = u32::try_from(info.apply_spans.len()).unwrap_or(u32::MAX);
    root.walk_preorder(&mut |expr| match &expr.kind {
        ExprKind::If(..)
        | ExprKind::Loop { .. }
        | ExprKind::ControlLoop {
            condition: Some(_), ..
        } => {
            info.branch_spans.push((branch_idx, expr.span));
            branch_idx = branch_idx.saturating_add(1);
        }
        ExprKind::Match(..) => {
            info.match_spans.push((match_idx, expr.span));
            match_idx = match_idx.saturating_add(1);
        }
        ExprKind::App { .. } => {
            info.apply_spans.push((apply_idx, expr.span));
            apply_idx = apply_idx.saturating_add(1);
        }
        _ => {}
    });
}
