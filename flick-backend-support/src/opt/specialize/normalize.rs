//! Module-wide quantified dictionary normalization and combined instance lookup.

use std::collections::BTreeMap;

use flick_ir::{Expr, ExprKind, ItemKind, Module};

use crate::dict_norm::{
    InstanceLookup, InstanceSummary, NormLimits, count_quant_nodes, is_instance_construction_pure,
    normalize_dict,
};

/// Normalizes every [`Dict`] in `module` (instance superclasses/defaults/derived
/// fields and every `Method`/`Dicts` expression) using bounded beta reduction
/// and construction-pure superclass projection.
pub(in crate::opt) fn normalize_module_dicts(module: &mut Module, instances: &dyn InstanceLookup) {
    for item in &mut module.items {
        if !item.allows_optimization() {
            continue;
        }
        match &mut item.kind {
            ItemKind::Value { body, .. } | ItemKind::Destructure { body, .. } => {
                normalize_expr_dicts(body, instances);
            }
            ItemKind::Instance { info, methods } => {
                for (_, sup) in &mut info.supers {
                    *sup = normalize_dict(sup, instances, NormLimits::default()).dict;
                }
                for (_, _, extra) in &mut info.defaults {
                    for d in extra {
                        *d = normalize_dict(d, instances, NormLimits::default()).dict;
                    }
                }
                if let Some((fields, _)) = &mut info.derived {
                    for d in fields {
                        *d = normalize_dict(d, instances, NormLimits::default()).dict;
                    }
                }
                for (_, m) in methods {
                    normalize_expr_dicts(m, instances);
                }
            }
            ItemKind::Foreign(f) => {
                if let Some(catch) = &mut f.catch {
                    normalize_expr_dicts(catch, instances);
                }
            }
            ItemKind::Constructor(_) | ItemKind::Service { .. } => {}
        }
    }
}

pub(in crate::opt) fn normalize_expr_dicts(e: &mut Expr, instances: &dyn InstanceLookup) {
    e.walk_preorder_mut(&mut |node| match &mut node.kind {
        ExprKind::Method { dict, .. } => {
            *dict = normalize_dict(dict, instances, NormLimits::default()).dict;
        }
        ExprKind::Dicts(_, dicts) => {
            for d in dicts {
                *d = normalize_dict(d, instances, NormLimits::default()).dict;
            }
        }
        _ => {}
    });
}

/// Counts total `Dict::Apply` and `Dict::Lambda` nodes across all dictionary
/// positions in `e`.
pub(in crate::opt) fn count_expr_quant_nodes(e: &Expr) -> usize {
    let mut total = 0;
    e.walk_preorder(&mut |node| {
        total += match &node.kind {
            ExprKind::Method { dict, .. } => {
                let (a, l) = count_quant_nodes(dict);
                a + l
            }
            ExprKind::Dicts(_, dicts) => dicts
                .iter()
                .map(|d| {
                    let (a, l) = count_quant_nodes(d);
                    a + l
                })
                .sum(),
            _ => 0,
        };
    });
    total
}

/// Combines the current module's own instances with an external
/// [`InstanceLookup`], allowing intra-module superclass projection even when
/// callers pass [`crate::dict_norm::NoInstanceLookup`].
pub(in crate::opt) struct CombinedInstanceLookup<'a> {
    this_module: String,
    own: BTreeMap<String, InstanceSummary>,
    external: &'a dyn InstanceLookup,
}

impl<'a> CombinedInstanceLookup<'a> {
    pub(in crate::opt) fn new(module: &Module, external: &'a dyn InstanceLookup) -> Self {
        let mut own = BTreeMap::new();
        for item in &module.items {
            if let ItemKind::Instance { info, methods } = &item.kind {
                own.insert(
                    info.name.clone(),
                    InstanceSummary {
                        context: info.context.clone(),
                        supers: info.supers.clone(),
                        construction_pure: is_instance_construction_pure(info, methods),
                    },
                );
            }
        }
        Self {
            this_module: module.name.clone(),
            own,
            external,
        }
    }
}

impl InstanceLookup for CombinedInstanceLookup<'_> {
    fn lookup_instance(&self, module: &str, name: &str) -> Option<InstanceSummary> {
        if module == self.this_module {
            return self.own.get(name).cloned();
        }
        self.external.lookup_instance(module, name)
    }

    fn is_value_reachable(&self, module: &str, name: &str) -> bool {
        module == self.this_module || self.external.is_value_reachable(module, name)
    }
}
