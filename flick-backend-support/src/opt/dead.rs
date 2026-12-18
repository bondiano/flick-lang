//! Module-level dead top-level value elimination.

use std::collections::BTreeSet;

use flick_ir::Dict;

use super::walk::droppable;
use crate::ir::{Expr, ExprKind, ItemKind, Module};

/// Drops private top-level values nothing reaches whose definition shows
/// nothing when the module loads.
pub(super) fn unused_items(module: &mut Module, exported: &dyn Fn(&str) -> bool) {
    loop {
        let mut used = BTreeSet::new();
        for item in &module.items {
            item.each_body(&mut |e| globals(e, &module.name, &mut used));
            if let ItemKind::Instance { info, .. } = &item.kind {
                for (_, sup) in &info.supers {
                    dict_values(sup, &module.name, &mut used);
                }
                for (_, _, extra) in &info.defaults {
                    for d in extra {
                        dict_values(d, &module.name, &mut used);
                    }
                }
                if let Some((fields, _)) = &info.derived {
                    for d in fields {
                        dict_values(d, &module.name, &mut used);
                    }
                }
            }
        }
        let before = module.items.len();
        module.items.retain(|item| match &item.kind {
            ItemKind::Value {
                name, dicts, body, ..
            } => {
                exported(name)
                    || name.contains('$')
                    || used.contains(name)
                    || (dicts.is_empty() && !droppable(body))
            }
            _ => true,
        });
        if module.items.len() == before {
            return;
        }
    }
}

fn dict_values(dict: &Dict, module: &str, out: &mut BTreeSet<String>) {
    dict.each_global(&mut |is_inst, m, n| {
        if !is_inst && m == module {
            out.insert(n.to_owned());
        }
    });
}

fn globals(e: &Expr, module: &str, out: &mut BTreeSet<String>) {
    match &e.kind {
        ExprKind::Global {
            module: m, name, ..
        } if m == module => {
            out.insert(name.clone());
        }
        ExprKind::Method { dict, .. } => dict_values(dict, module, out),
        ExprKind::Dicts(_, dicts) => {
            for d in dicts {
                dict_values(d, module, out);
            }
        }
        _ => {}
    }
    e.each_child(&mut |c| globals(c, module, out));
}
