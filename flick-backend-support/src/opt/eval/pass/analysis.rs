//! Single-pass iterative module analysis supporting materialization visibility
//! and single-use private definition credit.

use std::collections::{HashMap, HashSet};

use flick_ir::{Dict, ExprKind, ItemKind, Module, Pat};

use crate::opt::eval::materialize::{ctor_key, expr_cost, global_key};
use crate::opt::eval::value::{each_expr_pat, walk_pat};

/// Combined module analysis result computed in one iterative AST walk.
pub(super) struct ModuleAnalysis {
    pub(super) visible_external_ctors: HashSet<String>,
    pub(super) visible_external_globals: HashSet<String>,
    pub(super) single_use_private: HashMap<String, usize>,
}

/// Collects visible external constructors/globals and single-use private
/// top-level definition node sizes in a single iterative walk over `module`.
pub(super) fn analyze_module(module: &Module, exported: &dyn Fn(&str) -> bool) -> ModuleAnalysis {
    let mut visible_ctors = HashSet::new();
    let mut visible_globals = HashSet::new();
    let mut refs: HashMap<String, usize> = HashMap::new();
    for item in &module.items {
        item.each_body(&mut |expr| {
            let mut stack = vec![expr];
            while let Some(e) = stack.pop() {
                match &e.kind {
                    ExprKind::Global {
                        module: m, name, ..
                    } if m == &module.name => {
                        if let Some(count) = refs.get_mut(name.as_str()) {
                            *count += 1;
                        } else {
                            refs.insert(name.clone(), 1);
                        }
                    }
                    ExprKind::Global {
                        module: m, name, ..
                    } => {
                        visible_globals.insert(global_key(m, name));
                    }
                    ExprKind::Con(c) if c.module != module.name => {
                        visible_ctors.insert(ctor_key(&c.module, &c.ty, &c.name));
                    }
                    ExprKind::Dicts(_, dicts) => {
                        for d in dicts {
                            collect_dict_globals(d, &module.name, &mut visible_globals);
                        }
                    }
                    ExprKind::Method { dict, .. } => {
                        collect_dict_globals(dict, &module.name, &mut visible_globals);
                    }
                    _ => {}
                }
                each_expr_pat(e, true, &mut |pat| {
                    collect_pat_ctors(pat, &module.name, &mut visible_ctors);
                });
                e.each_child(&mut |child| stack.push(child));
            }
        });
    }
    let mut sizes: HashMap<String, usize> = HashMap::new();
    for item in &module.items {
        if let ItemKind::Value {
            name, dicts, body, ..
        } = &item.kind
            && dicts.is_empty()
            && !exported(name)
            && !name.contains('$')
            && refs.get(name.as_str()) == Some(&1)
        {
            sizes.insert(name.clone(), expr_cost(body).nodes as usize);
        }
    }
    ModuleAnalysis {
        visible_external_ctors: visible_ctors,
        visible_external_globals: visible_globals,
        single_use_private: sizes,
    }
}

fn collect_dict_globals(root: &Dict, current_module: &str, out: &mut HashSet<String>) {
    let mut stack = vec![root];
    while let Some(d) = stack.pop() {
        match d {
            Dict::Value { module, name } if module != current_module => {
                out.insert(global_key(module, name));
            }
            Dict::Instance { args, .. } | Dict::Structural { fields: args, .. } => {
                for a in args {
                    stack.push(a);
                }
            }
            Dict::Super { dict, .. } | Dict::Lambda { body: dict, .. } => stack.push(dict),
            Dict::Apply { func, args } => {
                stack.push(func);
                for a in args {
                    stack.push(a);
                }
            }
            _ => {}
        }
    }
}

fn collect_pat_ctors(root: &Pat, current_module: &str, out: &mut HashSet<String>) {
    walk_pat(root, &mut |pat| {
        if let Pat::Con(c, _) = pat
            && c.module != current_module
        {
            out.insert(ctor_key(&c.module, &c.ty, &c.name));
        }
    });
}
