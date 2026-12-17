//! Bounded external reference queues and polymorphic candidate cursors for
//! [`super::DefTable`] preloading.

use std::collections::HashSet;
use std::mem;

use flick_ir::{Dict, Expr, ExprKind};

use super::{MAX_EXTERNAL_PROBES, join_nul, method_key, super_key, value_key};

#[inline(never)]
fn compact_sorted(vec: &mut Vec<String>, cap: usize) {
    vec.sort();
    vec.dedup();
    vec.truncate(cap);
}

fn push_bounded_sorted(vec: &mut Vec<String>, item: String, cap: usize) {
    vec.push(item);
    if vec.len() >= cap * 2 {
        compact_sorted(vec, cap);
    }
}

#[derive(Default)]
pub(super) struct StrQueue {
    items: Vec<String>,
    head: usize,
}

impl StrQueue {
    pub(super) fn push(&mut self, seen: &mut HashSet<String>, key: String) {
        if self.items.len() >= MAX_EXTERNAL_PROBES {
            return;
        }
        if seen.insert(key.clone()) {
            self.items.push(key);
        }
    }

    pub(super) fn pop(&mut self) -> Option<String> {
        let slot = self.items.get_mut(self.head)?;
        self.head += 1;
        Some(mem::take(slot))
    }
}

#[derive(Default)]
pub(super) struct RefQueues {
    pub(super) values: StrQueue,
    pub(super) methods: StrQueue,
    pub(super) supers: StrQueue,
    pub(super) seen: HashSet<String>,
    pub(super) ext_instances: Vec<String>,
    pub(super) polymorphic_methods: Vec<String>,
    pub(super) super_classes: Vec<String>,
}

/// Lazy lexicographical iterator over `ext_instances × items`.
///
/// Materializes only the two bounded sorted factor vectors (`O(|I| + |M|)`)
/// instead of the full Cartesian product (`O(|I| × |M|)`).
pub(super) struct PolyCursor {
    instances: Vec<String>,
    methods: Vec<String>,
    inst_idx: usize,
    method_idx: usize,
}

impl PolyCursor {
    pub(super) fn from_parts(mut instances: Vec<String>, mut items: Vec<String>) -> Self {
        compact_sorted(&mut instances, MAX_EXTERNAL_PROBES);
        compact_sorted(&mut items, MAX_EXTERNAL_PROBES);
        PolyCursor {
            instances,
            methods: items,
            inst_idx: 0,
            method_idx: 0,
        }
    }

    pub(super) fn next(&mut self) -> Option<(&str, &str, &str)> {
        if self.methods.is_empty() {
            return None;
        }
        while let Some(inst) = self.instances.get(self.inst_idx) {
            if let Some(method) = self.methods.get(self.method_idx) {
                let Some((owner, instance)) = inst.split_once('\0') else {
                    self.inst_idx += 1;
                    self.method_idx = 0;
                    continue;
                };
                self.method_idx += 1;
                return Some((owner, instance, method.as_str()));
            }
            self.inst_idx += 1;
            self.method_idx = 0;
        }
        None
    }
}

pub(super) fn enqueue_refs(root: &Expr, current_module: &str, queues: &mut RefQueues) {
    let mut stack = vec![root];
    while let Some(e) = stack.pop() {
        match &e.kind {
            ExprKind::Global { module, name, .. } if module != current_module => {
                queues
                    .values
                    .push(&mut queues.seen, value_key(module, name));
            }
            ExprKind::Method { dict, name, .. } => {
                walk_dict(dict, Some(name), current_module, queues);
            }
            ExprKind::Dicts(_, dicts) => {
                for dict in dicts {
                    walk_dict(dict, None, current_module, queues);
                }
            }
            _ => {}
        }
        e.each_child(&mut |child| stack.push(child));
    }
}

pub(super) fn walk_dict(
    root: &Dict,
    method: Option<&str>,
    current_module: &str,
    queues: &mut RefQueues,
) {
    let mut inst_stack: Vec<&Dict> = Vec::new();
    if let Some(method_name) = method {
        let mut stack = vec![root];
        while let Some(d) = stack.pop() {
            match d {
                Dict::Instance { module, name, args } => {
                    queues
                        .methods
                        .push(&mut queues.seen, method_key(module, name, method_name));
                    for arg in args {
                        stack.push(arg);
                        inst_stack.push(arg);
                    }
                }
                Dict::Super { dict, class } => {
                    enqueue_super_ref(dict, class, current_module, queues);
                    stack.push(dict);
                }
                Dict::Lambda { body, .. } => stack.push(body),
                Dict::Apply { func, args } => {
                    stack.push(func);
                    for arg in args {
                        stack.push(arg);
                        inst_stack.push(arg);
                    }
                }
                Dict::Structural { fields, .. } => {
                    for field in fields {
                        stack.push(field);
                    }
                }
                Dict::Value { module, name } => {
                    if module != current_module {
                        queues
                            .values
                            .push(&mut queues.seen, value_key(module, name));
                    }
                }
                Dict::Given(_) | Dict::Field(_) | Dict::Opened { .. } => {
                    push_bounded_sorted(
                        &mut queues.polymorphic_methods,
                        method_name.to_owned(),
                        MAX_EXTERNAL_PROBES,
                    );
                }
                _ => {}
            }
        }
    } else {
        inst_stack.push(root);
    }

    while let Some(d) = inst_stack.pop() {
        match d {
            Dict::Instance { module, name, args } => {
                if module != current_module {
                    push_bounded_sorted(
                        &mut queues.ext_instances,
                        join_nul(&[module, name]),
                        MAX_EXTERNAL_PROBES,
                    );
                }
                for arg in args {
                    inst_stack.push(arg);
                }
            }
            Dict::Super { dict, class } => {
                enqueue_super_ref(dict, class, current_module, queues);
                inst_stack.push(dict);
            }
            Dict::Lambda { body, .. } => inst_stack.push(body),
            Dict::Apply { func, args } => {
                inst_stack.push(func);
                for arg in args {
                    inst_stack.push(arg);
                }
            }
            Dict::Value { module, name } => {
                if module != current_module {
                    queues
                        .values
                        .push(&mut queues.seen, value_key(module, name));
                }
            }
            Dict::Structural { fields, .. } => {
                for field in fields {
                    inst_stack.push(field);
                }
            }
            _ => {}
        }
    }
}

fn enqueue_super_ref(dict: &Dict, class: &str, current_module: &str, queues: &mut RefQueues) {
    match dict {
        Dict::Instance { module, name, .. } if module != current_module => {
            queues
                .supers
                .push(&mut queues.seen, super_key(module, name, class));
        }
        Dict::Given(_)
        | Dict::Field(_)
        | Dict::Opened { .. }
        | Dict::Super { .. }
        | Dict::Apply { .. } => {
            push_bounded_sorted(
                &mut queues.super_classes,
                class.to_owned(),
                MAX_EXTERNAL_PROBES,
            );
        }
        _ => {}
    }
}
