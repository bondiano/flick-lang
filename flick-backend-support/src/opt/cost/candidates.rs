//! Candidate discovery and recursion/visibility guards for cost-driven inlining.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use crate::ir::{Expr, ExprKind, Item, ItemKind, Param, Stage};
use flick_ir::Dict;

use super::{InlineBudget, OptimizeContext};
use crate::opt::specialize::Generic;
use crate::opt::walk::size;
use crate::opt::{Generics, inline};

/// Candidate pure function body eligible for target-cost-driven inlining.
#[derive(Clone)]
pub(super) struct CostCallee {
    pub type_params: Vec<String>,
    pub dicts: Vec<String>,
    pub params: Vec<Param>,
    pub body: Expr,
}

/// Per-round lookup of same-module and built-in pure candidates within `max_callee_nodes`.
pub(super) struct CostLookup<'a> {
    pub module: &'a str,
    generics: Generics<'a>,
    builtin: &'a dyn Fn(&str) -> bool,
    max_callee_nodes: usize,
    own: HashMap<String, CostCallee>,
    foreign: RefCell<HashMap<(String, String), Option<CostCallee>>>,
}

impl<'a> CostLookup<'a> {
    pub(super) fn new(
        module_name: &'a str,
        items: &[Item],
        ctx: &'a OptimizeContext<'a>,
        budget: InlineBudget,
    ) -> Self {
        let max_callee_nodes = budget.max_callee_nodes as usize;
        let own = collect_own_candidates(module_name, items, max_callee_nodes);
        Self {
            module: module_name,
            generics: ctx.generics,
            builtin: ctx.builtin,
            max_callee_nodes,
            own,
            foreign: RefCell::default(),
        }
    }

    pub(super) fn get(&self, module: &str, name: &str) -> Option<CostCallee> {
        if module == self.module {
            return self.own.get(name).cloned();
        }
        let key = (module.to_owned(), name.to_owned());
        if let Some(cached) = self.foreign.borrow().get(&key) {
            return cached.clone();
        }
        let found = (self.builtin)(module)
            .then(|| (self.generics)(module, name))
            .flatten()
            .and_then(|g| foreign_callee(module, name, g, self.max_callee_nodes));
        self.foreign.borrow_mut().insert(key, found.clone());
        found
    }
}

fn foreign_callee(
    module: &str,
    name: &str,
    generic: Generic,
    max_callee_nodes: usize,
) -> Option<CostCallee> {
    let Generic {
        type_params,
        dicts,
        body,
        ..
    } = generic;
    let ExprKind::Lambda { params, body } = body.kind else {
        return None;
    };
    if params.is_empty()
        || !params
            .iter()
            .all(|p| p.stage == Stage::Pure && inline::simple(&p.pat))
        || size(&body) > max_callee_nodes
        || !plain_for_cost(&body)
        || inline::calls(&body, module, name)
        || !dicts_cross_module_safe(&body, module)
    {
        return None;
    }
    Some(CostCallee {
        type_params,
        dicts,
        params,
        body: *body,
    })
}

fn collect_own_candidates(
    module_name: &str,
    items: &[Item],
    max_callee_nodes: usize,
) -> HashMap<String, CostCallee> {
    let sensitive: Vec<&str> = items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::Foreign(f) if inline::is_sensitive_foreign(f) => Some(f.name.as_str()),
            _ => None,
        })
        .collect();
    let edges = module_call_edges(module_name, items);
    items
        .iter()
        .filter_map(|item| {
            let ItemKind::Value {
                name,
                type_params,
                dicts,
                body,
                ..
            } = &item.kind
            else {
                return None;
            };
            let ExprKind::Lambda { params, body } = &body.kind else {
                return None;
            };
            let ok = !params.is_empty()
                && params
                    .iter()
                    .all(|p| p.stage == Stage::Pure && inline::simple(&p.pat))
                && size(body) <= max_callee_nodes
                && plain_for_cost(body)
                && !reaches_self(name, &edges)
                && !sensitive
                    .iter()
                    .any(|s| inline::calls(body, module_name, s));
            ok.then(|| {
                (
                    name.clone(),
                    CostCallee {
                        type_params: type_params.clone(),
                        dicts: dicts.clone(),
                        params: params.clone(),
                        body: (**body).clone(),
                    },
                )
            })
        })
        .collect()
}

fn module_call_edges<'a>(module_name: &str, items: &'a [Item]) -> HashMap<&'a str, Vec<&'a str>> {
    let mut edges: HashMap<&'a str, Vec<&'a str>> = HashMap::new();
    for item in items {
        if let ItemKind::Value { name, body, .. } = &item.kind {
            let mut callees = Vec::new();
            collect_own_callees(body, module_name, &mut callees);
            edges.insert(name.as_str(), callees);
        }
    }
    edges
}

fn collect_own_callees<'a>(e: &'a Expr, module: &str, out: &mut Vec<&'a str>) {
    if let ExprKind::Global {
        module: m, name, ..
    } = &e.kind
        && m == module
        && !out.contains(&name.as_str())
    {
        out.push(name.as_str());
    }
    e.each_child(&mut |c| collect_own_callees(c, module, out));
}

fn reaches_self(start: &str, edges: &HashMap<&str, Vec<&str>>) -> bool {
    let mut visited = HashSet::new();
    let mut stack: Vec<&str> = edges.get(start).cloned().unwrap_or_default();
    while let Some(cur) = stack.pop() {
        if cur == start {
            return true;
        }
        if visited.insert(cur)
            && let Some(next) = edges.get(cur)
        {
            stack.extend(next.iter().copied());
        }
    }
    false
}

fn plain_for_cost(e: &Expr) -> bool {
    let here = !matches!(
        &e.kind,
        ExprKind::ControlLoop { .. }
            | ExprKind::LoopExit { .. }
            | ExprKind::Loop { .. }
            | ExprKind::Generate { .. }
            | ExprKind::Each { .. }
            | ExprKind::Yield(_)
            | ExprKind::Within(..)
            | ExprKind::ReadOwnerEvidence
            | ExprKind::WithOwnerEvidence(..)
            | ExprKind::Handle(_)
            | ExprKind::Task(_)
            | ExprKind::Await(_)
            | ExprKind::Abstract(..)
            | ExprKind::Lift(..)
            | ExprKind::Perform { .. }
            | ExprKind::Unwrap(_)
            | ExprKind::App {
                stage: Stage::Sync | Stage::Runtime,
                ..
            }
    );
    let mut children = true;
    e.each_child(&mut |c| children &= plain_for_cost(c));
    here && children
}

fn dicts_cross_module_safe(e: &Expr, owner_module: &str) -> bool {
    let mut ok = true;
    let mut check_dict = |d: &Dict| {
        d.each_global(&mut |is_instance, m, _| {
            if !is_instance && m == owner_module {
                ok = false;
            }
        });
    };
    match &e.kind {
        ExprKind::Method { dict, .. } => check_dict(dict),
        ExprKind::Dicts(_, dicts) => dicts.iter().for_each(&mut check_dict),
        _ => {}
    }
    e.each_child(&mut |c| ok &= dicts_cross_module_safe(c, owner_module));
    ok
}
