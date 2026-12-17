//! What the definitions of the loaded project modules and the committed
//! session phrases use. The edges come from the lowered IR, where the
//! checker has already resolved every name, so a local or a shadowed
//! declaration of the same spelling is never taken for a definition.

use std::collections::{BTreeMap, BTreeSet};

use super::inspect::phrase_number_of;
use super::{Phrase, Session};
use flick_ir::Dict;

use crate::ir::{Expr, ExprKind, Item, ItemKind};
use crate::source::Span;

/// How a definition names another top-level one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Via {
    /// A value it names.
    Name,
    /// An instance the checker chose for a class constraint.
    Instance,
    /// A named dictionary of a static module argument.
    Dictionary,
}

/// Calls `f` with each top-level definition `item` refers to, those of its
/// own module included, as module and name: the values its bodies name and
/// the instances and dictionaries their evidence stands on.
pub fn each_reference(item: &Item, f: &mut impl FnMut(Via, &str, &str)) {
    item.each_body(&mut |body| walk(body, f));
}

fn walk(expr: &Expr, f: &mut impl FnMut(Via, &str, &str)) {
    match &expr.kind {
        ExprKind::Global { module, name, .. } => f(Via::Name, module, name),
        ExprKind::Method { dict, .. } => evidence(dict, f),
        ExprKind::Dicts(_, dicts) => dicts.iter().for_each(|dict| evidence(dict, f)),
        _ => {}
    }
    expr.each_child(&mut |child| walk(child, f));
}

fn evidence(dict: &Dict, f: &mut impl FnMut(Via, &str, &str)) {
    dict.each_global(&mut |instance, module, name| {
        let via = if instance {
            Via::Instance
        } else {
            Via::Dictionary
        };
        f(via, module, name);
    });
}

/// The names `item` defines: a value's, the binders of a destructuring,
/// an instance's or a foreign function's.
#[must_use]
pub fn item_names(item: &Item) -> Vec<String> {
    match &item.kind {
        ItemKind::Value { name, .. } => vec![name.clone()],
        ItemKind::Destructure { pattern, .. } => {
            let mut names = Vec::new();
            pattern.binders(&mut names);
            names.into_iter().map(str::to_owned).collect()
        }
        ItemKind::Instance { info, .. } => vec![info.name.clone()],
        ItemKind::Foreign(foreign) => vec![foreign.name.clone()],
        ItemKind::Constructor(_) | ItemKind::Service { .. } => Vec::new(),
    }
}

/// A definition or a committed phrase.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Node {
    /// A top-level definition by module and name; an instance by its name.
    Def(String, String),
    /// A committed session phrase by its number, as `<repl:N>` shows it.
    Phrase(usize),
}

/// What makes a project definition's own dependencies incomplete.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Kind {
    Value,
    /// It takes evidence for its class constraints from each caller.
    Constrained,
    Instance,
    /// Implemented outside Flick.
    Foreign,
}

/// The direct edges between every definition of the loaded modules and
/// every committed phrase.
#[derive(Default)]
pub(super) struct Graph {
    /// What each definition and phrase uses directly.
    pub(super) uses: BTreeMap<Node, BTreeSet<Node>>,
    /// Each project definition's kind and where it is.
    pub(super) defs: BTreeMap<(String, String), (Kind, Span)>,
    /// The instances among the definitions named, the project's or not.
    pub(super) instances: BTreeSet<(String, String)>,
    /// The loaded modules with source, which were searched: the project's
    /// own and those of packages its compilation took in.
    pub(super) project_modules: BTreeSet<String>,
    pub(super) package_modules: BTreeSet<String>,
    /// The loaded modules attached from a running process without source.
    pub(super) attached: Vec<String>,
    pub(super) phrases: usize,
}

impl Session {
    /// The dependency graph of the accepted revision and the committed
    /// phrases. A phrase is one unit: each name it defines uses what the
    /// whole phrase uses.
    pub(super) fn dependency_graph(&self) -> Graph {
        let mut graph = Graph::default();
        for (module, state) in &self.loaded_modules {
            if state.attached {
                graph.attached.push(module.clone());
                continue;
            }
            match state.package {
                Some(_) => graph.package_modules.insert(module.clone()),
                None => graph.project_modules.insert(module.clone()),
            };
            for item in &state.ir.items {
                let kind = match &item.kind {
                    ItemKind::Instance { .. } => Kind::Instance,
                    ItemKind::Foreign(_) => Kind::Foreign,
                    ItemKind::Value { dicts, .. } if !dicts.is_empty() => Kind::Constrained,
                    _ => Kind::Value,
                };
                let mut used = BTreeSet::new();
                each_reference(item, &mut |via, module, name| {
                    if via == Via::Instance {
                        graph.instances.insert((module.to_owned(), name.to_owned()));
                    }
                    used.insert(Node::Def(module.to_owned(), name.to_owned()));
                });
                for name in item_names(item) {
                    if kind == Kind::Instance {
                        graph.instances.insert((module.clone(), name.clone()));
                    }
                    graph
                        .defs
                        .insert((module.clone(), name.clone()), (kind, item.span));
                    graph
                        .uses
                        .insert(Node::Def(module.clone(), name), used.clone());
                }
            }
        }
        for (index, phrase) in self.phrases.iter().enumerate() {
            let used: BTreeSet<Node> = (phrase.deps.iter().chain(&phrase.evidence))
                .map(|(module, name)| Node::Def(module.clone(), name.clone()))
                .collect();
            for (module, name) in &phrase.evidence {
                graph.instances.insert((module.clone(), name.clone()));
            }
            let defined = phrase
                .names
                .iter()
                .filter(|e| e.entity.module == phrase.module);
            for export in defined {
                let node = Node::Def(phrase.module.clone(), export.entity.name.clone());
                graph.uses.insert(node, used.clone());
            }
            graph
                .uses
                .insert(Node::Phrase(number_of(index, phrase)), used);
            graph.phrases += 1;
        }
        graph
    }
}

/// The number `<repl:N>` shows for the phrase at `index`.
pub(super) fn number_of(index: usize, phrase: &Phrase) -> usize {
    phrase_number_of(&phrase.module).unwrap_or(index + 1)
}
