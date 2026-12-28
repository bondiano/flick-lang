//! Infer recursive bindings before checking any body. Only syntactic functions
//! can participate. Evaluation cycles through values are checked separately.

use std::collections::{HashMap, HashSet};

use super::super::env::{Env, Found};
use super::super::{Checker, Range, let_parts};
use crate::iface::Namespace;
use crate::resolve::{free_values, specializations};
use crate::scc::components;
use crate::source::FileId;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;

#[derive(Default)]
pub(crate) struct FunctionGroups {
    pub(crate) members: HashMap<Range, usize>,
    #[cfg(feature = "ide")]
    pub(crate) redundant: HashMap<Range, bool>,
}

fn exports(env: &Env, module: &str, name: &str) -> bool {
    matches!(env.qualified_module(module), Some((_, Some(i))) if i.find(Namespace::Value, name).is_some())
}

impl FunctionGroups {
    pub(crate) fn of(
        root: &Node,
        text: &str,
        file: FileId,
        generated: u32,
        env: Option<&Env>,
    ) -> Self {
        let mut decls = Vec::new();
        let mut explicit = Vec::new();
        for decl in root.nodes() {
            match decl.kind {
                K::LetDecl => decls.push(decl),
                K::RecGroup => {
                    let start = decls.len();
                    decls.extend(
                        decl.nodes()
                            .filter(|n| n.kind == K::Members)
                            .flat_map(Node::nodes)
                            .filter(|n| n.kind == K::LetDecl),
                    );
                    if start < decls.len() {
                        explicit.push((decl, start..decls.len()));
                    }
                }
                _ => {}
            }
        }
        // A specialization shares its spelling with the general function,
        // but only the general definition is visible to source expressions.
        let hidden: HashSet<_> = specializations::variants(root, text)
            .into_iter()
            .map(|variant| variant.decl.range())
            .collect();
        let mut names = HashMap::new();
        let mut functions = Vec::new();
        for (i, decl) in decls.iter().enumerate() {
            let parts = let_parts(decl, text);
            if !hidden.contains(&decl.range())
                && parts.is_function()
                && let Some(name) = parts.name
            {
                names.insert(name, i);
                functions.push(i);
            }
        }
        let mut edges = vec![vec![]; decls.len()];
        for &i in &functions {
            edges[i].extend(
                free_values(decls[i], text, file, generated, &|module, name| {
                    env.is_some_and(|e| exports(e, module, name))
                })
                .filter_map(|name| names.get(&name).copied()),
            );
        }
        let vertices: Vec<_> = (0..decls.len()).collect();
        let mut inferred = components(&edges, &vertices);
        let mut groups = Self::default();
        // An explicit group may intentionally check otherwise independent
        // declarations together. Preserve that boundary, merging cycles across
        // it, and only unwrap groups the graph already puts together.
        let mut constrained = false;
        if !explicit.is_empty() {
            let mut natural = vec![None; decls.len()];
            for component in &inferred {
                if component.len() > 1 || edges[component[0]].contains(&component[0]) {
                    for &i in component {
                        natural[i] = Some(component[0]);
                    }
                }
            }
            for (group, members) in explicit {
                #[cfg(not(feature = "ide"))]
                let _ = group;
                let first = members.start;
                if natural[first].is_some() && members.clone().all(|i| natural[i] == natural[first])
                {
                    #[cfg(feature = "ide")]
                    groups.redundant.insert(group.range(), true);
                } else {
                    constrained = true;
                    for i in members {
                        edges[first].push(i);
                        edges[i].push(first);
                    }
                }
            }
        }
        if constrained {
            inferred = components(&edges, &vertices);
        }
        for component in inferred {
            let first = component[0];
            let cyclic = component.len() > 1 || edges[first].contains(&first);
            for i in component {
                let decl = decls[i];
                let written = decl.has_token(K::RecKw);
                if cyclic || written {
                    groups.members.insert(decl.range(), first);
                }
                #[cfg(feature = "ide")]
                if written
                    && !hidden.contains(&decl.range())
                    && let_parts(decl, text).is_function()
                    && (cyclic || !decl.nodes().any(|n| n.kind == K::Contract))
                {
                    groups.redundant.insert(decl.range(), cyclic);
                }
            }
        }
        groups
    }
}

impl Checker<'_> {
    /// A sequential local can refer to an outer value of the same name.
    /// Only introduce a self binding if that name would otherwise be free.
    pub(in crate::types) fn local_recursion(
        &mut self,
        decl: &Node,
        name: &str,
        at: u32,
        written: bool,
    ) -> bool {
        let visible = self
            .cx
            .locals
            .iter()
            .any(|l| l.name == name && l.generated == (at >= self.generated))
            || self.opened_with(Namespace::Value, name).is_some()
            || !matches!(self.env.find(Namespace::Value, name), Found::Missing);
        let inferred = !visible
            && free_values(decl, self.text, self.file, self.generated, &|m, n| {
                exports(&self.env, m, n)
            })
            .any(|n| n == name);
        if inferred || written {
            self.typing.recursive_lets.insert(decl.range());
        }
        #[cfg(feature = "ide")]
        if written
            && !visible
            && (inferred
                || !free_values(decl, self.text, self.file, self.generated, &|_, _| false)
                    .any(|n| n == name))
        {
            self.typing.redundant_rec.insert(decl.range(), inferred);
        }
        inferred || written
    }
}

impl super::super::Typing {
    /// Test the lints that would apply after removing an unused marker.
    /// Always keep actual recursive functions out of the shortening pass.
    pub(in crate::types) fn stays_recursive(&self, range: Range) -> bool {
        #[cfg(feature = "ide")]
        if self.redundant_rec.get(&range) == Some(&false) {
            return false;
        }
        self.recursive_lets.contains(&range)
    }

    /// A lint suppressed by explicit recursion must not appear as a result
    /// of running only T149. Keep the marker and the original diagnostics.
    pub(in crate::types) fn keep_rec_for_lint(&mut self, range: Range) -> bool {
        let recursive = self.recursive_lets.contains(&range);
        #[cfg(feature = "ide")]
        if recursive {
            self.redundant_rec.remove(&range);
        }
        recursive
    }
}
