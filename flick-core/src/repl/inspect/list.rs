//! Namespaces and visible symbols for native REPL inspection.

use std::collections::{BTreeSet, HashSet};
use std::fmt::Write as _;

use crate::iface::{Export, Interface};
use crate::repl::Session;
use crate::repl::let_bang::is_internal_binding;
use crate::repl::render::Space;
use crate::sort::sort_dyn;
use crate::types::{builtins, written};

impl Session {
    /// Lists visible names and namespaces, module exports, or names matching a prefix.
    #[must_use]
    pub fn list_scope(&self, query: &str) -> String {
        let query = query.trim().trim_end_matches('.');
        if query == "Repl" {
            return self.format_session_browse();
        }

        let modules = self.list_module_paths();
        let (namespace, prefix) = if modules.contains(query) {
            (query, "")
        } else {
            query
                .rsplit_once('.')
                .filter(|(parent, _)| modules.contains(*parent))
                .unwrap_or(("", query))
        };
        let resolved = self.resolve_module_name(namespace);
        let iface = (!namespace.is_empty())
            .then(|| self.find_module_interface(&resolved))
            .flatten();
        let mut exports = match iface {
            Some(iface) => iface.exports.iter().collect(),
            None if namespace.is_empty() => self.visible_scope_exports(),
            None => Vec::new(),
        };
        exports
            .retain(|e| e.entity.name.starts_with(prefix) && !is_internal_binding(&e.entity.name));
        sort_dyn(&mut exports, &mut |a, b| a.entity.name.cmp(&b.entity.name));

        let children = child_namespaces(&modules, namespace, prefix);
        if exports.is_empty() && children.is_empty() {
            return format!("(no names matching `{query}`)");
        }
        let mut output = match iface {
            Some(iface) => self.format_grouped_exports(&iface.module, &exports),
            None if namespace.is_empty() => self.format_grouped_exports("Repl", &exports),
            None => format!("namespace {namespace}"),
        };
        if !children.is_empty() {
            output.push_str("\n\nNamespaces:");
            for name in children {
                let _ = write!(output, "\n  {name}.");
                let resolved = self.resolve_module_name(name);
                let path = self.import_path(&resolved);
                if name != path && name != resolved {
                    let _ = write!(output, "  (alias for {path})");
                }
            }
        }
        written(&output).into_owned()
    }

    fn visible_scope_exports(&self) -> Vec<&Export> {
        let mut exports = Vec::new();
        let mut occupied = HashSet::new();
        for ((space, name), (_, module)) in &self.scope.names {
            occupied.insert((space_key(*space), name.as_str()));
            if let Some(iface) = self.find_module_interface(module) {
                exports.extend(
                    iface.exports.iter().filter(|e| {
                        e.entity.name == *name && Space::of(e.entity.namespace) == *space
                    }),
                );
            }
        }
        for export in self.project_open_exports() {
            occupied.insert(export_key(export));
            exports.push(export);
        }
        if let Some(prelude) = self.find_module_interface("Prelude") {
            exports.extend(
                prelude
                    .exports
                    .iter()
                    .filter(|e| !occupied.contains(&export_key(e))),
            );
        }
        exports
    }

    pub(in crate::repl) fn list_module_paths(&self) -> BTreeSet<String> {
        let mut paths = BTreeSet::new();
        let modules = builtins()
            .iter()
            .chain(self.extra_interfaces.iter().map(|(iface, _)| iface));
        for iface in
            modules.filter(|i| !i.private || self.active_module.as_deref() == Some(&i.module))
        {
            insert_module_paths(&mut paths, &self.import_path(&iface.module), iface);
        }
        for (module, alias) in &self.scope.modules {
            if let Some(iface) = self.find_module_interface(module) {
                insert_module_paths(&mut paths, &self.import_path(module), iface);
                if let Some(alias) = alias {
                    insert_module_paths(&mut paths, alias, iface);
                }
            }
        }
        paths
    }
}

fn space_key(space: Space) -> u8 {
    match space {
        Space::Value => 0,
        Space::Con => 1,
        Space::Module => 2,
    }
}

fn export_key(export: &Export) -> (u8, &str) {
    (
        space_key(Space::of(export.entity.namespace)),
        &export.entity.name,
    )
}

fn insert_module_paths(paths: &mut BTreeSet<String>, path: &str, iface: &Interface) {
    paths.insert(path.to_owned());
    for (i, _) in path.match_indices('.') {
        paths.insert(path[..i].to_owned());
    }
    for (name, child) in &iface.modules {
        if !child.private {
            insert_module_paths(paths, &format!("{path}.{name}"), child);
        }
    }
}

fn child_namespaces<'a>(
    modules: &'a BTreeSet<String>,
    namespace: &str,
    prefix: &str,
) -> Vec<&'a str> {
    let parent = (!namespace.is_empty()).then(|| format!("{namespace}."));
    modules
        .iter()
        .filter_map(|path| {
            let child = match &parent {
                Some(parent) => path.strip_prefix(parent)?,
                None => path.as_str(),
            };
            (child.starts_with(prefix) && !child.contains('.')).then_some(path.as_str())
        })
        .collect()
}
