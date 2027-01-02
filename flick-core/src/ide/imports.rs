//! Visible import candidates and the edits shared by type completion and
//! the quick fixes for an unknown type or class.

use std::collections::HashSet;

use super::enrich::sees;
use super::{Action, Ide, tree};
use crate::diagnostics::{Edit, codes};
use crate::iface::{Decl, Export, Interface, Namespace};
use crate::project::Analyzed;
use crate::resolve::{ImportEntry, import_line_edit};
use crate::source::{FileId, Span};
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::{builtins, implicit_package_of};

pub(super) struct TypeImport<'a> {
    pub module: &'a str,
    pub export: &'a Export,
    pub edit: Edit,
}

fn import_target(owner: &Analyzed, from: &Analyzed) -> bool {
    !owner.inline && owner.name != from.name && (from.test || !owner.test)
}

impl Ide<'_> {
    /// Apply the same visibility rules to a path and to its exposing list.
    pub(super) fn import_interface(&self, module: &str, from: &Analyzed) -> Option<&Interface> {
        if let Some(owner) = self.analysis.by_id(module) {
            if !import_target(owner, from) {
                return None;
            }
        } else if !sees(from, module) {
            return None;
        }
        self.completion_interface(module, from)
    }

    /// Project modules and public built-ins. Only explicit import paths
    /// include built-in submodules beyond the facades. Core modules can be
    /// qualified without an import, but exposing a name still needs one.
    pub(super) fn importable_modules(
        &self,
        m: &Analyzed,
        submodules: bool,
    ) -> impl Iterator<Item = (&Interface, bool)> {
        let project = self
            .analysis
            .modules
            .iter()
            .filter(|x| import_target(x, m))
            .map(|x| (x.name.as_str(), true));
        let builtin = builtins()
            .iter()
            .filter(move |i| {
                (submodules || !i.module.contains('.'))
                    && !matches!(i.module.as_str(), "Prelude" | "Instances")
                    && sees(m, &i.module)
            })
            .map(|i| (i.module.as_str(), implicit_package_of(&i.module).is_some()));
        let mut seen = HashSet::new();
        project
            .chain(builtin)
            .filter_map(move |(name, needs_import)| {
                if name == m.name || !seen.insert(name) {
                    return None;
                }
                Some((self.completion_interface(name, m)?, needs_import))
            })
    }

    pub(super) fn missing_type_actions(&self, file: FileId, offset: u32) -> Vec<Action> {
        let Some(m) = self.module(file) else {
            return Vec::new();
        };
        let path = tree::path_to(&m.tree, offset);
        let Some(node) = path
            .last()
            .filter(|n| n.kind == K::NameType && !n.has_token(K::Dot))
        else {
            return Vec::new();
        };
        let Some(token) = tree::name_token_at(node, offset) else {
            return Vec::new();
        };
        let target = Span::new(file, token.start, token.end);
        if !self
            .analysis
            .diagnostics
            .iter()
            .any(|d| d.code == codes::T001 && d.span == Some(target))
        {
            return Vec::new();
        }
        if token.kind == K::Ident {
            return self
                .add_type_parameters(&path, target)
                .into_iter()
                .collect();
        }
        let name = token.text(self.text(file));
        // Even when a qualifier collision prevents a safe import edit,
        // a matching public type should not be shadowed by a new one.
        let mut known = false;
        let imports = self.type_imports(m, &path, |candidate| {
            let exact = candidate == name;
            known |= exact;
            exact
        });
        if !known && !class_head(&path) {
            return self.define_type(file, &path, name).into_iter().collect();
        }
        imports
            .into_iter()
            .map(|i| Action {
                title: format!("import `{name}` from `{}`", self.import_path(i.module)),
                kind: "quickfix",
                edits: vec![i.edit],
            })
            .collect()
    }

    pub(super) fn type_imports(
        &self,
        m: &Analyzed,
        path: &[&Node],
        mut matches: impl FnMut(&str) -> bool,
    ) -> Vec<TypeImport<'_>> {
        let text = self.text(m.file);
        let imports: Vec<_> = m
            .tree
            .nodes()
            .filter(|n| n.kind == K::ImportDecl)
            .flat_map(|n| m.import_entries(n, text))
            .collect();
        let class = class_head(path);
        let mut out = Vec::new();
        for (interface, _) in self.importable_modules(m, false) {
            let module = &interface.module;
            for export in &interface.exports {
                let name = &export.entity.name;
                if export.entity.namespace != Namespace::Type
                    || (export.decl == Decl::Class) != class
                    || name.contains('$')
                    || !matches(name)
                {
                    continue;
                }
                let edit = if let Some(entry) = imports.iter().find(|i| i.module == *module) {
                    let Some(edit) = expose(entry, m.file, text, name) else {
                        continue;
                    };
                    edit
                } else {
                    if imports.iter().any(|i| i.qualifier() == module) {
                        continue;
                    }
                    import_line_edit(
                        &m.tree,
                        m.file,
                        &format!("import {} exposing ({name})", self.import_path(module)),
                    )
                };
                out.push(TypeImport {
                    module,
                    export,
                    edit,
                });
            }
        }
        out
    }
}

/// In `C (T a) => T a` only `C` names a class.
fn class_head(path: &[&Node]) -> bool {
    for pair in path.windows(2).rev() {
        let parent = pair[0];
        let first = || {
            parent
                .nodes()
                .next()
                .is_some_and(|n| n.range() == pair[1].range())
        };
        match parent.kind {
            K::Context => return true,
            K::InstanceDecl => return pair[1].kind != K::Members,
            K::ConstrainedType => return first(),
            K::AppType if !first() => return false,
            _ => {}
        }
    }
    false
}

/// Edit the item itself in a grouped import, preserving its alias and any
/// trailing comma in an existing list.
fn expose(entry: &ImportEntry<'_>, file: FileId, text: &str, name: &str) -> Option<Edit> {
    let (at, replacement) = if let Some(list) = entry.exposing {
        if list.nodes().any(|item| {
            item.has_token(K::DotDot) && !item.has_token(K::Con)
                || tree::name_of(item, K::Con, text) == Some(name)
        }) {
            return None;
        }
        match list.nodes().last() {
            Some(last) => (last.range().1, format!(", {name}")),
            None => (
                list.child_tokens().find(|t| t.kind == K::LParen)?.end,
                name.to_owned(),
            ),
        }
    } else {
        (entry.owner().range().1, format!(" exposing ({name})"))
    };
    Some(Edit {
        span: Span::new(file, at, at),
        replacement,
    })
}
