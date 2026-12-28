//! The modules a source names: by the path of an import, a qualifier or an
//! alias, and the path an import of a module writes.

use std::borrow::Cow;

use super::{Ide, Symbol, tree};
use crate::project::Analyzed;
use crate::syntax::cst::Token;
use crate::syntax::kind::SyntaxKind as K;
use crate::types;

impl Ide<'_> {
    /// How an import names the module `id`: with its package where the
    /// project has a module of the same path.
    pub(crate) fn import_path<'m>(&self, id: &'m str) -> Cow<'m, str> {
        if self.analysis.by_id(&types::own_id(id)).is_some() {
            return types::reference(id);
        }
        types::written(id)
    }

    pub(super) fn module_at(&self, m: &Analyzed, offset: u32) -> Option<(Symbol, (u32, u32))> {
        let text = self.text(m.file);
        let path = tree::path_to(&m.tree, offset);
        for &node in path.iter().rev() {
            if !node
                .child_tokens()
                .any(|t| t.kind == K::Con && t.start <= offset && offset <= t.end)
            {
                continue;
            }
            if !matches!(
                node.kind,
                K::NameExpr
                    | K::NameType
                    | K::ConPat
                    | K::ModulePath
                    | K::ImportDecl
                    | K::ImportItem
            ) {
                continue;
            }
            let mut names: Vec<_> = node
                .child_tokens()
                .filter(|t| matches!(t.kind, K::Con | K::Ident))
                .collect();
            if matches!(node.kind, K::NameExpr | K::NameType | K::ConPat) {
                names.pop();
            }
            if !names.iter().any(|t| t.start <= offset && offset <= t.end) {
                continue;
            }
            let module = if node.kind == K::ImportDecl {
                match (m.import_entries(node, text).into_iter()).find(|e| e.item.is_none()) {
                    Some(entry) => entry.module,
                    None => (node.nodes().find(|n| n.kind == K::ModulePath)?.text(text))
                        .split_whitespace()
                        .collect(),
                }
            } else if node.kind == K::ImportItem {
                let decl = path.iter().rev().find(|n| n.kind == K::ImportDecl)?;
                m.import_entries(decl, text)
                    .into_iter()
                    .find(|e| e.item.is_some_and(|i| i.range() == node.range()))?
                    .module
            } else {
                let qualifier = names
                    .iter()
                    .map(|t| t.text(text))
                    .collect::<Vec<_>>()
                    .join(".");
                if node.kind == K::ModulePath {
                    if let Some(decl) = path.iter().rev().find(|n| n.kind == K::ImportDecl) {
                        m.import_entries(decl, text)
                            .into_iter()
                            .find(|e| e.path.range() == node.range())
                            .map_or(qualifier, |e| e.module)
                    } else if types::written(&m.name) == qualifier {
                        m.name.clone()
                    } else {
                        qualifier
                    }
                } else {
                    self.unalias(m, qualifier)
                }
            };
            if self.interface(&module).is_some() {
                return Some((
                    Symbol::Module(module),
                    (names.first()?.start, names.last()?.end),
                ));
            }
            // `Api.Users.api` on `Api`: the qualifier up to the cursor, when
            // the whole one is no module
            let upto = names
                .iter()
                .position(|t| offset <= t.end)
                .map_or(names.len(), |i| i + 1);
            if upto < names.len()
                && let Some(module) = self.qualifier_module(m, &names[..upto])
            {
                return Some((
                    Symbol::Module(module),
                    (names.first()?.start, names[upto - 1].end),
                ));
            }
        }
        None
    }

    /// The module the qualifier `names` stands for, by an import's alias or
    /// as written, if the analysis knows it.
    fn qualifier_module(&self, m: &Analyzed, names: &[Token]) -> Option<String> {
        let text = self.text(m.file);
        let qualifier = names
            .iter()
            .map(|t| t.text(text))
            .collect::<Vec<_>>()
            .join(".");
        let module = self.unalias(m, qualifier);
        self.interface(&module).is_some().then_some(module)
    }

    /// The module `qualifier` stands for in `m`: the one an import names
    /// with this alias, or `qualifier` as written.
    pub(super) fn unalias(&self, m: &Analyzed, qualifier: String) -> String {
        let text = self.text(m.file);
        m.tree
            .nodes()
            .filter(|n| n.kind == K::ImportDecl)
            .flat_map(|n| m.import_entries(n, text))
            .find(|e| e.alias.as_deref() == Some(qualifier.as_str()))
            .map_or(qualifier, |e| e.module)
    }
}
