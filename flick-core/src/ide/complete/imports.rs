//! Positions inside an import use module paths or the selected module's
//! exports. Neither position can take a call snippet or an auto-import.

use std::collections::{BTreeMap, HashSet};

use super::{Completion, CompletionKind, Ide, completion, exposure, item, tree, visible};
use crate::iface::Interface;
use crate::project::Analyzed;
use crate::source::FileId;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;

impl Ide<'_> {
    pub(super) fn import_completions(
        &self,
        file: FileId,
        offset: u32,
        dotted: bool,
    ) -> Option<Vec<Completion>> {
        let m = self.module(file)?;
        let text = self.text(file);
        // An unfinished import may end at the keyword, '(' or ',' before
        // the cursor. A trailing dot is outside ModulePath too, but the
        // completion offset already points at the dot.
        let before = &text[..offset as usize];
        let anchor = u32::try_from(before.trim_end_matches([' ', '\t']).len()).ok()?;
        let path = tree::path_to(&m.tree, anchor);
        let ancestor = |kind| path.iter().rev().copied().find(|n| n.kind == kind);
        let decl = ancestor(K::ImportDecl)?;
        if let Some(list) = ancestor(K::Exposing) {
            // Inside Type(..) the only legal member selector is `..`.
            if let Some(entry) = ancestor(K::ExposeItem)
                && entry
                    .child_tokens()
                    .any(|t| t.kind == K::LParen && t.end <= offset)
            {
                return Some(Vec::new());
            }
            let interface = m
                .import_entries(decl, text)
                .into_iter()
                .find(|entry| entry.exposing.is_some_and(|n| n.range() == list.range()))
                .and_then(|entry| self.import_interface(&entry.module, m));
            return Some(
                interface.map_or_else(Vec::new, |i| exposing_items(i, list, text, offset)),
            );
        }

        let owner = ancestor(K::ImportItem).unwrap_or(decl);
        if owner
            .child_tokens()
            .any(|t| t.kind == K::AsKw && t.end <= offset)
        {
            return Some(Vec::new());
        }
        let mut prefix = String::new();
        if ancestor(K::ImportGroup).is_some() {
            let base = decl.nodes().find(|n| n.kind == K::ModulePath)?;
            prefix.extend(base.text(text).split_whitespace());
            prefix.push('.');
        } else if ancestor(K::ModulePath).is_none()
            && !decl
                .child_tokens()
                .any(|t| t.kind == K::ImportKw && t.end == anchor && anchor < offset)
        {
            return None;
        }
        if dotted {
            let module = ancestor(K::ModulePath)?;
            prefix.push_str(&before[module.range().0 as usize..]);
            prefix.push('.');
        }
        Some(self.module_paths(m, text, &prefix, offset))
    }

    fn module_paths(&self, m: &Analyzed, text: &str, prefix: &str, offset: u32) -> Vec<Completion> {
        let imported: HashSet<_> = m
            .tree
            .nodes()
            .filter(|n| n.kind == K::ImportDecl)
            .flat_map(|decl| m.import_entries(decl, text))
            .filter(|e| !(e.path.range().0 <= offset && offset <= e.path.range().1))
            .map(|e| e.module)
            .collect();
        let mut out = Vec::new();
        for (interface, _) in self.importable_modules(m, !prefix.is_empty()) {
            if imported.contains(&interface.module) {
                continue;
            }
            let path = self.import_path(&interface.module);
            if let Some(suffix) = path.strip_prefix(prefix) {
                out.push(item(suffix, CompletionKind::Module, Some(path.to_string())));
            }
        }
        out.sort_by(|a, b| a.label.cmp(&b.label));
        out
    }
}

fn exposing_items(interface: &Interface, list: &Node, text: &str, offset: u32) -> Vec<Completion> {
    if !list
        .child_tokens()
        .any(|t| t.kind == K::LParen && t.end <= offset)
        || list
            .child_tokens()
            .any(|t| t.kind == K::RParen && t.end <= offset)
    {
        return Vec::new();
    }
    let others = list
        .nodes()
        .filter(|n| !(n.range().0 <= offset && offset <= n.range().1));
    let listed = exposure(others, text);
    let mut names = BTreeMap::new();
    for export in visible(interface).filter(|e| !listed(e)) {
        let c = completion(export);
        // A bare upper-case name resolves to the type first.
        if c.kind == CompletionKind::Type || !names.contains_key(&c.label) {
            names.insert(c.label.clone(), c);
        }
    }
    names.into_values().collect()
}
