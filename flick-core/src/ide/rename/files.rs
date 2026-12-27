//! Renaming a file changes its module path and the qualifiers bound by imports.
//! Explicit aliases remain stable. Only edit source belonging to this project;
//! the server asks each dependent project about its own files separately.

#[cfg(test)]
mod tests;

use std::collections::HashSet;

use super::Ide;
use crate::diagnostics::Edit;
use crate::project::Analyzed;
use crate::resolve::ImportEntry;
use crate::source::{FileId, Span};
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;

impl Ide<'_> {
    /// Edits before the client moves a file. Decline a conflicting rename
    /// instead of returning just the edits that were unambiguous.
    pub fn module_rename_edits(&self, moves: &[(&str, &str)]) -> Option<Vec<Edit>> {
        if moves.iter().any(|&(_, new)| self.interface(new).is_some()) {
            return None;
        }
        let mut edits = Vec::new();
        for m in &self.analysis.modules {
            if m.inline || m.package.is_some() {
                continue;
            }
            let mut claimed = HashSet::new();
            for &(old, new) in moves {
                let mut rename = Rename {
                    claimed: &mut claimed,
                    id: self.analysis.module(old).map_or(old, |m| m.name.as_str()),
                    old,
                    new,
                    file: m.file,
                    text: self.text(m.file),
                    edits: &mut edits,
                };
                if m.name == rename.id
                    && let Some(path) = m
                        .tree
                        .nodes()
                        .find(|n| matches!(n.kind, K::ModuleHeader | K::ModuleApplyDecl))
                        .and_then(|n| n.nodes().find(|p| p.kind == K::ModulePath))
                {
                    if rename.source(path) != old {
                        return None;
                    }
                    rename.replace(path.range(), new);
                }
                rename.scope(self, m, &m.tree)?;
            }
        }
        Some(edits)
    }
}

struct Rename<'a> {
    /// The id of the module at the path `old`.
    id: &'a str,
    old: &'a str,
    new: &'a str,
    file: FileId,
    text: &'a str,
    edits: &'a mut Vec<Edit>,
    claimed: &'a mut HashSet<((u32, u32), String)>,
}

impl<'a> Rename<'a> {
    fn source(&self, node: &Node) -> &str {
        let (start, end) = node.range();
        &self.text[start as usize..end as usize]
    }

    fn replace(&mut self, (start, end): (u32, u32), replacement: &str) {
        self.edits.push(Edit {
            span: Span::new(self.file, start, end),
            replacement: replacement.to_owned(),
        });
    }

    fn scope(&mut self, ide: &Ide<'_>, m: &Analyzed, scope: &Node) -> Option<()> {
        let mut bindings = Vec::new();
        let text = self.text;
        for entry in scope
            .nodes()
            .filter(|n| n.kind == K::ImportDecl)
            .flat_map(|n| m.import_entries(n, text))
        {
            if entry.module == self.id {
                self.import(&entry)?;
                if entry.item.is_some() && entry.explicit_alias.is_none() {
                    bindings.push((self.old.rsplit('.').next()?, self.new.rsplit('.').next()?));
                }
            }
        }
        // The resolver also imports paths used by module applications and
        // signatures, even when there is no corresponding import declaration.
        let syntax = m.syntax_of(scope, text);
        let imports = &syntax.imports;
        let mut visible = HashSet::new();
        for entry in imports {
            visible.insert(entry.qualifier());
            if entry.module == self.id && entry.qualifier() == self.old {
                bindings.push((self.old, self.new));
            }
            if let Some(interface) = ide.interface(&entry.module) {
                for qualifier in &interface.qualifiers {
                    visible.insert(qualifier.as_str());
                    if qualifier == self.old {
                        bindings.push((self.old, self.new));
                    }
                }
            }
        }
        bindings.retain(|(old, new)| old != new);
        bindings.sort_unstable();
        bindings.dedup();
        for &(old, new) in &bindings {
            // Different paths in a batch can introduce the same short name
            // in a grouped import even when each move is safe by itself.
            if !self.claimed.insert((scope.range(), new.to_owned()))
                || visible.contains(new)
                || imports
                    .iter()
                    .any(|entry| entry.qualifier() == old && entry.module != self.id)
                || scope.nodes().any(|n| {
                    n.kind == K::InlineModuleDecl
                        && n.nodes()
                            .any(|p| p.kind == K::ModulePath && self.source(p) == new)
                })
            {
                return None;
            }
        }
        for node in scope.nodes() {
            if node.kind == K::InlineModuleDecl {
                for body in node.nodes().filter(|n| n.kind == K::Members) {
                    self.scope(ide, m, body)?;
                }
            } else if node.kind != K::ImportDecl && !bindings.is_empty() {
                self.references(node, &bindings, &visible, &mut Vec::new())?;
            }
        }
        Some(())
    }

    fn import(&mut self, entry: &ImportEntry<'_>) -> Option<()> {
        if entry.item.is_none() {
            self.replace(entry.path.range(), self.new);
            return Some(());
        }
        let prefix = self.source(entry.prefix);
        if let Some(suffix) = self
            .new
            .strip_prefix(prefix)
            .and_then(|s| s.strip_prefix('.'))
        {
            self.replace(entry.path.range(), suffix);
            return Some(());
        }
        // Moving out of a group needs a separate import. Keep sibling
        // entries in their group, with their original aliases and exposing.
        let replacement = self.new.rsplit('.').next()?;
        let alias = if entry.explicit_alias.is_none() && replacement != self.new {
            format!(" as {replacement}")
        } else {
            String::new()
        };
        let (start, end) = entry.owner().range();
        let tail = &self.text[entry.path.range().1 as usize..end as usize];
        let plain = format!("import {}{alias}{tail}", self.new);
        let decl = entry.decl.range();
        let group = entry.decl.nodes().find(|n| n.kind == K::ImportGroup)?;
        if group.nodes().filter(|n| n.kind == K::ImportItem).count() == 1 {
            let text = self.source(entry.decl);
            if text.contains("//") || text.contains("/*") {
                return None;
            }
            self.replace(decl, &plain);
            return Some(());
        }
        let before = self.text[..start as usize].trim_end();
        let after = self.text[end as usize..].trim_start();
        let remove = if let Some(rest) = after.strip_prefix(',') {
            (
                start,
                u32::try_from(self.text.len() - rest.trim_start().len()).ok()?,
            )
        } else {
            (u32::try_from(before.strip_suffix(',')?.len()).ok()?, end)
        };
        let indent = self.text[..decl.0 as usize].rsplit('\n').next()?;
        if !indent.trim().is_empty() {
            return None;
        }
        let newline = if self.text.contains("\r\n") {
            "\r\n"
        } else {
            "\n"
        };
        self.replace((decl.0, decl.0), &format!("{plain}{newline}{indent}"));
        self.replace(remove, "");
        Some(())
    }

    fn references(
        &mut self,
        node: &Node,
        bindings: &[(&str, &str)],
        visible: &HashSet<&str>,
        locals: &mut Vec<&'a str>,
    ) -> Option<()> {
        if node.kind == K::UnpackExpr {
            let mut children = node.nodes();
            self.references(children.next()?, bindings, visible, locals)?;
            let binder = node.child_tokens().find(|t| t.kind == K::Con)?;
            locals.push(binder.text(self.text));
            for body in children {
                self.references(body, bindings, visible, locals)?;
            }
            locals.pop();
            return Some(());
        }
        if matches!(
            node.kind,
            K::NameExpr | K::NameType | K::ConPat | K::ModulePath
        ) {
            let (start, _) = node.range();
            let text = self.source(node);
            for &(old, new) in bindings {
                let Some(tail) = text.strip_prefix(old) else {
                    continue;
                };
                if !(tail.starts_with('.') || tail.is_empty() && node.kind == K::ModulePath) {
                    continue;
                }
                // A longer qualifier can name a different imported module.
                if locals.contains(&old)
                    || visible.iter().any(|&qualifier| {
                        qualifier.len() > old.len()
                            && text
                                .strip_prefix(qualifier)
                                .is_some_and(|s| s.starts_with('.') || s.is_empty())
                    })
                {
                    continue;
                }
                if locals.contains(&new) {
                    return None;
                }
                self.replace((start, start + u32::try_from(old.len()).ok()?), new);
                break;
            }
        }
        for child in node.nodes() {
            // A header names its own file, and the left side of a
            // refinement names a member of its signature.
            if child.kind == K::ModulePath
                && matches!(
                    node.kind,
                    K::ModuleHeader | K::ModuleApplyDecl | K::ModuleTypeEquality
                )
            {
                continue;
            }
            self.references(child, bindings, visible, locals)?;
        }
        Some(())
    }
}
