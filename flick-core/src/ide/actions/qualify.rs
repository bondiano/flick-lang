//! "Qualify" an imported name at every use, or "unqualify" `M.name` and
//! import it by name.

use super::super::{Ide, Symbol, tree};
use super::{Action, edit, lexical, to_u32};
use crate::iface::{Entity, Interface, Namespace};
use crate::project::Analyzed;
use crate::resolve::{
    Import, Item, ItemKind, declarations, import_entries, item_removal, module_syntax,
};
use crate::source::FileId;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::lang;

impl Ide<'_> {
    pub(super) fn qualify(&self, file: FileId, offset: u32) -> Option<Action> {
        let m = self.module(file)?;
        let text = self.text(file);
        let (Symbol::Entity(entity), (start, _)) = self.symbol_at(file, offset)? else {
            return None;
        };
        if entity.namespace == Namespace::Type && entity.module == m.name {
            return None;
        }
        let syntax = module_syntax(&m.tree, text, file);
        let qualified = start > 0 && text.as_bytes()[start as usize - 1] == b'.';
        // the import that brings the entity
        let brings = |import: &&Import| {
            self.interface(&import.module).is_some_and(|i| {
                i.find(entity.namespace, &entity.name)
                    .is_some_and(|e| e.entity == entity)
            })
        };
        let import = syntax.imports.iter().filter(brings).find(|i| {
            qualified
                || i.exposing
                    .iter()
                    .any(|it| it.name == entity.name && it.kind != ItemKind::All)
        })?;
        let uses: Vec<(u32, u32)> = self
            .references(&Symbol::Entity(entity.clone()))
            .into_iter()
            .filter(|(f, _)| *f == file)
            .map(|(_, r)| r)
            .filter(|r| !in_import(&m.tree, r.0))
            .collect();
        let q = format!("{}.", import.qualifier());
        let prefixed = |s: u32| has_exact_qualifier(text, s, &q);
        if qualified {
            self.unqualify(file, import, &entity, start, &uses, &q)
        } else {
            let mut edits: Vec<_> = uses
                .iter()
                .filter(|(s, _)| !prefixed(*s) && !text[..*s as usize].ends_with('.'))
                .map(|&(s, e)| edit(file, s, e, format!("{q}{}", entity.name)))
                .collect();
            let item = import.exposing.iter().find(|it| it.name == entity.name)?;
            let (s, e) = item_removal(text, import, item.span);
            edits.push(edit(file, s, e, ""));
            Some(Action {
                title: format!("qualify `{}` as `{q}{}`", entity.name, entity.name),
                kind: "refactor.rewrite",
                edits,
            })
        }
    }

    /// `Q.name` everywhere becomes `name`, imported by name from `import`.
    fn unqualify(
        &self,
        file: FileId,
        import: &Import,
        entity: &Entity,
        cursor_start: u32,
        uses: &[(u32, u32)],
        q: &str,
    ) -> Option<Action> {
        let m = self.module(file)?;
        let text = self.text(file);
        let name = entity.name.as_str();
        let rewritten: Vec<(u32, u32)> = uses
            .iter()
            .copied()
            .filter(|&(s, _)| has_exact_qualifier(text, s, q))
            .collect();
        if rewritten.is_empty() || !rewritten.iter().any(|&(s, _)| s == cursor_start) {
            return None;
        }
        let interface = self.interface(&import.module)?;
        let already_exposed = import_exposes_entity(import, interface, entity);
        if !can_unqualify(self, m, import, entity, &rewritten, already_exposed) {
            return None;
        }
        let mut edits: Vec<_> = rewritten
            .iter()
            .map(|&(s, e)| edit(file, s - to_u32(q.len()), e, name))
            .collect();
        let title = if already_exposed {
            format!("drop the `{q}` qualifier")
        } else {
            let owner_end = m
                .tree
                .nodes()
                .filter(|n| n.kind == K::ImportDecl)
                .flat_map(|n| import_entries(n, text))
                .find(|e| e.path.range() == (import.span.start, import.span.end))?
                .owner()
                .range()
                .1;
            edits.push(match import.exposing.last() {
                Some(last) => {
                    let close = text[last.span.end as usize..].find(')')?;
                    let at = last.span.end + to_u32(close);
                    edit(file, at, at, format!(", {name}"))
                }
                None => edit(file, owner_end, owner_end, format!(" exposing ({name})")),
            });
            format!("import `{name}` and drop the `{q}` qualifier")
        };
        Some(Action {
            title,
            kind: "refactor.rewrite",
            edits,
        })
    }
}

fn in_import(root: &Node, offset: u32) -> bool {
    tree::path_to(root, offset)
        .iter()
        .any(|n| matches!(n.kind, K::ImportDecl | K::ModuleHeader))
}

/// Whether `start` is immediately preceded by the exact module qualifier `q`
/// (not a longer path like `Other.Q.name`).
fn has_exact_qualifier(text: &str, start: u32, q: &str) -> bool {
    let prefix = &text[..start as usize];
    let Some(rest) = prefix.strip_suffix(q) else {
        return false;
    };
    !rest
        .as_bytes()
        .last()
        .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_' || *b == b'.')
}

/// Whether `import` already exposes `entity` unqualified according to the
/// resolver's `exposing` rules.
fn import_exposes_entity(import: &Import, interface: &Interface, entity: &Entity) -> bool {
    import.exposing.iter().any(|item| match item.kind {
        ItemKind::All => interface
            .find(entity.namespace, &entity.name)
            .is_some_and(|e| e.entity == *entity),
        _ => item_explicitly_exposes_entity(item, interface, entity),
    })
}

fn item_explicitly_exposes_entity(item: &Item, interface: &Interface, entity: &Entity) -> bool {
    match item.kind {
        ItemKind::All => false,
        ItemKind::Value => entity.namespace == Namespace::Value && item.name == entity.name,
        ItemKind::Con => {
            item.name == entity.name
                && (entity.namespace == Namespace::Type
                    || (entity.namespace == Namespace::Constructor
                        && interface.find(Namespace::Type, &item.name).is_none()))
        }
        ItemKind::ConAll => {
            (entity.namespace == Namespace::Type && item.name == entity.name)
                || interface.members(&item.name).any(|e| e.entity == *entity)
        }
    }
}

/// Whether dropping the qualifier on `rewritten` uses of `entity` (and adding
/// `entity.name` to `import`'s `exposing` list when `!already_exposed`) leaves
/// every rewritten use and every existing unqualified use bound to the same
/// target without introducing ambiguity or shadowing errors.
fn can_unqualify(
    ide: &Ide<'_>,
    m: &Analyzed,
    import: &Import,
    entity: &Entity,
    rewritten: &[(u32, u32)],
    already_exposed: bool,
) -> bool {
    let Some(interface) = ide.interface(&import.module) else {
        return false;
    };
    if !already_exposed
        && entity.namespace == Namespace::Constructor
        && interface.find(Namespace::Type, &entity.name).is_some()
    {
        return false;
    }
    let open_only = already_exposed
        && !import
            .exposing
            .iter()
            .any(|item| item_explicitly_exposes_entity(item, interface, entity));
    if module_level_conflict(ide, m, entity, open_only) {
        return false;
    }
    let text = ide.text(m.file);
    for &(use_start, _) in rewritten {
        let owner = ide.method_module(m.file, use_start).unwrap_or(m);
        if owner.name != m.name && module_level_conflict(ide, owner, entity, open_only) {
            return false;
        }
        if entity.namespace == Namespace::Value
            && lexical::value_binding_at(owner, use_start, &entity.name, text).is_some()
        {
            return false;
        }
        if lexical::open_shadows(
            ide,
            owner,
            use_start,
            None,
            entity.namespace,
            &entity.name,
            Some(entity),
        ) {
            return false;
        }
    }
    true
}

fn module_level_conflict(ide: &Ide<'_>, m: &Analyzed, entity: &Entity, open_only: bool) -> bool {
    let text = ide.text(m.file);
    if declarations(&m.tree, text, m.file)
        .into_iter()
        .chain(m.expansion.iter().flat_map(|e| e.declarations()))
        .any(|d| d.namespace == entity.namespace && d.name == entity.name)
    {
        return true;
    }
    let syntax = module_syntax(&m.tree, text, m.file);
    let mut open_conflict = false;
    for other in &syntax.imports {
        let Some(other_iface) = ide.interface(&other.module) else {
            if other
                .exposing
                .iter()
                .any(|it| it.kind != ItemKind::All && it.name == entity.name)
            {
                return true;
            }
            if other.exposing.iter().any(|it| it.kind == ItemKind::All) {
                open_conflict = true;
            }
            continue;
        };
        if import_explicitly_exposes_other(other, other_iface, entity) {
            return true;
        }
        if other.exposing.iter().any(|it| it.kind == ItemKind::All)
            && other_iface
                .find(entity.namespace, &entity.name)
                .is_some_and(|e| e.entity != *entity)
        {
            open_conflict = true;
        }
    }
    // the names below the written imports: those of the imports the module
    // does not write, then the language prelude's
    let below = (m.implicit.iter().map(String::as_str)).chain([lang::prelude()]);
    if below.filter_map(|module| ide.interface(module)).any(|i| {
        i.find(entity.namespace, &entity.name)
            .is_some_and(|e| e.entity != *entity)
    }) {
        open_conflict = true;
    }
    if open_conflict && (open_only || has_unqualified_use_of_other(ide, m, entity)) {
        return true;
    }
    for parent in ide.analysis.modules.iter().filter(|p| {
        p.file == m.file
            && m.name.starts_with(&format!("{}.", p.name))
            && p.tree.range().0 <= m.tree.range().0
            && m.tree.range().1 <= p.tree.range().1
    }) {
        let parent_text = ide.text(parent.file);
        if declarations(&parent.tree, parent_text, parent.file)
            .into_iter()
            .chain(parent.expansion.iter().flat_map(|e| e.declarations()))
            .any(|d| {
                d.namespace == entity.namespace
                    && d.name == entity.name
                    && d.span.start < m.tree.range().0
            })
        {
            return true;
        }
        let parent_syntax = module_syntax(&parent.tree, parent_text, parent.file);
        for other in &parent_syntax.imports {
            let Some(iface) = ide.interface(&other.module) else {
                if other
                    .exposing
                    .iter()
                    .any(|it| it.kind == ItemKind::All || it.name == entity.name)
                {
                    return true;
                }
                continue;
            };
            if import_explicitly_exposes_other(other, iface, entity)
                || (other.exposing.iter().any(|it| it.kind == ItemKind::All)
                    && iface
                        .find(entity.namespace, &entity.name)
                        .is_some_and(|e| e.entity != *entity)
                    && (open_only || has_unqualified_use_of_other(ide, m, entity)))
            {
                return true;
            }
        }
    }
    false
}

/// Whether `m` already contains an unqualified reference to `entity.name` in
/// `entity.namespace` that resolves to a different non-local target and would
/// be hijacked by adding `exposing (<name>)`.
fn has_unqualified_use_of_other(ide: &Ide<'_>, m: &Analyzed, entity: &Entity) -> bool {
    fn walk(ide: &Ide<'_>, m: &Analyzed, node: &Node, text: &str, entity: &Entity) -> bool {
        if matches!(node.kind, K::ImportDecl | K::ModuleHeader) {
            return false;
        }
        let matching_token = if node.has_token(K::Dot) {
            None
        } else {
            match (entity.namespace, node.kind) {
                (Namespace::Value, K::NameExpr) => node
                    .child_tokens()
                    .find(|t| t.kind == K::Ident && t.text(text) == entity.name)
                    .filter(|_| {
                        lexical::value_binding_at(m, node.range().0, &entity.name, text).is_none()
                    }),
                (Namespace::Constructor, K::NameExpr | K::ConPat)
                | (Namespace::Type, K::NameType) => node
                    .child_tokens()
                    .find(|t| t.kind == K::Con && t.text(text) == entity.name),
                _ => None,
            }
        };
        if let Some(tok) = matching_token {
            let same = matches!(
                ide.symbol_at(m.file, tok.start),
                Some((Symbol::Entity(e), _)) if e == *entity
            );
            if !same {
                return true;
            }
        }
        node.nodes().any(|child| walk(ide, m, child, text, entity))
    }
    walk(ide, m, &m.tree, ide.text(m.file), entity)
}

fn import_explicitly_exposes_other(
    import: &Import,
    interface: &Interface,
    entity: &Entity,
) -> bool {
    import.exposing.iter().any(|item| match item.kind {
        ItemKind::All => false,
        ItemKind::Value => {
            entity.namespace == Namespace::Value
                && item.name == entity.name
                && interface
                    .find(Namespace::Value, &item.name)
                    .is_none_or(|e| e.entity != *entity)
        }
        ItemKind::Con => {
            item.name == entity.name
                && ((entity.namespace == Namespace::Type
                    && interface
                        .find(Namespace::Type, &item.name)
                        .is_some_and(|e| e.entity != *entity))
                    || (entity.namespace == Namespace::Constructor
                        && interface.find(Namespace::Type, &item.name).is_none()
                        && interface
                            .find(Namespace::Constructor, &item.name)
                            .is_some_and(|e| e.entity != *entity)))
        }
        ItemKind::ConAll => {
            (entity.namespace == Namespace::Type
                && item.name == entity.name
                && interface
                    .find(Namespace::Type, &item.name)
                    .is_some_and(|e| e.entity != *entity))
                || interface.members(&item.name).any(|e| {
                    e.entity.namespace == entity.namespace
                        && e.entity.name == entity.name
                        && e.entity != *entity
                })
        }
    })
}
