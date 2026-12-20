//! Narrow keys for value expressions whose imported values are named in the
//! source. Other forms can consume an entire module (e.g. packing a module
//! against a signature) and continue to compare its complete interface.

use std::collections::HashSet;

use crate::iface::{Export, support};

use super::{Decl, Element, Interface, ItemKind, K, Loaded, Node, types};

/// All identifiers that can name a value, including names brought into scope
/// and re-exported. A new or unclassified syntax form keeps the wider key.
pub(super) fn value_names<'a>(loaded: &Loaded, text: &'a str) -> Option<HashSet<&'a str>> {
    if loaded.syntax.imports.is_empty()
        || loaded.expansion.is_some()
        || loaded.virtual_of.is_some()
        || loaded.scope_of.is_some()
        || (loaded.syntax.imports.iter().chain(&loaded.syntax.implicit)).any(|import| {
            import
                .exposing
                .iter()
                .any(|item| item.kind == ItemKind::All)
        })
    {
        return None;
    }
    let mut names = HashSet::new();
    collect(&loaded.parse.tree, text, &mut names).then_some(names)
}

fn collect<'a>(node: &Node, text: &'a str, names: &mut HashSet<&'a str>) -> bool {
    if !matches!(
        node.kind,
        K::SourceFile
            | K::ModuleHeader
            | K::Exposing
            | K::ExposeItem
            | K::ModulePath
            | K::ImportDecl
            | K::ImportGroup
            | K::ImportItem
            | K::Signature
            | K::LetDecl
            | K::Params
            | K::Block
            | K::VarPat
            | K::Literal
            | K::NameExpr
            | K::Path
            | K::AppExpr
            | K::BinExpr
            | K::PrefixExpr
            | K::ParenExpr
            | K::TupleExpr
            | K::UnitExpr
            | K::IfExpr
            | K::FunExpr
            | K::ListExpr
            | K::NameType
            | K::AppType
            | K::ArrowType
            | K::TupleType
            | K::UnitType
            | K::ParenType
    ) {
        return false;
    }
    for child in &node.children {
        match child {
            Element::Node(child) if !collect(child, text, names) => return false,
            Element::Token(token) if token.kind == K::Ident => {
                names.insert(token.text(text));
            }
            _ => {}
        }
    }
    true
}

/// Return a narrower comparator only if it can omit a value scheme. Export
/// names remain observable even for a missing lookup (spelling suggestions).
/// Keep non-Prelude types: their module owners can be extra support reads.
pub(super) fn project(interface: &Interface, names: &HashSet<&str>) -> Option<Interface> {
    let omitted = |export: &Export| {
        export.decl == Decl::Let
            && export.entity.module == interface.module
            && !names.contains(export.entity.name.as_str())
            && export.scheme.as_ref().is_some_and(|scheme| {
                support::scheme_dependencies(scheme)
                    .iter()
                    .all(|e| e.module == types::lang::prelude())
            })
    };
    if !interface.exports.iter().any(omitted) {
        return None;
    }
    let mut projection = interface.clone();
    for export in &mut projection.exports {
        if omitted(export) {
            // Preserve whether this value was successfully typed. The unit
            // placeholder exists only in the comparator, never in the checker.
            export.scheme = Some(types::Type::Tuple(Vec::new()));
        }
    }
    Some(projection)
}
