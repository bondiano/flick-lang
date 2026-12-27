//! Modules as qualifiers through a re-exporter: a module whose header
//! exposes `module M` gives each of its importers the qualifier `M`, naming
//! the same module an `import M` would.

use std::collections::BTreeMap;

use super::Scope;
use crate::diagnostics::{Diagnostic, codes};
use crate::resolve::Interface;
use crate::resolve::syntax::Import;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::written;

/// The modules the interfaces of `imports` expose as `module M`, by path:
/// the interface of each and the imports that bring it.
pub(super) fn reexported<'a>(
    imports: &[(&'a Import, Option<Interface>)],
    imported: &dyn Fn(&str) -> Option<Interface>,
) -> BTreeMap<String, (Option<Interface>, Vec<&'a Import>)> {
    let mut out: BTreeMap<String, (Option<Interface>, Vec<&Import>)> = BTreeMap::new();
    for (import, interface) in imports {
        for path in interface.iter().flat_map(|i| &i.qualifiers) {
            (out.entry(written(path).into_owned()))
                .or_insert_with(|| (imported(path), Vec::new()))
                .1
                .push(*import);
        }
    }
    out
}

/// The import of the least module, then the earliest: one that does not
/// depend on the order of the imports.
fn first<'i>(imports: impl Iterator<Item = &'i Import>) -> Option<&'i Import> {
    imports.min_by(|a, b| (&a.module, a.span.start).cmp(&(&b.module, b.span.start)))
}

impl Scope<'_> {
    /// Whether an import of the module itself uses the qualifier `qualifier`.
    fn binds(&self, qualifier: &str) -> bool {
        (self.imports.iter()).any(|(import, _)| import.qualifier() == qualifier)
    }

    /// The interface of the module `qualifier` names: the module's own
    /// import under it, else the module an import exposes as `module M`.
    pub(super) fn qualified(&self, qualifier: &str) -> Option<&Interface> {
        if self.binds(qualifier) {
            return (self.imports.iter())
                .filter(|(import, _)| import.qualifier() == qualifier)
                .find_map(|(_, interface)| interface.as_ref());
        }
        self.reexported.get(qualifier)?.0.as_ref()
    }

    /// Whether `qualifiers` use a module the import with `interface`
    /// exposes as `module M`, when no import of the module itself takes `M`.
    pub(in crate::resolve) fn reexport_used(
        &self,
        interface: &Interface,
        qualifiers: &dyn Fn(&str) -> bool,
    ) -> bool {
        (interface.qualifiers.iter())
            .map(|path| written(path))
            .any(|path| qualifiers(&path) && !self.binds(&path))
    }

    /// An import under the qualifier of a module another import exposes,
    /// when it names a different module.
    pub(super) fn check_module_qualifiers(&self, diagnostics: &mut Vec<Diagnostic>) {
        for (path, (_, via)) in &self.reexported {
            let own = (self.imports.iter().map(|(import, _)| *import))
                .filter(|import| import.qualifier() == path && *written(&import.module) != **path);
            let (Some(own), Some(by)) = (first(own), first(via.iter().copied())) else {
                continue;
            };
            diagnostics.push(
                Diagnostic::error(
                    codes::R010,
                    format!(
                        "qualifier `{path}` is ambiguous: it names both `{}` and `{path}`, which `{}` exposes",
                        own.module, by.module
                    ),
                    own.span,
                )
                .with_related(by.span, "exposes the module here")
                .with_fix(|| ("give this import another name with `as`", Vec::new())),
            );
        }
    }

    /// The paths of the header's `module M` items that name an imported
    /// module; R011 for the others.
    pub(super) fn exported_modules(&self, diagnostics: &mut Vec<Diagnostic>) -> Vec<String> {
        let header = self.module.syntax.header.as_ref();
        let mut out: Vec<String> = Vec::new();
        for (path, span) in header.into_iter().flat_map(|h| &h.modules) {
            let imports = || self.imports.iter().map(|(import, _)| *import);
            let plain = imports().any(|i| i.module == *path && i.plain());
            if plain || self.reexported.contains_key(&*written(path)) {
                if !out.contains(path) {
                    out.push(path.clone());
                }
                continue;
            }
            let (message, fix) = if let Some(imported) =
                imports().find(|i| i.module == *path && i.alias.is_some())
            {
                let alias = imported.alias.as_deref().unwrap_or("");
                if in_import_group(self.module.tree, imported.span) {
                    (
                        format!(
                            "cannot export module `{path}`: grouped imports bind the short qualifier `{alias}`, and importers reach a module by its path"
                        ),
                        format!("import it directly: `import {path}`"),
                    )
                } else {
                    (
                        format!(
                            "cannot export module `{path}`: it is imported as `{alias}`, and importers reach a module by its path"
                        ),
                        format!("import it without `as`: `import {path}`"),
                    )
                }
            } else if let Some(aliased) = imports().find(|i| i.alias.as_ref() == Some(path)) {
                let module = &aliased.module;
                (
                    format!(
                        "cannot export module `{path}`: it is an alias of `{module}`, and importers reach a module by its path"
                    ),
                    format!("import `{module}` without `as` and export `module {module}`"),
                )
            } else {
                (
                    format!("cannot export module `{path}`: it is not imported"),
                    format!("add `import {path}`"),
                )
            };
            diagnostics.push(
                Diagnostic::error(codes::R011, message, *span).with_fix(|| (fix, Vec::new())),
            );
        }
        out
    }
}

fn in_import_group(tree: &Node, span: Span) -> bool {
    tree.nodes().any(|decl| {
        decl.kind == K::ImportDecl
            && decl.range().0 <= span.start
            && span.end <= decl.range().1
            && decl.nodes().any(|n| n.kind == K::ImportGroup)
    })
}
