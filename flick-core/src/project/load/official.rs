//! Which official packages the modules of a run see: a module sees the
//! built-in modules of those its package's manifest declares, with the ones
//! they use. And what only a trusted provider declares.

use std::path::Path;
use std::sync::Arc;

use super::{Loader, Root, Shared};
use crate::diagnostics::{Diagnostic, codes};
use crate::iface::Interface;
use crate::implicit_packages::{STD, is_implicit_package, is_official_package};
use crate::project::module_name;
use crate::source::{FileId, Span};
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::literal;
use crate::types;

impl Loader<'_> {
    /// The official packages whose built-in modules the modules of `root`
    /// see: the host's selection; else those their manifest declares, with
    /// the ones those use, a package seeing itself. A package whose manifest
    /// the run does not read, one its backend reports, sees what the project
    /// sees. Outside a project, a module sees only `std` (and its prelude).
    pub(super) fn packages_of(&self, root: &Root) -> Vec<&'static str> {
        if let Some(selected) = self.host.packages() {
            return selected.to_vec();
        }
        #[cfg(feature = "native-project")]
        if let Root::Package(name) = root
            && let Some(declared) = self.packages.declared_by(name)
        {
            let declared = declared.iter().map(String::as_str);
            return types::with_uses([name.as_str()].into_iter().chain(declared));
        }
        #[cfg(not(feature = "native-project"))]
        let _ = root;
        let Some(project) = self.project else {
            return types::with_uses([STD]);
        };
        let own = (project.config.package.as_ref()).map(|p| p.name.as_str());
        let declared = project.config.dependencies.iter().map(|d| d.name.as_str());
        types::with_uses(own.into_iter().chain(declared))
    }

    /// Whether module `importer` sees the built-in module `module`: a core
    /// one always, one of an official package when it sees that package.
    pub(super) fn sees(&self, importer: usize, module: &str) -> bool {
        types::implicit_package_of(module).is_none()
            || types::sees_module(
                Some(&self.packages_of(&self.modules[importer].root)),
                module,
            )
    }

    /// Whether the file `path` of the project is a module of its own package
    /// that the run builds in: an official package is its own root too, and
    /// its built-in modules were checked in, not loaded as the project's.
    pub(super) fn built_in_own(&self, path: &Path) -> bool {
        let Some(project) = self.project else {
            return false;
        };
        let own = project.config.package.as_ref().map(|p| p.name.as_str());
        (path.strip_prefix(project.source_root()).ok())
            .and_then(module_name)
            .is_some_and(|module| own.is_some() && types::implicit_package_of(&module) == own)
    }

    /// Takes the built-in module `name`, `builtin`, into the run, with the
    /// modules it exposes as `module M`, whose qualifiers its importers write.
    pub(super) fn add_built_in(&mut self, name: &str, builtin: &'static Interface) {
        (self.from_packages).insert(name.to_owned(), Shared::BuiltIn(builtin));
        for exposed in &builtin.qualifiers {
            if let Some(module) = self.builtins().iter().find(|i| i.module == *exposed) {
                (self.from_packages.entry(exposed.clone())).or_insert(Shared::BuiltIn(module));
            }
        }
    }

    /// Records in the syntax of module `i` the official packages it sees,
    /// which its checker reads.
    pub(super) fn select_packages(&mut self, i: usize) {
        if self.modules[i].syntax.packages.is_none() {
            let packages = self.packages_of(&self.modules[i].root);
            Arc::make_mut(&mut self.modules[i].syntax).packages = Some(packages);
        }
    }

    /// What module `i` of a source package that is no trusted provider may
    /// not declare: a `flick:` binding, which reaches the compiler's runtime,
    /// beside the `@lang` its check already rejects. For an official package
    /// of an untrusted source, the error says why it is one.
    pub(super) fn provider_rules(&self, i: usize, diagnostics: &mut Vec<Diagnostic>) {
        let Root::Package(package) = &self.modules[i].root else {
            return;
        };
        let official = is_official_package(package);
        if is_implicit_package(package) && types::is_built_in_package(package) {
            return;
        }
        #[cfg(feature = "native-project")]
        if self.packages.is_trusted(package) {
            return;
        }
        if self.host.virtual_package_trusted(package) {
            return;
        }
        let module = &self.modules[i];
        let text = &self.sources.get(module.file).text;
        let mut bindings = Vec::new();
        runtime_bindings(&module.parse.tree, text, module.file, &mut bindings);
        diagnostics.extend(bindings.into_iter().map(|at| {
            Diagnostic::error(
                codes::R016,
                "a `flick:` binding reaches the compiler's runtime, from a trusted provider only",
                at,
            )
        }));
        if official {
            let why = format!(
                ": this `{package}` is read from a source the compiler does not trust, \
                 neither an official release nor `FLICK_STD_PATH` nor the checkout it is built from"
            );
            for diagnostic in diagnostics.iter_mut().filter(|d| d.code == codes::R016) {
                if !diagnostic.message.ends_with(&why) {
                    diagnostic.message.push_str(&why);
                }
            }
        }
    }
}

/// The places of the `from "flick:…"` sources under `node`.
fn runtime_bindings(node: &Node, text: &str, file: FileId, out: &mut Vec<Span>) {
    for child in node.nodes() {
        if child.kind == K::ForeignSource {
            let runtime = !child.child_tokens().any(|t| t.kind == K::Ident)
                && (child.child_tokens().find(|t| t.kind == K::String))
                    .is_some_and(|t| literal::string_value(t.text(text)).starts_with("flick:"));
            if runtime {
                let (start, end) = child.range();
                out.push(Span::new(file, start, end));
            }
        } else {
            runtime_bindings(child, text, file, out);
        }
    }
}
