//! The errors for a module nothing provides: one of an official package the
//! importer does not declare, one of a declared package named without an
//! import, or one that exists nowhere.

use std::path::Path;

use super::{Loader, Root};
use crate::diagnostics::suggest::closest;
use crate::diagnostics::{Diagnostic, Edit, codes};
use crate::implicit_packages::moved_to;
use crate::project::module_path;
use crate::resolve::import_edit;
use crate::source::{FileId, Span};
use crate::types;

impl Loader<'_> {
    pub(super) fn unknown_module(&self, importer: usize, name: &str, span: Span) -> Diagnostic {
        if let Some(undeclared) = self.undeclared_package(importer, name, span) {
            return undeclared;
        }
        #[cfg(feature = "native-project")]
        {
            let missing = self.packages.missing();
            if !missing.is_empty() {
                let list = missing
                    .iter()
                    .map(|m| format!("`{m}`"))
                    .collect::<Vec<_>>()
                    .join(", ");
                return Diagnostic::error(
                    codes::P009,
                    format!("cannot find module `{name}`; declared dependencies are not installed: {list}"),
                    span,
                )
                .with_fix(|| ("install them with `flick install`", Vec::new()));
            }
        }
        Diagnostic::error(codes::R003, format!("unknown module `{name}`"), span)
            .did_you_mean(span, || {
                // shortcut: local modules nothing has loaded yet are not candidates
                let known = self
                    .by_name
                    .keys()
                    .chain(self.from_packages.keys())
                    .map(String::as_str);
                let builtin = self.builtins().iter().map(|i| i.module.as_str());
                closest(name, known.chain(builtin)).map(str::to_owned)
            })
            .with_fix(|| {
                let local = module_path(name);
                (
                    format!(
                        "a local module goes in `{}`; if it comes from a dependency package, add it with `flick add <package>`",
                        self.project.map_or(local.clone(), |p| Path::new(&p.config.source_dir).join(&local)).display()
                    ),
                    Vec::new(),
                )
            })
    }

    /// `R021` for `module`, a module of an official package, built in or
    /// moved there from the compiler, that the importer's manifest does not
    /// declare. Its safe fix declares the release of this compiler in the
    /// project's manifest.
    fn undeclared_package(&self, importer: usize, module: &str, span: Span) -> Option<Diagnostic> {
        let package = types::implicit_package_of(module).or_else(|| moved_to(module))?;
        if self.declares(importer, package) {
            return None;
        }
        let diagnostic = Diagnostic::error(
            codes::R021,
            format!("module `{module}` belongs to the package `{package}`, which is not declared"),
            span,
        );
        let version = crate::VERSION;
        Some(match self.project.filter(|_| !self.is_package(importer)) {
            Some(project) => {
                let text = &self.sources.get(project.config_file).text;
                let edit = dependency_edit(text, project.config_file, package, version);
                diagnostic.with_safe_fix(|| {
                    (
                        format!(
                            "add `{package} = \"{version}\"` to `[dependencies]` of `flick.toml`"
                        ),
                        vec![edit],
                    )
                })
            }
            None => diagnostic.with_fix(|| {
                (
                    format!(
                        "declare `{package} = \"{version}\"` in `[dependencies]` of the manifest"
                    ),
                    Vec::new(),
                )
            }),
        })
    }

    /// Whether the manifest of the importer's package declares `package`: the
    /// project's for its own modules, a source package's own for its.
    fn declares(&self, importer: usize, package: &str) -> bool {
        match &self.modules[importer].root {
            Root::Package(owner) => {
                #[cfg(feature = "native-project")]
                return (self.packages.declared_by(owner))
                    .is_some_and(|declared| declared.iter().any(|d| d == package));
                #[cfg(not(feature = "native-project"))]
                {
                    let _ = (owner, package);
                    false
                }
            }
            _ => self
                .project
                .is_some_and(|p| p.config.dependencies.iter().any(|d| d.name == package)),
        }
    }

    fn is_package(&self, importer: usize) -> bool {
        matches!(self.modules[importer].root, Root::Package(_))
    }

    /// The diagnostics of checking module `i`, with each `T001` for a
    /// qualifier no module provides made precise: `R021` for a module of an
    /// undeclared official package, `R022` for a module of a declared package
    /// the module does not import, with a fix that imports it.
    pub(super) fn packaged_qualifiers(&self, i: usize, diagnostics: &mut [Diagnostic]) {
        for diagnostic in diagnostics.iter_mut().filter(|d| d.code == codes::T001) {
            let (Some(qualifier), Some(span)) = (
                types::unknown_module_named(&diagnostic.message),
                diagnostic.span,
            ) else {
                continue;
            };
            let qualifier = qualifier.to_owned();
            if let Some(undeclared) = self.undeclared_package(i, &qualifier, span) {
                *diagnostic = undeclared;
            } else if let Some(package) = self.package_providing(i, &qualifier) {
                let module = &self.modules[i];
                let edit = import_edit(&module.parse.tree, module.file, &qualifier);
                *diagnostic = Diagnostic::error(
                    codes::R022,
                    format!("module `{qualifier}` of the package `{package}` is not imported"),
                    span,
                )
                .with_safe_fix(|| (format!("add `import {qualifier}`"), vec![edit]));
            }
        }
    }

    /// The package the importer declares, or is, whose source directory has
    /// the module `module`; a built-in module needs no import.
    #[cfg_attr(not(feature = "native-project"), allow(clippy::unused_self))]
    fn package_providing(&self, importer: usize, module: &str) -> Option<String> {
        #[cfg(feature = "native-project")]
        {
            if super::imports::built_in(module) {
                return None;
            }
            let file = module_path(module);
            let own = match &self.modules[importer].root {
                Root::Package(owner) => Some(owner.as_str()),
                _ => None,
            };
            (self.packages.libraries())
                .filter(|(name, _, _)| own == Some(*name) || self.declares(importer, name))
                .find(|(_, dir, _)| self.host.read(&dir.join(&file)).is_ok())
                .map(|(name, _, _)| name.to_owned())
        }
        #[cfg(not(feature = "native-project"))]
        {
            let _ = (importer, module);
            None
        }
    }
}

/// The edit that declares `package = "version"` in the manifest `text`: a
/// line under `[dependencies]`, or the table at the end when there is none.
fn dependency_edit(text: &str, file: FileId, package: &str, version: &str) -> Edit {
    let entry = format!("{package} = \"{version}\"");
    let mut offset = 0;
    for line in text.split_inclusive('\n') {
        offset += line.len();
        if line.trim() == "[dependencies]" {
            let at = offset - line.len() + line.trim_end_matches(['\r', '\n']).len();
            return insertion(file, at, format!("\n{entry}"));
        }
    }
    let gap = if text.is_empty() || text.ends_with('\n') {
        ""
    } else {
        "\n"
    };
    let blank = if text.is_empty() { "" } else { "\n" };
    insertion(
        file,
        text.len(),
        format!("{gap}{blank}[dependencies]\n{entry}\n"),
    )
}

fn insertion(file: FileId, at: usize, replacement: String) -> Edit {
    let at = u32::try_from(at).expect("a manifest under 4 GiB");
    Edit {
        span: Span::new(file, at, at),
        replacement,
    }
}

#[cfg(test)]
mod tests {
    use std::slice;

    use super::dependency_edit;
    use crate::diagnostics::apply_fixes;
    use crate::source::FileId;

    fn declared(text: &str) -> String {
        let edit = dependency_edit(text, FileId::default(), "std", "0.3.0");
        apply_fixes(text, vec![slice::from_ref(&edit)])
    }

    #[test]
    fn the_manifest_fix_adds_the_entry_under_the_table_or_the_table() {
        assert_eq!(
            declared("schema-version = 1\n\n[dependencies]\ngeo = { path = \"g\" }\n"),
            "schema-version = 1\n\n[dependencies]\nstd = \"0.3.0\"\ngeo = { path = \"g\" }\n"
        );
        assert_eq!(
            declared("schema-version = 1\n\n[project]\nkind = \"lib\"\n"),
            "schema-version = 1\n\n[project]\nkind = \"lib\"\n\n[dependencies]\nstd = \"0.3.0\"\n"
        );
        assert_eq!(
            declared("schema-version = 1"),
            "schema-version = 1\n\n[dependencies]\nstd = \"0.3.0\"\n"
        );
    }
}
