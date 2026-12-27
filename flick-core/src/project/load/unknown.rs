//! The errors for a module nothing provides: one of an official package the
//! importer does not declare, one of a declared package named without an
//! import, or one that exists nowhere.

use std::path::Path;

use super::{Loader, Root};
use crate::diagnostics::suggest::closest;
use crate::diagnostics::{Diagnostic, Edit, codes};
use crate::iface::Namespace;
use crate::implicit_packages::{moved_to, name_moved_to};
use crate::project::{PackageSelection, Project, module_path};
use crate::resolve::{import_edit, import_line_edit};
use crate::source::{FileId, SourceMap, Span};
use crate::syntax::cst::Node;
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
                if let Some((package, _)) = types::packaged(name) {
                    let why = format!("`{package}` before the path is the name of a declared package that has the module");
                    return (why, Vec::new());
                }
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

    /// `R021` for `module`, a module of an official package, built in, moved
    /// there from the compiler or of a package the run does not build in,
    /// that the importer's manifest does not declare. Its safe fix declares
    /// the release of this compiler in the project's manifest.
    fn undeclared_package(&self, importer: usize, module: &str, span: Span) -> Option<Diagnostic> {
        let (package, seen) = if let Some(package) = types::implicit_package_of(module) {
            (package, self.sees(importer, module))
        } else {
            let package = moved_to(module).or_else(|| types::absent_package_of(module))?;
            (package, self.declares(importer, package))
        };
        if seen {
            return None;
        }
        let message =
            format!("module `{module}` belongs to the package `{package}`, which is not declared");
        Some(self.undeclared(importer, package, message, span))
    }

    /// `R021` for `name`, which left the language's `Prelude` for an
    /// official package the importer's manifest does not declare.
    fn undeclared_name(&self, importer: usize, name: &str, span: Span) -> Option<Diagnostic> {
        let package = name_moved_to(name).filter(|p| !self.declares(importer, p))?;
        let message = format!("`{name}` belongs to the package `{package}`, which is not declared");
        Some(self.undeclared(importer, package, message, span))
    }

    /// `R021` saying `message` of something of `package`, with the fix that
    /// declares the release of this compiler in the project's manifest.
    pub(super) fn undeclared(
        &self,
        importer: usize,
        package: &str,
        message: String,
        span: Span,
    ) -> Diagnostic {
        if self.is_package(importer) {
            return Self::undeclared_in(None, package, message, span, self.sources);
        }
        self.undeclared_by_project(package, message, span)
    }

    /// [`Self::undeclared`] of something the project's own manifest or
    /// modules name.
    pub(super) fn undeclared_by_project(
        &self,
        package: &str,
        message: String,
        span: Span,
    ) -> Diagnostic {
        // a host that selects the packages has no manifest to add one to
        if self.host.packages().is_some() {
            let diagnostic = Diagnostic::error(codes::R021, message, span);
            let hint = match self.host.package_selection() {
                Some(PackageSelection::Picker) => format!("add `{package}` in the package picker"),
                Some(PackageSelection::CliRepl) | None => {
                    format!("start the REPL in a project whose `flick.toml` declares `{package}`")
                }
            };
            return diagnostic.with_fix(|| (hint, Vec::new()));
        }
        Self::undeclared_in(self.project, package, message, span, self.sources)
    }

    fn undeclared_in(
        project: Option<&Project>,
        package: &str,
        message: String,
        span: Span,
        sources: &SourceMap,
    ) -> Diagnostic {
        let diagnostic = Diagnostic::error(codes::R021, message, span);
        let version = crate::DEFAULT_STD_VERSION;
        match project {
            Some(project) => {
                let text = &sources.get(project.config_file).text;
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
        }
    }

    /// Whether the importer's graph includes `package`: the project's manifest
    /// for its own modules, a source package's own for its, or the host's
    /// selected packages outside a project (`std` by default).
    fn declares(&self, importer: usize, package: &str) -> bool {
        match &self.modules[importer].root {
            Root::Package(owner) => {
                if owner == package {
                    return true;
                }
                #[cfg(feature = "native-project")]
                if let Some(declared) = self.packages.declared_by(owner) {
                    return declared.iter().any(|d| d == package);
                }
                self.host
                    .virtual_package_sources()
                    .iter()
                    .any(|(name, _)| name == owner)
                    && (self
                        .packages_of(&self.modules[importer].root)
                        .contains(&package)
                        || self
                            .host
                            .virtual_package_sources()
                            .iter()
                            .any(|(name, _)| name == package))
            }
            _ => match self.project {
                Some(p) => {
                    p.config
                        .package
                        .as_ref()
                        .is_some_and(|pkg| pkg.name == package)
                        || p.config.dependencies.iter().any(|d| d.name == package)
                }
                None => {
                    self.packages_of(&self.modules[importer].root)
                        .contains(&package)
                        || self
                            .host
                            .virtual_package_sources()
                            .iter()
                            .any(|(name, _)| name == package)
                }
            },
        }
    }

    fn is_package(&self, importer: usize) -> bool {
        matches!(self.modules[importer].root, Root::Package(_))
    }

    /// The diagnostics of checking module `i`, with each `T001` for a
    /// qualifier no module provides made precise: `R021` for a module of an
    /// undeclared official package, `R022` for a module of a declared package
    /// the module does not import, with a fix that imports it. The signature a
    /// `T004` fix writes imports the modules of official packages it names.
    pub(super) fn packaged_qualifiers(&self, i: usize, diagnostics: &mut [Diagnostic]) {
        let module = &self.modules[i];
        for diagnostic in diagnostics.iter_mut().filter(|d| d.code == codes::T004) {
            for fix in &mut diagnostic.fixes {
                let written = fix.edits.iter().map(|e| e.replacement.as_str());
                let mut missing: Vec<&str> = written
                    .flat_map(types::official_modules_named)
                    .filter(|m| !module.syntax.imports.iter().any(|i| i.module == *m))
                    .collect();
                missing.sort_unstable();
                missing.dedup();
                if !missing.is_empty() {
                    let lines: Vec<String> =
                        missing.iter().map(|m| format!("import {m}")).collect();
                    let edit = import_line_edit(&module.parse.tree, module.file, &lines.join("\n"));
                    fix.edits.push(edit);
                }
            }
        }
        for diagnostic in diagnostics.iter_mut().filter(|d| d.code == codes::T001) {
            if let (Some(name), Some(span)) = (unknown_name(&diagnostic.message), diagnostic.span)
                && let Some(undeclared) = self.undeclared_name(i, name, span)
            {
                *diagnostic = undeclared;
                continue;
            }
            let (Some(qualifier), Some(span)) = (
                types::unknown_module_named(&diagnostic.message),
                diagnostic.span,
            ) else {
                continue;
            };
            let qualifier = official_module(qualifier).unwrap_or(qualifier).to_owned();
            if let Some(undeclared) = self.undeclared_package(i, &qualifier, span) {
                *diagnostic = undeclared;
            } else if let Some(package) = self.package_providing(i, &qualifier) {
                let module = &self.modules[i];
                *diagnostic =
                    not_imported(&module.parse.tree, module.file, &qualifier, &package, span);
            }
        }
    }

    /// The package the importer declares, or is, that has the module
    /// `module`: an official one that builds it in, or one whose source
    /// directory has it. A module of the language package needs no import,
    /// and a project's own module is not a package's.
    fn package_providing(&self, importer: usize, module: &str) -> Option<String> {
        if let Some(official) = types::implicit_package_of(module) {
            return (!self.by_name.contains_key(module)).then(|| official.to_owned());
        }
        if super::imports::built_in(module) {
            return None;
        }
        let provides = |name: &str| self.provides(&Root::Package(name.to_owned()), module);
        let file = module_path(module);
        let own = match &self.modules[importer].root {
            Root::Package(owner) => Some(owner.as_str()),
            _ => None,
        };
        #[cfg(feature = "native-project")]
        if let Some((name, _, _)) = (self.packages.libraries())
            .filter(|(name, _, _)| own == Some(*name) || self.declares(importer, name))
            .filter(|(name, _, _)| provides(name))
            .find(|(_, dir, _)| self.host.read(&dir.join(&file)).is_ok())
        {
            return Some(name.to_owned());
        }
        (self.host.virtual_package_sources().into_iter())
            .filter(|(name, _)| own == Some(name.as_str()) || self.declares(importer, name))
            .filter(|(name, _)| provides(name))
            .find(|(_, dir)| self.host.read(&dir.join(&file)).is_ok())
            .map(|(name, _)| name)
    }
}

/// The name a `T001` for an unqualified value, constructor, type or class
/// names.
fn unknown_name(message: &str) -> Option<&str> {
    [
        "cannot find value `",
        "cannot find constructor `",
        "unknown type `",
    ]
    .iter()
    .find_map(|prefix| message.strip_prefix(prefix)?.strip_suffix('`'))
    .filter(|name| !name.contains(['.', '`']))
}

/// `R022` for `qualifier`, a module of `package` that the module `tree` of
/// `file` names at `span` without importing it, with the fix that imports it.
fn not_imported(
    tree: &Node,
    file: FileId,
    qualifier: &str,
    package: &str,
    span: Span,
) -> Diagnostic {
    let edit = import_edit(tree, file, qualifier);
    Diagnostic::error(
        codes::R022,
        format!("module `{qualifier}` of the package `{package}` is not imported"),
        span,
    )
    .with_safe_fix(|| (format!("add `import {qualifier}`"), vec![edit]))
}

/// `R021` for a standalone check that names something from an undeclared
/// official package `package`.
pub(super) fn undeclared_standalone(package: &str, message: String, span: Span) -> Diagnostic {
    let version = crate::DEFAULT_STD_VERSION;
    Diagnostic::error(codes::R021, message, span).with_fix(|| {
        (
            format!("declare `{package} = \"{version}\"` in `[dependencies]` of the manifest"),
            Vec::new(),
        )
    })
}

/// The diagnostics of checking the file `file` on its own, whose module is
/// `own` and its tree `tree`, with each `T001` for a qualifier or moved name
/// belonging to an official package made precise: `R022` when `seen` includes
/// the package (or `None` for all), `R021` when it does not.
pub(super) fn official_qualifiers(
    tree: &Node,
    file: FileId,
    own: &str,
    seen: Option<&[&str]>,
    diagnostics: &mut [Diagnostic],
) {
    for diagnostic in diagnostics.iter_mut().filter(|d| d.code == codes::T001) {
        if let (Some(name), Some(span)) = (unknown_name(&diagnostic.message), diagnostic.span)
            && let Some(package) = name_moved_to(name)
            && seen.is_some_and(|packages| !packages.contains(&package))
        {
            *diagnostic = undeclared_standalone(
                package,
                format!("`{name}` belongs to the package `{package}`, which is not declared"),
                span,
            );
            continue;
        }
        let (Some(qualifier), Some(span)) = (
            types::unknown_module_named(&diagnostic.message),
            diagnostic.span,
        ) else {
            continue;
        };
        let module = official_module(qualifier).unwrap_or(qualifier);
        if module == own {
            continue;
        }
        let Some(package) = types::implicit_package_of(module)
            .or_else(|| moved_to(module))
            .or_else(|| types::absent_package_of(module))
        else {
            continue;
        };
        if seen.is_none_or(|packages| packages.contains(&package)) {
            *diagnostic = not_imported(tree, file, module, package, span);
        } else {
            *diagnostic = undeclared_standalone(
                package,
                format!(
                    "module `{module}` belongs to the package `{package}`, which is not declared"
                ),
                span,
            );
        }
    }
}

/// The module of an official package that `qualifier` is, or starts with
/// and declares the next part of: `Host` of `Host.Console`, a service of it.
fn official_module(qualifier: &str) -> Option<&str> {
    if types::implicit_package_of(qualifier).is_some() {
        return Some(qualifier);
    }
    let mut parts = qualifier.match_indices('.').map(|(at, _)| at).rev();
    parts.find_map(|at| {
        let module = &qualifier[..at];
        types::implicit_package_of(module)?;
        let next = qualifier[at + 1..].split('.').next().unwrap_or_default();
        let interface = types::builtins().iter().find(|i| i.module == module)?;
        let declares =
            interface.find(Namespace::Type, next).is_some() || interface.modules.contains_key(next);
        declares.then_some(module)
    })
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
