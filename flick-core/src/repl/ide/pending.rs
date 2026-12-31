//! Single-module pending-phrase analysis over already-checked [`Session`]
//! interfaces.
//!
//! Reuses committed phrase interfaces (`Repl.P1..PN`), registered project
//! interfaces, and built-in interfaces directly so completion, hover,
//! signature help, and semantic tokens never re-parse or re-check earlier
//! phrases.

use std::collections::BTreeMap;
use std::io::{self, ErrorKind};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use super::{PendingAnalysis, Session};
use crate::iface::Interface;
use crate::project::{self, Analysis, Analyzed, Compilation, Host, PackageSelection};
use crate::repl::ROOT;
use crate::resolve::{self, Ids, NO_GENERATED, module_syntax};
use crate::source::{FileId, SourceMap};
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::{parse_with_catalog, std_head_catalog_arc};
use crate::types::{self, ForeignBackendSpec, Typing, Watched, builtins_of};

/// Overlay [`Host`] used only as a fallback when a pending phrase imports an
/// auxiliary uncompiled source file added via [`Session::add_file`].
struct OverlayFiles<'a> {
    committed: &'a BTreeMap<PathBuf, String>,
    source_root: PathBuf,
    external: Option<&'a (dyn Host + Send + Sync)>,
    pending_path: &'a Path,
    pending_text: &'a str,
    /// The official packages the phrases see, as the session selects.
    packages: Option<&'a [&'static str]>,
    package_selection: Option<PackageSelection>,
}

fn display_repl_path(path: &Path, source_root: &Path) -> String {
    path.strip_prefix(source_root)
        .or_else(|_| path.strip_prefix(ROOT))
        .unwrap_or(path)
        .display()
        .to_string()
}

impl Host for OverlayFiles<'_> {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        if path == self.pending_path {
            Ok(self.pending_text.as_bytes().to_vec())
        } else if let Some(text) = self.committed.get(path) {
            Ok(text.as_bytes().to_vec())
        } else if let Some(ext) = self.external {
            ext.read(path)
        } else {
            Err(ErrorKind::NotFound.into())
        }
    }

    fn packages(&self) -> Option<&[&'static str]> {
        self.packages
    }

    fn package_selection(&self) -> Option<PackageSelection> {
        self.package_selection
    }

    fn display(&self, path: &Path) -> String {
        if path == self.pending_path || self.committed.contains_key(path) {
            return display_repl_path(path, &self.source_root);
        }
        if let Some(ext) = self.external {
            return ext.display(path);
        }
        path.strip_prefix(ROOT)
            .unwrap_or(path)
            .display()
            .to_string()
    }
}

impl Session {
    /// Analyzes the transient `Repl.Pending` module against committed session
    /// interfaces without re-checking earlier phrases.
    pub(super) fn run_pending_analysis(
        &self,
        pending_path: &Path,
        layout: super::Layout,
    ) -> Option<PendingAnalysis> {
        let stages_by_class = self.target.as_ref().and_then(|t| t.rt).unwrap_or(true);
        let builtin_ifaces = builtins_of(stages_by_class);

        let mut sources = SourceMap::default();
        let display = display_repl_path(pending_path, &self.project.source_root());
        let pending_file = sources.add(display, layout.text.clone());
        let empty_file = sources.add("<repl:cached>", "");

        let catalog = std_head_catalog_arc();
        let parse = parse_with_catalog(&layout.text, pending_file, catalog).into_module();
        let mut syntax = self.with_ids(module_syntax(&parse.tree, &layout.text, pending_file));
        let prelude = self.session_prelude();
        if let Some(iface) = prelude {
            syntax.import_implicitly(&iface.module, pending_file);
        }

        // Fall back to full project analysis only if the pending phrase imports
        // an auxiliary `.fl` file registered via `add_file` that has no cached
        // interface yet.
        let needs_overlay_fallback = syntax.imports.iter().any(|imp| {
            self.lookup_pending_interface(&imp.module, builtin_ifaces)
                .is_none()
                && self.has_auxiliary_module_file(&imp.module)
        });
        if needs_overlay_fallback {
            return self.run_pending_analysis_overlay(pending_path, layout);
        }

        let pending_name = syntax
            .header
            .as_ref()
            .map_or("Repl.Pending", |h| h.name.as_str());
        let lookup = |name: &str| {
            self.lookup_pending_interface(name, builtin_ifaces)
                .or_else(|| prelude.filter(|iface| iface.module == name))
                .cloned()
        };
        let module = resolve::Module {
            name: pending_name,
            file: pending_file,
            text: &layout.text,
            tree: &parse.tree,
            syntax: &syntax,
            generated: NO_GENERATED,
        };

        let (mut interface, mut diagnostics) = resolve::resolve(&module, &lookup);
        let read = self.project.config.checked();
        let watched = Watched::default();
        let foreign_backend = ForeignBackendSpec::default();
        let local = |name: &str| name == pending_name || name.starts_with("Repl.P");
        let options = types::Options {
            local: &local,
            limits: read.limits,
            no_let_assert: read.no_let_assert,
            thresholds: read.thresholds,
            watched: &watched,
            stages_by_class,
            foreign_backend: &foreign_backend,
            validate_foreign_metadata: false,
            native_overrides: None,
            plugin_attributes: &[],
        };
        let (checked, typing) =
            types::check_typed(&module, &lookup, builtin_ifaces, options, &mut interface);
        diagnostics.extend(checked);

        let mut modules = Vec::with_capacity(1 + self.phrases.len() + self.extra_interfaces.len());
        modules.push(Analyzed {
            name: pending_name.to_owned(),
            inline: false,
            path: pending_path.to_path_buf(),
            file: pending_file,
            test: false,
            package: None,
            tree: parse.tree.into(),
            typing: Arc::new(typing),
            interface: Arc::new(interface),
            editing: Vec::new(),
            expansion: None,
            implicit: syntax
                .implicit
                .into_iter()
                .map(|import| import.module)
                .collect(),
            packages: self.selected_packages().map(<[_]>::to_vec),
            ids: syntax.ids,
        });
        self.push_cached_module_stubs(&mut sources, empty_file, &mut modules);

        let analysis = Analysis {
            modules,
            compilation: Compilation::default(),
            diagnostics,
            #[cfg(feature = "native-project")]
            packages: BTreeMap::new(),
            foreign_backend,
            plugin_attributes: Arc::from([]),
        };
        Some(PendingAnalysis {
            sources,
            analysis,
            file: pending_file,
            layout,
            #[cfg(test)]
            rechecked_earlier: 0,
        })
    }

    fn push_cached_module_stubs(
        &self,
        sources: &mut SourceMap,
        empty_file: FileId,
        modules: &mut Vec<Analyzed>,
    ) {
        let empty_typing = Arc::new(Typing::default());
        for phrase in &self.phrases {
            let path = self.repl_module_path(&phrase.module);
            let file = if !phrase.interface.docs.is_empty()
                && let Some(text) = self.files.get(&path)
            {
                sources.add(phrase.module.clone(), text.clone())
            } else {
                empty_file
            };
            modules.push(stub_analyzed(
                phrase.module.clone(),
                path,
                file,
                phrase.interface.clone(),
                Arc::clone(&empty_typing),
            ));
        }
        for (iface, _) in &self.extra_interfaces {
            let path = self.repl_module_path(&iface.module);
            modules.push(stub_analyzed(
                iface.module.clone(),
                path,
                empty_file,
                iface.clone(),
                Arc::clone(&empty_typing),
            ));
        }
    }

    fn lookup_pending_interface<'a>(
        &'a self,
        module: &str,
        builtin_ifaces: &'a [Interface],
    ) -> Option<&'a Interface> {
        self.phrase_interface(module)
            .or_else(|| self.loaded_module_interface(module))
            .or_else(|| {
                self.extra_interfaces
                    .iter()
                    .find(|(iface, _)| iface.module == module)
                    .map(|(iface, _)| iface)
            })
            .or_else(|| {
                (builtin_ifaces.iter())
                    .find(|i| i.module == module)
                    .filter(|_| types::sees_module(self.selected_packages(), module))
            })
    }

    fn has_auxiliary_module_file(&self, module: &str) -> bool {
        let path = self.repl_module_path(module);
        self.files.contains_key(&path)
    }

    fn run_pending_analysis_overlay(
        &self,
        pending_path: &Path,
        layout: super::Layout,
    ) -> Option<PendingAnalysis> {
        let host = OverlayFiles {
            committed: &self.files,
            source_root: self.project.source_root(),
            external: self.external_host.as_deref(),
            pending_path,
            pending_text: &layout.text,
            packages: self.selected_packages(),
            package_selection: (!self.has_external_project).then_some(self.package_selection),
        };
        let mut sources = SourceMap::default();
        let roots = [pending_path.to_path_buf()];
        let mut cache = project::ModuleCache::default();
        self.set_repl_imports(&mut cache, "Repl.Pending".to_owned());
        let analysis =
            project::analyze_with(&host, &mut sources, Some(&self.project), &roots, &mut cache);
        let file = analysis
            .modules
            .iter()
            .find(|m| m.path == pending_path)
            .map(|m| m.file)?;
        #[cfg(test)]
        let rechecked_earlier = analysis
            .modules
            .iter()
            .filter(|m| m.name.starts_with("Repl.P") && m.path != pending_path)
            .count();
        Some(PendingAnalysis {
            sources,
            analysis,
            file,
            layout,
            #[cfg(test)]
            rechecked_earlier,
        })
    }
}

fn stub_analyzed(
    name: String,
    path: PathBuf,
    file: FileId,
    interface: Interface,
    typing: Arc<Typing>,
) -> Analyzed {
    Analyzed {
        name,
        inline: false,
        path,
        file,
        test: false,
        package: None,
        tree: Node {
            kind: K::Error,
            children: Vec::new(),
        }
        .into(),
        typing,
        interface: Arc::new(interface),
        editing: Vec::new(),
        expansion: None,
        implicit: Vec::new(),
        packages: None,
        ids: Ids::default(),
    }
}
