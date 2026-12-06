//! The analysis editors work from: every module that parses, with its tree,
//! what checking recorded and its interface, from the same run that lowers
//! the modules for code generation.

use std::collections::BTreeMap;
use std::fmt::Write;
use std::path::PathBuf;
use std::sync::Arc;

use super::{Compilation, Loaded, Mode, ModuleCache, Root, run, run_in};
use crate::diagnostics::Diagnostic;
use crate::iface::{Interface, fingerprint};
use crate::ir;
use crate::plugin::EditorBlock;
use crate::plugin::expansion::Expansion;
use crate::project::{Host, Project};
use crate::source::{FileId, SourceMap};
use crate::syntax::cst::Node;
#[cfg(feature = "native-project")]
use crate::types::builtins;
use crate::types::{ForeignBackendSpec, PluginAttribute, Typing};

/// A module as editors see it.
#[derive(Clone)]
pub struct Analyzed {
    pub name: String,
    /// A lexical namespace in another module's source file; never an import target.
    pub inline: bool,
    pub path: PathBuf,
    pub file: FileId,
    pub test: bool,
    /// None for the project's source and test modules; otherwise the source package.
    pub package: Option<String>,
    pub tree: Node,
    pub typing: Arc<Typing>,
    pub interface: Interface,
    /// Its plugin blocks, whose plugins editors ask.
    pub editing: Vec<EditorBlock>,
    /// The module with its plugin blocks expanded, when it has any.
    pub expansion: Option<Arc<Expansion>>,
}

impl Analyzed {
    pub(super) fn new(loaded: &Loaded, typing: Arc<Typing>, interface: Interface) -> Self {
        Analyzed {
            name: loaded.name.clone(),
            inline: false,
            path: loaded.path.clone(),
            file: loaded.file,
            test: loaded.root == Root::Test,
            package: match &loaded.root {
                Root::Package(name) => Some(name.clone()),
                _ => None,
            },
            // the user's code inside plugin blocks parsed in place
            tree: loaded
                .expansion
                .as_ref()
                .map_or_else(|| loaded.parse.tree.clone(), |e| e.source_tree.clone()),
            typing,
            interface,
            editing: loaded.editing.clone(),
            expansion: loaded.expansion.clone(),
        }
    }
}

/// One analysis of a project: its modules and, when nothing has errors,
/// their IR for code generation.
pub struct Analysis {
    pub modules: Vec<Analyzed>,
    pub compilation: Compilation,
    pub diagnostics: Vec<Diagnostic>,
    /// External/saved package interfaces and their `.fl` or `.iface` file paths, by module name.
    #[cfg(feature = "native-project")]
    pub packages: BTreeMap<String, (Interface, Option<PathBuf>)>,
    /// Foreign adapter words and type-form attributes declared by the active backend.
    pub foreign_backend: ForeignBackendSpec,
    /// Custom `@attributes` declared by active plugins.
    pub plugin_attributes: Arc<[PluginAttribute]>,
}

impl Analysis {
    pub fn module(&self, name: &str) -> Option<&Analyzed> {
        self.modules.iter().find(|m| m.name == name)
    }

    pub fn by_file(&self, file: FileId) -> Option<&Analyzed> {
        self.modules.iter().find(|m| m.file == file)
    }
}

/// Analyzes `roots` and their imports.
pub fn analyze(
    host: &dyn Host,
    sources: &mut SourceMap,
    project: Option<&Project>,
    roots: &[PathBuf],
) -> Analysis {
    let output = run(host, sources, project, roots, Mode::Analyze, None, None);
    Analysis {
        modules: output.analyzed,
        compilation: output.compilation,
        diagnostics: output.diagnostics,
        #[cfg(feature = "native-project")]
        packages: output.ide_packages,
        foreign_backend: output.foreign_backend,
        plugin_attributes: output.plugin_attributes,
    }
}

/// [`analyze`] with the stages Flick's own runtime gives a class, whatever
/// `project` says, as `build --runtime rt` checks: the playground builds only
/// for it.
pub fn analyze_rt(
    host: &dyn Host,
    sources: &mut SourceMap,
    project: Option<&Project>,
    roots: &[PathBuf],
) -> Analysis {
    let target = super::TargetOverride {
        rt: Some(true),
        ..super::TargetOverride::default()
    };
    let output = run_in(
        host,
        sources,
        project,
        roots,
        Mode::Analyze,
        None,
        None,
        Some(&target),
    );
    Analysis {
        modules: output.analyzed,
        compilation: output.compilation,
        diagnostics: output.diagnostics,
        #[cfg(feature = "native-project")]
        packages: output.ide_packages,
        foreign_backend: output.foreign_backend,
        plugin_attributes: output.plugin_attributes,
    }
}

/// [`analyze`], reusing and updating what `cache` holds of earlier runs; for
/// editors, so its compilation holds no modules.
pub fn analyze_with(
    host: &dyn Host,
    sources: &mut SourceMap,
    project: Option<&Project>,
    roots: &[PathBuf],
    cache: &mut ModuleCache,
) -> Analysis {
    let output = run(
        host,
        sources,
        project,
        roots,
        Mode::Analyze,
        Some(cache),
        None,
    );
    Analysis {
        modules: output.analyzed,
        compilation: output.compilation,
        diagnostics: output.diagnostics,
        #[cfg(feature = "native-project")]
        packages: output.ide_packages,
        foreign_backend: output.foreign_backend,
        plugin_attributes: output.plugin_attributes,
    }
}

/// A fingerprint of the modules a compilation holds: their interfaces and
/// IR. An executable build and an editor projection made from the same
/// analysis have the same one.
pub fn analysis_fingerprint(compilation: &Compilation) -> Result<String, String> {
    let mut parts: BTreeMap<&str, String> = BTreeMap::new();
    for m in &compilation.modules {
        parts.insert(
            &m.name,
            format!("{} {}", fingerprint(&m.interface)?, ir::print(&m.ir)),
        );
    }
    let text = parts.into_iter().fold(String::new(), |mut acc, (n, p)| {
        let _ = writeln!(acc, "{n}\n{p}");
        acc
    });
    let hash = text.bytes().fold(0xcbf2_9ce4_8422_2325_u64, |h, b| {
        (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3)
    });
    Ok(format!("{hash:016x}"))
}

#[cfg(feature = "native-project")]
pub(super) fn collect_packages(
    loader: &super::Loader<'_>,
    analyze: bool,
) -> BTreeMap<String, (Interface, Option<PathBuf>)> {
    if !analyze {
        return BTreeMap::new();
    }
    loader
        .from_packages
        .iter()
        .filter(|(name, _)| !builtins().iter().any(|b| b.module == **name))
        .map(|(name, iface)| {
            let path = loader
                .precompiled
                .saved_path(name)
                .or_else(|| iface.source.as_ref().map(PathBuf::from));
            (name.clone(), (iface.clone(), path))
        })
        .collect()
}
