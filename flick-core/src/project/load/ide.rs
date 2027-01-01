//! The analysis editors work from: every module that parses, with its tree,
//! what checking recorded and its interface, from the same run that lowers
//! the modules for code generation.

use std::collections::BTreeMap;
use std::fmt::Write;
use std::ops::Deref;
use std::path::PathBuf;
use std::sync::Arc;

use super::{Compilation, Loaded, Mode, ModuleCache, Root, run, run_in};
use crate::diagnostics::{Diagnostic, Severity};
use crate::iface::{Interface, fingerprint};
use crate::ir;
use crate::plugin::EditorBlock;
use crate::plugin::expansion::Expansion;
use crate::project::{Host, Project};
use crate::resolve::{Ids, ImportEntry, ModuleSyntax, import_entries, module_syntax};
use crate::source::{FileId, SourceMap};
use crate::syntax::Parse;
use crate::syntax::cst::Node;
use crate::types;
#[cfg(feature = "native-project")]
use crate::types::builtins;
use crate::types::{ForeignBackendSpec, PluginAttribute, Typing};

/// The syntax tree of a module, shared with what the checker keeps of it.
#[derive(Clone)]
pub enum SourceTree {
    Parsed(Arc<Parse>),
    /// The user's code inside plugin blocks parsed in place.
    Expanded(Arc<Expansion>),
}

impl Deref for SourceTree {
    type Target = Node;

    fn deref(&self) -> &Node {
        match self {
            SourceTree::Parsed(parse) => &parse.tree,
            SourceTree::Expanded(expansion) => &expansion.source_tree,
        }
    }
}

impl From<Node> for SourceTree {
    fn from(tree: Node) -> Self {
        SourceTree::Parsed(Arc::new(Parse {
            tree,
            diagnostics: Vec::new(),
        }))
    }
}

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
    pub tree: SourceTree,
    pub typing: Arc<Typing>,
    pub interface: Arc<Interface>,
    /// Its plugin blocks, whose plugins editors ask.
    pub editing: Vec<EditorBlock>,
    /// The module with its plugin blocks expanded, when it has any.
    pub expansion: Option<Arc<Expansion>>,
    /// The modules it imports with `exposing (..)` without writing the
    /// imports: `Std.Prelude` in a project that declares `std`.
    pub implicit: Vec<String>,
    /// The official packages whose built-in modules it sees; `None`, all.
    pub packages: Option<Vec<&'static str>>,
    /// The module paths its imports write whose ids are others.
    pub ids: Ids,
}

impl Analyzed {
    /// A migration needs checked bindings, and never edits a dependency
    /// or a source with unresolved names or syntax errors.
    pub fn add_recursion_fixes(&self, sources: &SourceMap, diagnostics: &mut Vec<Diagnostic>) {
        if self.package.is_some()
            || self.typing.redundant_rec.is_empty()
            || diagnostics.iter().any(|d| {
                d.severity == Severity::Error && d.span.is_some_and(|s| s.file == self.file)
            })
        {
            return;
        }
        let text = &sources.get(self.file).text;
        diagnostics.extend(self.typing.recursion_fixes(&self.tree, text, self.file));
    }

    pub(super) fn new(loaded: &Loaded, typing: Arc<Typing>, interface: Arc<Interface>) -> Self {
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
            tree: loaded.expansion.as_ref().map_or_else(
                || SourceTree::Parsed(Arc::clone(loaded.parse.parse())),
                |e| SourceTree::Expanded(Arc::clone(e)),
            ),
            typing,
            interface,
            editing: loaded.editing.clone(),
            expansion: loaded.expansion.clone(),
            implicit: (loaded.syntax.implicit.iter())
                .map(|i| i.module.clone())
                .collect(),
            packages: loaded.syntax.packages.clone(),
            ids: Arc::clone(&loaded.syntax.ids),
        }
    }

    /// The header and imports of `text`, its source, by module ids.
    pub fn syntax(&self, text: &str) -> Arc<ModuleSyntax> {
        self.syntax_of(&self.tree, text)
    }

    /// [`Self::syntax`] of a part or a changed copy of its tree.
    pub fn syntax_of(&self, tree: &Node, text: &str) -> Arc<ModuleSyntax> {
        Arc::new(module_syntax(tree, text, self.file)).with_known_ids(&self.ids)
    }

    /// The modules `decl`, an import of its source `text`, names, by id.
    pub fn import_entries<'a>(&self, decl: &'a Node, text: &'a str) -> Vec<ImportEntry<'a>> {
        (import_entries(decl, text).into_iter())
            .map(|e| e.with_id(&self.ids))
            .collect()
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
    pub packages: BTreeMap<String, (Arc<Interface>, Option<PathBuf>)>,
    /// Foreign adapter words and type-form attributes declared by the active backend.
    pub foreign_backend: ForeignBackendSpec,
    /// Custom `@attributes` declared by active plugins.
    pub plugin_attributes: Arc<[PluginAttribute]>,
}

impl Analysis {
    /// The module of the path or the id `name`.
    pub fn module(&self, name: &str) -> Option<&Analyzed> {
        let path = types::written(name);
        (self.modules.iter()).find(|m| m.name == name || types::written(&m.name) == path)
    }

    /// The module of the id `id`, never another of the same path.
    pub fn by_id(&self, id: &str) -> Option<&Analyzed> {
        self.modules.iter().find(|m| m.name == id)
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
/// editors, so its compilation holds modules only when `cache` keeps the IR.
pub fn analyze_with(
    host: &dyn Host,
    sources: &mut SourceMap,
    project: Option<&Project>,
    roots: &[PathBuf],
    cache: &mut ModuleCache,
) -> Analysis {
    let mut output = run(
        host,
        sources,
        project,
        roots,
        Mode::Analyze,
        Some(&mut *cache),
        None,
    );
    if !cache.keep_ir {
        output.compilation.modules.clear();
    }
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

/// [`analyze_rt`], reusing and updating `cache` for editor queries without
/// returning lowered modules on [`Analysis::compilation`].
pub fn analyze_rt_editor_with(
    host: &dyn Host,
    sources: &mut SourceMap,
    project: Option<&Project>,
    roots: &[PathBuf],
    cache: &mut ModuleCache,
) -> Analysis {
    let target = super::TargetOverride {
        rt: Some(true),
        ..super::TargetOverride::default()
    };
    let mut output = run_in(
        host,
        sources,
        project,
        roots,
        Mode::Analyze,
        Some(cache),
        None,
        Some(&target),
    );
    output.compilation.modules.clear();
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

/// [`analyze_rt`], reusing and updating `cache` (including any IR retained
/// when [`ModuleCache::keep_ir`] was enabled on an earlier editor pass).
pub fn analyze_rt_with(
    host: &dyn Host,
    sources: &mut SourceMap,
    project: Option<&Project>,
    roots: &[PathBuf],
    cache: &mut ModuleCache,
) -> Analysis {
    let prev_keep_ir = cache.keep_ir;
    cache.keep_ir = true;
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
        Some(cache),
        None,
        Some(&target),
    );
    cache.keep_ir = prev_keep_ir;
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
) -> BTreeMap<String, (Arc<Interface>, Option<PathBuf>)> {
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
            (
                name.clone(),
                (Arc::clone(iface.clone().into_counted().shared()), path),
            )
        })
        .collect()
}

#[cfg(all(test, feature = "native-project"))]
mod keep_ir_tests {
    use std::cell::Cell;
    use std::collections::BTreeMap;
    use std::io;
    use std::path::{Path, PathBuf};
    use std::slice;
    use std::sync::Arc;

    use super::{ModuleCache, analyze_rt_editor_with, analyze_rt_with, analyze_with};
    use crate::project::config::{Build, Config, Kind, TestConfig};
    use crate::project::{Host, Project};
    use crate::source::SourceMap;
    use crate::types::Thresholds;

    struct SingleFileHost {
        path: PathBuf,
        text: String,
        reads: Cell<usize>,
        stages_by_class: bool,
    }

    impl Host for SingleFileHost {
        fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
            if path == self.path {
                self.reads.set(self.reads.get() + 1);
                Ok(self.text.as_bytes().to_vec())
            } else {
                Err(io::ErrorKind::NotFound.into())
            }
        }

        fn display(&self, path: &Path) -> String {
            path.display().to_string()
        }

        #[cfg(feature = "native-project")]
        fn stages_by_class(&self, _project: &Project) -> bool {
            self.stages_by_class
        }
    }

    fn test_project(sources: &mut SourceMap) -> Project {
        Project {
            root: PathBuf::from("/"),
            config_file: sources.add("/flick.toml", ""),
            workspace: None,
            config: Config {
                kind: Kind::App,
                source_dir: ".".into(),
                test_dir: "test".into(),
                proof_dir: "proofs".into(),
                entries: Vec::new(),
                dependencies: Vec::new(),
                std_prelude: true,
                target_dependencies: Vec::new(),
                package: None,
                host: None,
                build: Build::default(),
                #[cfg(feature = "native-project")]
                targets: BTreeMap::new(),
                #[cfg(feature = "native-project")]
                memory: BTreeMap::new(),
                sql_dialect: Default::default(),
                allow: Vec::new(),
                max_params_by_function: Vec::new(),
                no_let_assert: false,
                unused_proof_premises: false,
                thresholds: Thresholds::default(),
                #[cfg(feature = "native-project")]
                plugins: BTreeMap::new(),
                #[cfg(feature = "native-project")]
                tools: BTreeMap::new(),
                #[cfg(feature = "native-project")]
                test: TestConfig::default(),
            },
        }
    }

    #[test]
    fn keep_ir_reuses_editor_analysis_in_analyze_rt_with_without_recheck() {
        let path = PathBuf::from("/Main.fl");
        let source = "module Main exposing (answer)\nanswer : Int\nlet answer = 42\n";
        let host = SingleFileHost {
            path: path.clone(),
            text: source.to_owned(),
            reads: Cell::new(0),
            stages_by_class: true,
        };
        let mut cache = ModuleCache::default();
        cache.explain(true);
        cache.keep_ir(true);

        let mut config_sources = SourceMap::default();
        let project = test_project(&mut config_sources);
        let mut sources1 = SourceMap::default();
        let editor = analyze_rt_editor_with(
            &host,
            &mut sources1,
            Some(&project),
            slice::from_ref(&path),
            &mut cache,
        );
        assert!(
            editor.compilation.modules.is_empty(),
            "editor analysis must omit compilation.modules even when keep_ir is true"
        );
        assert_eq!(
            cache.reasons(),
            [("Main".to_owned(), "no earlier entry".to_owned())]
        );

        let mut sources2 = SourceMap::default();
        let emitted = analyze_rt_with(
            &host,
            &mut sources2,
            Some(&project),
            slice::from_ref(&path),
            &mut cache,
        );
        assert_eq!(
            cache.reasons(),
            [("Main".to_owned(), "reused".to_owned())],
            "analyze_rt_with on the same revision must hit ModuleCache with zero re-check/re-lower"
        );
        assert_eq!(emitted.compilation.modules.len(), 1);
        assert!(Arc::ptr_eq(
            &editor.modules[0].typing,
            &emitted.modules[0].typing
        ));

        // Changing source text invalidates the cached entry and re-checks.
        let edited = SingleFileHost {
            path: path.clone(),
            text: "module Main exposing (answer)\nanswer : Int\nlet answer = 99\n".to_owned(),
            reads: Cell::new(0),
            stages_by_class: true,
        };
        let mut sources3 = SourceMap::default();
        let editor2 = analyze_rt_editor_with(
            &edited,
            &mut sources3,
            Some(&project),
            slice::from_ref(&path),
            &mut cache,
        );
        assert!(editor2.compilation.modules.is_empty());
        assert_eq!(cache.reasons(), [("Main".to_owned(), "source".to_owned())]);
        assert!(!Arc::ptr_eq(
            &editor.modules[0].typing,
            &editor2.modules[0].typing
        ));
    }

    #[cfg(feature = "native-project")]
    #[test]
    fn stages_by_class_in_cache_key_prevents_aliasing() {
        let path = PathBuf::from("/Main.fl");
        let source = "module Main exposing (answer)\nanswer : Int\nlet answer = 42\n";
        let host_false = SingleFileHost {
            path: path.clone(),
            text: source.to_owned(),
            reads: Cell::new(0),
            stages_by_class: false,
        };
        let mut cache = ModuleCache::default();
        cache.explain(true);
        cache.keep_ir(true);

        let mut config_sources = SourceMap::default();
        let project = test_project(&mut config_sources);
        let mut sources1 = SourceMap::default();
        let _ = analyze_with(
            &host_false,
            &mut sources1,
            Some(&project),
            slice::from_ref(&path),
            &mut cache,
        );
        assert_eq!(
            cache.reasons(),
            [("Main".to_owned(), "no earlier entry".to_owned())]
        );

        let mut sources2 = SourceMap::default();
        let emitted = analyze_rt_with(
            &host_false,
            &mut sources2,
            Some(&project),
            slice::from_ref(&path),
            &mut cache,
        );
        assert_eq!(
            cache.reasons(),
            [("Main".to_owned(), "mode".to_owned())],
            "stages_by_class = false vs true must not alias in ModuleCache"
        );
        assert_eq!(emitted.compilation.modules.len(), 1);
    }
}
