//! Checking a set of modules together: loads the given files and, through
//! their imports, every module they depend on; checks the module ↔ path
//! mapping, name collisions and import cycles, then resolves each module
//! against the interfaces of its imports.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::io;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use flick_plugin::{PluginMetadata, ProjectionFact};

use crate::sort::{sort_dyn, sort_unstable_dyn};

mod checking;
#[cfg(test)]
mod checking_tests;
mod entry;
mod expressions;
mod files;
mod format_plugins;
#[cfg(feature = "ide")]
mod ide;
mod imports;
mod lexical;
mod loader;
mod official;
mod output;
mod own;
mod plugins;
// the plugin of a module is its package's, which needs packages
#[cfg(all(test, feature = "native-project"))]
mod plugins_tests;
mod precompiled;
#[cfg(feature = "native-project")]
mod provenance;
mod runner;
#[cfg(feature = "native-project")]
mod sidecar;
mod target;
mod unknown;

pub use checking::ModuleCache;
pub(crate) use checking::check_file;
#[cfg(feature = "contracts")]
pub(crate) use checking::prove_file;
#[cfg(feature = "native-project")]
pub use checking::{ModuleStore, SavedModule};
pub use entry::{MainKind, host_services, main_kind};
pub use format_plugins::FormatPlugins;
#[cfg(feature = "ide")]
pub use ide::{
    Analysis, Analyzed, SourceTree, analysis_fingerprint, analyze, analyze_rt,
    analyze_rt_editor_with, analyze_rt_with, analyze_with,
};
pub use output::{Compilation, Compiled};
pub use precompiled::{CachedModule, Fresh, PackageCache};
#[cfg(feature = "native-project")]
pub use sidecar::{SidecarMetadataMode, SidecarOptions};
pub use target::stages_by_class;

use super::environment::{self, TargetOverride};
#[cfg(feature = "native-project")]
use super::packages::{Packages, project_name};
use super::{Host, Project, module_path, normalize};
use crate::diagnostics::{Diagnostic, Edit, Severity, codes};
use crate::iface::{
    BindingOrigin, CalleeOrigin, ExpansionFrame, LexicalScope, StaticArgument, StaticBinding,
    StaticCapture, StaticMember,
};
use crate::ir;
use crate::parallel::parallel;
use crate::plugin::expansion::Expansion;
use crate::plugin::{EditorBlock, Expander};
use crate::resolve::{Interface, ModuleSyntax};
use crate::source::{FileId, SourceMap, Span};
use crate::syntax::{HeadCatalog, Parse, std_head_catalog_arc};
use crate::types;
use files::expected_name;
use output::Root;
use precompiled::Precompiled;

struct Loaded {
    path: PathBuf,
    file: FileId,
    root: Root,
    parse: Arc<Parse>,
    syntax: Arc<ModuleSyntax>,
    /// From the header, else from the path; empty for neither.
    name: String,
    /// The module with its plugin blocks expanded, when it has any.
    expansion: Option<Arc<Expansion>>,
    /// Its plugin blocks, as editors ask their plugins about them.
    editing: Vec<EditorBlock>,
    /// The package whose plugin gives its code, for a file of another language.
    loader: Option<String>,
    /// A named application compiled as a separate generated module.
    virtual_of: Option<Virtual>,
    member_of: Option<StaticMember>,
    scope_of: Option<LexicalScope>,
}

include!("loaded.rs");

#[derive(Clone)]
struct Virtual {
    at: Span,
    capture: StaticCapture,
}

/// How far a run goes past checking.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Check,
    /// Like `Check`, also retaining the information for optional edits.
    #[cfg(feature = "ide")]
    Fix,
    /// Like [`Mode::Check`], also verifying contracts in selected roots.
    Prove,
    /// Also lowers every module to the IR when nothing has errors.
    Compile,
    #[cfg(feature = "ide")]
    /// [`Mode::Compile`], keeping what editors need of each module.
    Analyze,
}

struct Output {
    diagnostics: Vec<Diagnostic>,
    compilation: Compilation,
    /// The modules of source packages to save, after a clean run.
    fresh: Vec<Fresh>,
    #[cfg(feature = "ide")]
    analyzed: Vec<Analyzed>,
    #[cfg(all(feature = "ide", feature = "native-project"))]
    ide_packages: BTreeMap<String, (Interface, Option<PathBuf>)>,
    #[cfg(feature = "ide")]
    foreign_backend: types::ForeignBackendSpec,
    #[cfg(feature = "ide")]
    plugin_attributes: Arc<[types::PluginAttribute]>,
}

struct Loader<'a> {
    expression_serial: usize,
    expressions_active: HashSet<String>,
    /// Module expressions that failed and were already reported.
    expressions_failed: HashSet<String>,
    host: &'a dyn Host,
    sources: &'a mut SourceMap,
    project: Option<&'a Project>,
    /// The mode every module of the run and the built-in modules are checked in.
    stages_by_class: bool,
    /// Resolved environment context, including active and known backend foreign metadata.
    env_ctx: &'a environment::EnvironmentContext,
    #[cfg(not(target_arch = "wasm32"))]
    package_when: &'a BTreeMap<String, String>,
    #[cfg(not(target_arch = "wasm32"))]
    own_package_when: Option<&'a str>,
    #[cfg(feature = "native-project")]
    packages: Packages,
    modules: Vec<Loaded>,
    by_name: BTreeMap<String, usize>,
    /// The built-in modules a run reads, by name.
    from_packages: BTreeMap<String, Interface>,
    diagnostics: Vec<Diagnostic>,
    /// With `Some`, the IR of each module that checks without errors.
    lowered: Option<Vec<Option<Lowered>>>,
    /// Lowers only the modules of source packages, to save them.
    lower_packages_only: bool,
    /// Modules of source packages saved by earlier runs.
    precompiled: Precompiled,
    #[cfg(feature = "ide")]
    /// With `Some`, what editors need of each module that parses.
    ide: Option<Vec<Analyzed>>,
    /// With `Some`, the outputs of earlier runs to reuse.
    cache: Option<&'a mut ModuleCache>,
    /// The plugins that watch names of the modules, each with the names its
    /// package declares; filled while the blocks expand.
    watchers: plugins::Watchers,
    /// Plugins that declare post-check target-facing projection schemas.
    projectors: Vec<plugins::Projecting>,
    /// Combined parser head catalog (`std` + validated external plugin heads).
    head_catalog: Arc<HeadCatalog>,
    /// External plugins preloaded during metadata discovery.
    preloaded_plugins: HashMap<String, Arc<dyn Expander>>,
    /// Validated static metadata of loaded external plugins, by package name.
    plugin_metadata: HashMap<String, PluginMetadata>,
    /// Active validated plugin-declared custom `@attributes`, sorted deterministically.
    plugin_attributes: Arc<[types::PluginAttribute]>,
    /// What a test companion sees of its module, by the module's name: all
    /// it declares. Only a run that loads the companion makes one.
    privates: BTreeMap<String, Interface>,
    /// Per-REPL-module private-view grants (`repl_module -> focused_module`)
    /// for `:module <M>` exploration.
    repl_private_access: BTreeMap<String, String>,
    mode: Mode,
    /// Normalized root paths selected for this run (used to narrow contract
    /// verification to selected modules in `flick prove <path>`).
    selected_roots: HashSet<PathBuf>,
    /// Every `(module, name)` declared with a `where` contract across all
    /// loaded modules in this run.
    all_contracted: HashSet<(String, String)>,
    /// Verified contracts produced per module during this run.
    verified_contracts: Vec<Vec<ir::ProvenContract>>,
}

/// A module's IR, model declarations, proofs, and plugin-projected target facts.
type Lowered = (
    Arc<ir::Module>,
    Arc<Interface>,
    Vec<ir::Proven>,
    Vec<ProjectionFact>,
);

include!("entry_points.rs");

#[allow(clippy::too_many_arguments, clippy::too_many_lines)]
fn run_in(
    host: &dyn Host,
    sources: &mut SourceMap,
    project: Option<&Project>,
    roots: &[PathBuf],
    mode: Mode,
    cache: Option<&mut ModuleCache>,
    saved: Option<&PackageCache>,
    target_override: Option<&TargetOverride>,
) -> Output {
    let rt = target_override.and_then(|o| o.rt);
    let stages_by_class = stages_by_class(host, project, rt);
    let mut diagnostics = Vec::new();
    #[cfg(feature = "native-project")]
    let packages = match project {
        Some(p) => Packages::load(host, sources, p, &mut diagnostics),
        None => Packages::host_graph(host, sources, &mut diagnostics),
    };
    #[cfg(feature = "native-project")]
    let target_dependencies =
        project.map_or_else(Vec::new, |p| super::target::closure(p, &packages));
    #[cfg(feature = "native-project")]
    if let Some(project) = project {
        diagnostics.extend(super::target::conflicts(&target_dependencies));
        diagnostics.extend(host.verify(project, &target_dependencies));
    }
    #[cfg(feature = "native-project")]
    let package_when: BTreeMap<String, String> = packages
        .package_when()
        .map(|(name, cond, _)| (name.to_owned(), cond.to_owned()))
        .collect();
    #[cfg(all(not(feature = "native-project"), not(target_arch = "wasm32")))]
    let package_when = BTreeMap::new();
    #[cfg(not(target_arch = "wasm32"))]
    let own_package_when = project
        .and_then(|p| p.config.package.as_ref())
        .and_then(|p| Some((p.name.clone(), p.when.as_ref()?.0.clone())));
    #[cfg(feature = "native-project")]
    let libraries: Vec<(String, PathBuf)> = packages
        .libraries()
        .map(|(name, dir, _)| (name.to_owned(), dir.to_path_buf()))
        .collect();
    #[cfg(not(feature = "native-project"))]
    let libraries = Vec::new();
    #[cfg(not(target_arch = "wasm32"))]
    let environment_preflight = project.is_some_and(|p| p.config.has_selected_target())
        || target_override.is_some_and(|o| {
            o.target.is_some() || o.environment.is_some() || !o.options.is_empty()
        });
    #[cfg(target_arch = "wasm32")]
    let environment_preflight = false;
    let env_ctx = environment::resolve(
        host,
        project,
        #[cfg(feature = "native-project")]
        &packages,
        #[cfg(feature = "native-project")]
        &target_dependencies,
        target_override,
        environment_preflight,
        sources,
        &mut diagnostics,
    );
    #[cfg(feature = "native-project")]
    let precompiled = project
        .zip(saved)
        .map_or_default(|(p, saved)| Precompiled::new(&packages, p, saved, stages_by_class));
    #[cfg(not(feature = "native-project"))]
    let precompiled = Precompiled::default();
    #[cfg(feature = "native-project")]
    let library_target = target_override
        .and_then(|o| {
            o.options
                .get("kind")
                .and_then(|v| v.last())
                .map(String::as_str)
        })
        .or_else(|| {
            let p = project?;
            let target = target_override
                .and_then(|o| o.target.as_deref())
                .unwrap_or_else(|| p.config.default_target());
            p.config.target_option(target, "kind")
        })
        == Some("library");
    #[cfg(not(feature = "native-project"))]
    let library_target = false;
    // a check lowers the modules of source packages only to save them;
    // a selected target or environment also needs IR for reachable-use preflight
    let check_only = matches!(mode, Mode::Check | Mode::Prove);
    #[cfg(feature = "ide")]
    let check_only = check_only || mode == Mode::Fix;
    let lower_packages_only = check_only && saved.is_some() && !environment_preflight;
    #[cfg(feature = "ide")]
    let ide_foreign_backend = env_ctx.foreign_backend.clone();
    let mut loader = Loader {
        expression_serial: 0,
        expressions_active: HashSet::new(),
        expressions_failed: HashSet::new(),
        host,
        sources,
        project,
        stages_by_class,
        env_ctx: &env_ctx,
        #[cfg(not(target_arch = "wasm32"))]
        package_when: &package_when,
        #[cfg(not(target_arch = "wasm32"))]
        own_package_when: own_package_when.as_ref().map(|(_, cond)| cond.as_str()),
        #[cfg(feature = "native-project")]
        packages,
        modules: Vec::new(),
        by_name: BTreeMap::new(),
        from_packages: target_override.map_or_default(|o| o.external_interfaces.clone()),
        diagnostics,
        lowered: (!check_only || lower_packages_only || environment_preflight).then(Vec::new),
        lower_packages_only,
        precompiled,
        #[cfg(feature = "ide")]
        ide: matches!(mode, Mode::Analyze | Mode::Fix).then(Vec::new),
        cache,
        watchers: plugins::Watchers::default(),
        projectors: Vec::new(),
        head_catalog: Arc::clone(std_head_catalog_arc()),
        preloaded_plugins: HashMap::new(),
        plugin_metadata: HashMap::new(),
        plugin_attributes: Arc::from([]),
        privates: target_override.map_or_default(|o| o.external_privates.clone()),
        repl_private_access: target_override.map_or_default(|o| o.repl_private_access.clone()),
        mode,
        selected_roots: HashSet::new(),
        all_contracted: HashSet::new(),
        verified_contracts: Vec::new(),
    };
    loader.init_plugin_metadata();
    let mut roots: Vec<(Root, PathBuf)> = roots
        .iter()
        .map(|p| (loader.root_of(&normalize(p)), normalize(p)))
        .collect();
    sort_unstable_dyn(&mut roots, &mut |a, b| a.cmp(b));
    roots.dedup();
    roots.retain(|(root, path)| !(matches!(root, Root::Source) && loader.built_in_own(path)));
    loader.selected_roots = roots.iter().map(|(_, path)| path.clone()).collect();
    for (_, path) in roots {
        if let Err(err) = loader.load(&path) {
            let message = format!("cannot read `{}`: {err}", loader.host.display(&path));
            let diagnostic = Diagnostic::new(codes::P001, Severity::Error, message);
            loader.diagnostics.push(diagnostic);
        }
    }
    loader.load_runners();
    let edges = loader.load_imports();
    loader.import_cycles(&edges);
    loader.expand_plugins();
    #[cfg(not(target_arch = "wasm32"))]
    if (loader.lowered.is_none() || loader.lower_packages_only)
        && target::has_own_export_attrs(&loader.modules, loader.sources)
    {
        loader.lowered.get_or_insert_with(Vec::new);
        loader.lower_packages_only = false;
    }
    loader.size_lowered();
    let interfaces = loader.resolve_all(&edges);
    if let Some(cache) = &mut loader.cache {
        // modules no longer loaded are dropped
        cache.retain_loaded(&loader.modules);
    }
    // Validate `@when` tag names on every loaded and cached module against the vocabulary.
    for m in &loader.modules {
        if let Some((cond, span)) = m.syntax.header.as_ref().and_then(|h| h.when.as_ref()) {
            let text = &loader.sources.get(span.file).text;
            environment::validate_module_when(
                cond,
                Some(*span),
                Some(text),
                &env_ctx,
                &mut loader.diagnostics,
            );
        }
    }
    #[cfg(not(target_arch = "wasm32"))]
    for iface in loader.from_packages.values() {
        if let Some(cond) = &iface.when {
            environment::validate_module_when(cond, None, None, &env_ctx, &mut loader.diagnostics);
        }
    }
    loader.check_entry(&interfaces, library_target);
    let failed = loader
        .diagnostics
        .iter()
        .any(|d| d.severity == Severity::Error);
    let mut compiled =
        output::collect_compiled(loader.lowered.take(), failed, interfaces, &loader.modules);
    let fresh = loader.finish_packages(
        &mut compiled,
        !check_only || environment_preflight,
        saved.is_some() && !failed,
    );
    #[cfg(not(target_arch = "wasm32"))]
    checking::relocate_inline_importers(&mut compiled);
    let privates = &loader.privates;
    let places: Vec<usize> = (0..compiled.len()).collect();
    let exported = parallel(&places, |i| {
        let c = &compiled[i];
        // the code of a module with a loaded test companion exports to it all
        // it declares; a build never loads a companion, nor makes this code
        let mut exports = ir::exports(&c.ir, privates.get(&c.name).unwrap_or(&c.interface));
        exports.host.clone_from(&c.ir.exports.host);
        exports.no_alloc.clone_from(&c.ir.exports.no_alloc);
        #[cfg(not(target_arch = "wasm32"))]
        ir::keep_lowered_evidence(&mut exports, &c.ir);
        exports
    });
    for (c, exports) in compiled.iter_mut().zip(exported) {
        if exports != c.ir.exports {
            let cache = loader.cache.as_deref_mut();
            ModuleCache::edit_ir(cache, &c.path, &mut c.ir, |ir| ir.exports = exports);
        }
    }
    // a module's package names the tags of its constructors: its source
    // package, else the project's
    #[cfg(feature = "native-project")]
    {
        let own = project.filter(|_| !compiled.is_empty());
        let own = own.and_then(|p| project_name(host, p));
        for c in &mut compiled {
            let package = c.package.clone().or_else(|| own.clone());
            if package != c.ir.package {
                let cache = loader.cache.as_deref_mut();
                ModuleCache::edit_ir(cache, &c.path, &mut c.ir, |ir| ir.package = package);
            }
        }
    }
    let mut diagnostics = loader.reported();
    #[cfg(feature = "ide")]
    let analyzed = loader.ide.take().unwrap_or_default();
    #[cfg(all(feature = "ide", feature = "native-project"))]
    let ide_packages = ide::collect_packages(&loader, mode == Mode::Analyze);
    #[cfg(feature = "ide")]
    let ide_plugin_attributes = Arc::clone(&loader.plugin_attributes);
    #[cfg(feature = "native-project")]
    let provenance_records = provenance::collect_records(&loader, &compiled);
    drop(loader);
    #[cfg(not(target_arch = "wasm32"))]
    let native_overrides = env_ctx.native_overrides().clone();
    #[cfg(not(target_arch = "wasm32"))]
    let known_backends = env_ctx.backends;
    #[cfg(not(target_arch = "wasm32"))]
    let fallback_backend_id = env_ctx.foreign_backend.backend_id.clone();
    let compilation = Compilation {
        modules: compiled,
        libraries,
        #[cfg(feature = "native-project")]
        target_dependencies,
        #[cfg(feature = "native-project")]
        provenance_records,
        #[cfg(not(target_arch = "wasm32"))]
        package_when,
        #[cfg(not(target_arch = "wasm32"))]
        own_package_when,
        #[cfg(not(target_arch = "wasm32"))]
        native_overrides: Some(native_overrides),
        #[cfg(not(target_arch = "wasm32"))]
        environment: env_ctx.resolved,
    };
    #[cfg(not(target_arch = "wasm32"))]
    if let Some(resolved) = compilation.environment.as_ref() {
        target::check_environment(
            host,
            &compilation,
            project,
            target_override,
            stages_by_class,
            library_target,
            resolved,
            &known_backends,
            sources,
            &mut diagnostics,
        );
    } else if !target_override.is_some_and(|o| o.skip_backend_check_target)
        && !diagnostics.iter().any(|d| d.severity == Severity::Error)
    {
        target::validate_official_exports(&compilation, &fallback_backend_id, &mut diagnostics);
    }
    own::show_paths(&mut diagnostics);
    // by path, not by load order, which follows the order of imports
    sort_dyn(&mut diagnostics, &mut |a, b| {
        let key = |d: &Diagnostic| {
            (
                d.span.is_none(),
                d.span.map(|s| (&sources.get(s.file).path, s.start, s.end)),
            )
        };
        key(a).cmp(&key(b))
    });
    Output {
        diagnostics,
        compilation,
        fresh,
        #[cfg(feature = "ide")]
        analyzed,
        #[cfg(all(feature = "ide", feature = "native-project"))]
        ide_packages,
        #[cfg(feature = "ide")]
        foreign_backend: ide_foreign_backend,
        #[cfg(feature = "ide")]
        plugin_attributes: ide_plugin_attributes,
    }
}
