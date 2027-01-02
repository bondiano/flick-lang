//! Checking the loaded modules: each once those it imports are done, as many
//! at once as there are cores, reusing what a [`ModuleCache`] kept of earlier
//! runs.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::slice;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

#[cfg(feature = "native-project")]
use flick_backend_go::{foreign_meta as go_foreign_meta, inline as go_inline};
#[cfg(feature = "native-js")]
use flick_backend_js::{foreign_meta as js_foreign_meta, inline as js_inline};
use tracing::debug;

#[cfg(feature = "ide")]
use super::Analyzed;
#[cfg(feature = "native-project")]
use super::outlines::Outlines;
use super::plugins::{Projecting, Watching};
use super::precompiled::Precompiled;
use super::shared::Shared;
use super::tree::Tree;
use super::{
    BindingOrigin, CalleeOrigin, LexicalScope, Loaded, Root, StaticArgument, StaticCapture,
    StaticMember, Virtual,
};
use crate::clock::{micros, timed};
#[cfg(any(feature = "native-js", feature = "native-project"))]
use crate::diagnostics::Code;
use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::iface::{Decl, Namespace, certificates, closed};
#[cfg(feature = "native-project")]
use crate::iface::{IFACE_VERSION, ModuleTemplate};
use crate::implicit_packages::{STD, moved_to};
use crate::ir;
use crate::plugin::calls as plugin_calls;
use crate::plugin::expansion::Expansion;
use crate::plugin::{first_party, metadata as plugin_metadata};
use crate::project::builtins::builtin_modules_of;
use crate::project::config::Checked;
use crate::project::{COMPANIONS, Project, ReplSchemes, companion_of};
#[cfg(feature = "native-project")]
use crate::query::Values;
use crate::query::{Fingerprint, Gave, Graph, Ran};
use crate::resolve::{self, Interface, ModuleSyntax};
use crate::resolve::{Header, Import, Item, ItemKind};
use crate::sort::{sort_str_pairs, sort_strings, sort_unstable_dyn};
use crate::source::Span;
use crate::source::{FileId, SourceFile, SourceMap};
use crate::syntax::cst::{Element, Node};
use crate::syntax::{HeadCatalog, Parse, kind::SyntaxKind as K, literal::string_value, when};
use crate::types;

include!("checking_file.rs");

#[cfg(feature = "native-project")]
mod clear;
#[cfg(test)]
mod declaration_reference_tests;
#[cfg(feature = "native-project")]
mod deps;
mod facts;
mod graph;
mod look;
mod order;
mod queries;
mod reads;
#[cfg(feature = "native-project")]
mod report;
mod run;
mod schedule;
#[cfg(feature = "native-project")]
mod shared_packages;
#[cfg(feature = "native-project")]
mod stored;
mod world;

#[cfg(feature = "native-project")]
pub use deps::{Asked, Dependencies, dependencies};
#[cfg(feature = "native-project")]
pub(super) use facts::exported_digest;
pub(super) use graph::levels;
use look::{Known, Look, Plain};
use queries::Kept;
#[cfg(feature = "native-project")]
pub use report::{CheckReport, InterfaceChange, QueryCount, Question, Renewed};
use run::Whole;
#[cfg(feature = "native-project")]
pub use shared_packages::PACKAGE_GRAPH;
#[cfg(all(test, feature = "native-project"))]
pub(super) use stored::Saved;
#[cfg(feature = "native-project")]
pub use stored::{ModuleStore, graphs_of};

/// The output of checking each module in earlier runs, reused while the
/// module's text, the interfaces of its imports and the configuration stay
/// the same.
#[derive(Default)]
pub struct ModuleCache {
    /// The live imports of each synthetic phrase during a REPL check.
    pub(crate) repl_imports: BTreeMap<String, ReplSchemes>,
    #[cfg(not(slim))]
    proof_search: Option<(PathBuf, types::ProofSearchRequest)>,
    /// What earlier runs found of each module, with what they read for it.
    graph: Graph,
    /// What plugins gave in earlier runs: decoded call results, hole scans, and built expansions.
    #[cfg(feature = "native-project")]
    pub(super) plugins: super::plugins::PluginCache,
    /// The parse of each module, its file, text, the text's fingerprint, and
    /// active head catalog.
    parses: HashMap<PathBuf, (FileId, String, Fingerprint, Arc<HeadCatalog>, Parsed)>,
    /// The outlines of the store, under their name, once a run asked for one.
    #[cfg(feature = "native-project")]
    outlines: Option<(String, Outlines)>,
    /// Where a host keeps modules between processes. A cache with one
    /// serves a single run and keeps nothing in memory: no later run of
    /// the process reads it.
    #[cfg(feature = "native-project")]
    store: Option<ModuleStore>,
    /// What the last run did with each module, by name, when asked to
    /// explain: comparing a whole key again on each miss is no work an
    /// editor's run should do for nothing.
    reasons: Vec<(String, Reason)>,
    #[cfg(feature = "native-project")]
    report: Option<CheckReport>,
    explain: bool,
    /// Set while a run works, it ends that run early.
    stop: Option<Arc<AtomicBool>>,
    /// Whether editor runs keep lowered IR for a subsequent
    /// `analyze_rt_with` on the same revision.
    pub(super) keep_ir: bool,
    #[cfg(test)]
    pub(super) shown: Shown,
    /// Sets `stop` when a run comes to check this module.
    #[cfg(test)]
    pub(super) stops_at: Option<PathBuf>,
}

/// What a test has the checks see of other modules.
#[cfg(test)]
#[derive(Default, PartialEq, Eq)]
pub(super) enum Shown {
    #[default]
    All,
    /// All, but unrecorded: a module is reused whatever its imports became,
    /// which a comparison with a run without a cache must catch.
    Unrecorded,
    /// Of the values only those a module names, which is what it depends on:
    /// it must check as if it saw them all.
    Named,
}

type Parsed = (Arc<Tree>, Arc<ModuleSyntax>);
type ContractView = (
    BTreeMap<String, Interface>,
    Vec<(types::Type, types::Dict)>,
    Vec<Diagnostic>,
);

impl ModuleCache {
    /// A private analysis cache for one explicitly requested proof search.
    #[cfg(not(slim))]
    pub fn for_proof_search(path: PathBuf, request: types::ProofSearchRequest) -> Self {
        Self {
            proof_search: Some((path, request)),
            ..Self::default()
        }
    }

    #[cfg(not(slim))]
    fn proof_search(&self, path: &Path) -> Option<&types::ProofSearchRequest> {
        let (target, request) = self.proof_search.as_ref()?;
        (target == path
            || path
                .canonicalize()
                .is_ok_and(|canonical| canonical == *target))
        .then_some(request)
    }

    /// A cache of one run that takes the modules `store` kept and gives it
    /// those it checks.
    #[cfg(feature = "native-project")]
    pub fn stored(store: ModuleStore) -> Self {
        Self {
            store: Some(store),
            ..Self::default()
        }
    }

    /// Whether its runs ask what any other asks: not for one proof search.
    #[cfg_attr(slim, allow(clippy::unused_self))]
    fn asks_as_others(&self) -> bool {
        #[cfg(not(slim))]
        return self.proof_search.is_none();
        #[cfg(slim)]
        true
    }

    #[cfg_attr(not(feature = "native-project"), allow(clippy::unused_self))]
    fn stores(&self) -> bool {
        #[cfg(feature = "native-project")]
        return self.store.is_some();
        #[cfg(not(feature = "native-project"))]
        false
    }

    /// Later runs end soon after `stop` is set, at the next module or the next
    /// question about one. What such a run gives is for nobody, yet the
    /// checks it finished serve the runs after it.
    pub fn stop_by(&mut self, stop: Option<Arc<AtomicBool>>) {
        self.stop = stop;
    }

    /// Whether later runs keep lowered IR in memory so a following
    /// [`super::analyze_rt_with`] reuses it without re-checking or re-lowering.
    pub fn keep_ir(&mut self, keep: bool) {
        self.keep_ir = keep;
    }

    #[cfg(not(slim))]
    pub fn keeps_ir(&self) -> bool {
        self.keep_ir
    }

    /// Drops the modules a run no longer loaded, and gives the store what the
    /// run found in the texts of the others.
    pub(super) fn retain_loaded(&mut self, modules: &[Loaded]) {
        let paths: HashSet<&Path> = modules.iter().map(|m| m.path.as_path()).collect();
        let keys: HashSet<String> = modules.iter().map(look::path_key).collect();
        self.graph
            .retain(|query, key| !queries::by_path(query) || keys.contains(key));
        self.parses.retain(|path, _| paths.contains(path.as_path()));
        #[cfg(feature = "native-project")]
        self.plugins.retain_loaded(&paths);
        #[cfg(feature = "native-project")]
        if let (Some(store), Some((name, outlines))) = (&self.store, &self.outlines)
            && let Some(outlines) = outlines.save()
        {
            (store.save)(name, &outlines);
        }
    }

    #[cfg(all(test, feature = "ide"))]
    pub(super) fn cached_paths(&self) -> (HashSet<PathBuf>, HashSet<PathBuf>) {
        let checked = self.graph.keys_of(queries::CHECKED);
        (
            checked.into_iter().map(PathBuf::from).collect(),
            self.parses.keys().cloned().collect(),
        )
    }

    /// The modules whose interfaces the last check of the module at `path`
    /// read, in order.
    #[cfg(all(test, feature = "ide"))]
    pub(super) fn interfaces_read(&self, path: &str) -> Vec<String> {
        let reads = self
            .graph
            .reads_of(queries::CHECKED, path)
            .expect("a checked module");
        (reads.into_iter())
            .filter(|(query, _)| query == "exported" || query == "named")
            .map(|(_, key)| key.rsplit(facts::SEP).next().unwrap_or(&key).to_owned())
            .collect()
    }

    /// The parse kept for the module at `path`.
    #[cfg(all(test, feature = "ide", feature = "native-project"))]
    pub(super) fn parse_of(&self, path: &str) -> Option<Arc<Tree>> {
        let (.., (tree, _)) = self.parses.get(Path::new(path))?;
        Some(Arc::clone(tree))
    }

    /// The parse kept of `path`, if it is of this file, text, and head
    /// catalog; of a store, the outline that the project at `root` has of the
    /// text.
    #[cfg_attr(not(feature = "native-project"), expect(unused_variables))]
    pub(super) fn parsed(
        &mut self,
        path: &Path,
        file: FileId,
        source: &SourceFile,
        catalog: &Arc<HeadCatalog>,
        root: Option<&Path>,
    ) -> Option<Parsed> {
        #[cfg(feature = "native-project")]
        if let Some(store) = &self.store {
            let root = root?.to_string_lossy();
            let (_, outlines) = self.outlines.get_or_insert_with(|| {
                let name = Outlines::name(&store.salt, &root, catalog);
                let saved = (store.load)(&name).map_or_default(|saved| Outlines::restore(&saved));
                (name, saved)
            });
            let (tree, syntax) =
                outlines.take(Fingerprint::of_source(source), &source.text, file, catalog)?;
            return Some((Arc::new(tree), Arc::new(syntax)));
        }
        let (kept, text, of, kept_catalog, parsed) = self.parses.get(path)?;
        if *kept != file || *text != source.text || kept_catalog != catalog {
            return None;
        }
        source.digest(|_| of.0);
        Some(parsed.clone())
    }

    pub(super) fn keep_parsed(
        &mut self,
        path: &Path,
        file: FileId,
        source: &SourceFile,
        catalog: Arc<HeadCatalog>,
        parsed: Parsed,
    ) {
        let of = Fingerprint::of_source(source);
        #[cfg(feature = "native-project")]
        if self.store.is_some() {
            if let Some((_, outlines)) = &mut self.outlines {
                outlines.add(of, &parsed.0, &parsed.1);
            }
            return;
        }
        let entry = (file, source.text.clone(), of, catalog, parsed);
        self.parses.insert(path.to_path_buf(), entry);
    }
}

impl<'a> Checking<'a> {
    fn repl_imports(&self, loaded: &Loaded) -> Option<&'a ReplSchemes> {
        self.cache?.repl_imports.get(&loaded.name)
    }

    /// Only the importer sees the replacement. Keep the defining module's
    /// source, IR, and the types captured by earlier phrases intact.
    fn imported_interface(&self, loaded: &Loaded, source: &Interface) -> Interface {
        let mut interface = source.clone();
        if let Some(schemes) = self
            .repl_imports(loaded)
            .and_then(|imports| imports.get(&source.module))
        {
            for export in &mut interface.exports {
                if export.entity.namespace == Namespace::Value
                    && let Some(scheme) = schemes.get(&export.entity.name)
                {
                    export.scheme = Some(scheme.clone());
                }
            }
        }
        interface
    }

    /// Resolves, checks and, when asked and clean, lowers `loaded` with what
    /// `look` shows of the modules around it.
    fn module(&self, loaded: &Loaded, look: &dyn Look) -> Output {
        let lookup = |name: &str| {
            let view = self.visible(loaded, look, name)?;
            Some(self.imported_interface(loaded, &view))
        };
        let contracts = |name: &str| look.exported(name).map(|raw| (*raw).clone());
        let lowering = self.lowers(loaded);
        let mut output = self.timed(loaded, look, &lookup, &contracts);
        if loaded.scope_of.is_some() {
            output = lexical_scope_output(output);
        }
        output
            .diagnostics
            .extend(self.namespace_import_errors(loaded, look));
        // the package of a module is where the run found it, not its source
        if let Root::Package(package) = &loaded.root {
            let shared = Arc::ptr_eq(&output.interface, &output.exported);
            Arc::make_mut(&mut output.interface).package = Some(package.clone());
            if shared {
                output.exported = Arc::clone(&output.interface);
            } else {
                Arc::make_mut(&mut output.exported).package = Some(package.clone());
            }
        }
        output.kept = Kept::new(output.ir.take().map(|ir| Arc::unwrap_or_clone(ir).into()));
        output.lowering = lowering;
        output
    }
}

/// What a cached output does with a module's IR: an editor drops it unless
/// reachable-use preflight needs untyped IR; a check or build keeps typed IR.
#[derive(Clone, Copy, PartialEq, Eq)]
enum CachedIr {
    Kept,
    #[cfg(feature = "ide")]
    Untyped,
    Dropped,
}

include!("checking_core.rs");
include!("checking_reasons.rs");
include!("checking_contracts.rs");
include!("checking_certificates.rs");
include!("checking_lexical.rs");

include!("checking_inline.rs");
include!("checking_relocate.rs");
include!("checking_relocate_types.rs");
include!("checking_relocate_decls.rs");
include!("checking_companions.rs");
include!("checking_output.rs");
