//! Checking the loaded modules: each after the modules it imports, those
//! of one level of the import graph in parallel, reusing what a
//! [`ModuleCache`] kept of earlier runs.

use std::borrow::Cow;
use std::collections::{BTreeMap, HashMap, HashSet};
#[cfg(feature = "native-project")]
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::ptr;
use std::slice;
use std::sync::Arc;

#[cfg(feature = "native-project")]
use flick_backend_go::{foreign_meta as go_foreign_meta, inline as go_inline};
#[cfg(feature = "native-js")]
use flick_backend_js::{foreign_meta as js_foreign_meta, inline as js_inline};
#[cfg(feature = "native-project")]
use serde::{Deserialize, Serialize};
use tracing::debug;

#[cfg(feature = "ide")]
use super::Analyzed;
use super::Lowered;
use super::plugins::Watching;
use super::precompiled::Precompiled;
use super::{
    BindingOrigin, CalleeOrigin, Loaded, Loader, Root, StaticArgument, StaticCapture, Virtual,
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
use crate::parallel::parallel;
use crate::plugin::calls as plugin_calls;
use crate::plugin::expansion::Expansion;
use crate::plugin::first_party;
use crate::project::builtins::builtin_modules_of;
#[cfg(feature = "native-project")]
use crate::project::cache::Key as Hashed;
use crate::project::config::{Checked, Config};
use crate::project::{COMPANIONS, Project, companion_of};
use crate::resolve::{self, Interface, ModuleSyntax};
use crate::resolve::{Header, Import, Item, ItemKind};
use crate::sort::{sort_str_pairs, sort_strings, sort_unstable_dyn};
use crate::source::Span;
use crate::source::{FileId, SourceMap};
use crate::syntax::cst::{Element, Node};
use crate::syntax::{HeadCatalog, Parse, kind::SyntaxKind as K, literal::string_value, when};
use crate::types;

include!("checking_file.rs");

#[cfg(test)]
mod declaration_reference_tests;
mod graph;
mod proof_reads;
mod reads;
use proof_reads::ProofReads;
mod trace;
use trace::{Observation, Recorder, Trace, View};

pub(super) use graph::levels;

/// The output of checking each module in earlier runs, reused while the
/// module's text, the interfaces of its imports and the configuration stay
/// the same.
#[derive(Default)]
pub struct ModuleCache {
    #[cfg(not(target_arch = "wasm32"))]
    proof_search: Option<(PathBuf, types::ProofSearchRequest)>,
    entries: HashMap<PathBuf, (Key, Output, MemoryReads)>,
    /// One comparison key per package module, shared by its importers and
    /// by additional lookups (e.g. the modules re-exported by Std.Prelude).
    package_keys: BTreeMap<String, Arc<Interface>>,
    /// What plugins gave in earlier runs: decoded call results, hole scans, and built expansions.
    #[cfg(feature = "native-project")]
    pub(super) plugins: super::plugins::PluginCache,
    /// The parse of each module, its file, text, and active head catalog.
    parses: HashMap<PathBuf, (FileId, String, Arc<HeadCatalog>, Parsed)>,
    /// Where a host keeps modules between processes. A cache with one
    /// serves a single run and keeps nothing in memory: no later run of
    /// the process reads it.
    #[cfg(feature = "native-project")]
    store: Option<ModuleStore>,
    /// What the last run did with each module, by name, when asked to
    /// explain: comparing a whole key again on each miss is no work an
    /// editor's run should do for nothing.
    reasons: Vec<(String, Reason)>,
    explain: bool,
    /// Whether editor runs keep lowered IR in `entries` for a subsequent
    /// `analyze_rt_with` on the same revision.
    pub(super) keep_ir: bool,
    /// A mutation for tests: reuse a module whose own text is unchanged,
    /// whatever its imports became, which a replay against a run without
    /// a cache must catch.
    #[cfg(test)]
    pub(super) stale: bool,
}

type Parsed = (Arc<Parse>, Arc<ModuleSyntax>);
type ContractView = (
    BTreeMap<String, Interface>,
    Vec<(types::Type, types::Dict)>,
    Vec<Diagnostic>,
);

impl ModuleCache {
    /// A private analysis cache for one explicitly requested proof search.
    #[cfg(not(target_arch = "wasm32"))]
    pub fn for_proof_search(path: PathBuf, request: types::ProofSearchRequest) -> Self {
        Self {
            proof_search: Some((path, request)),
            ..Self::default()
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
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

    /// Whether later runs keep lowered IR in memory so a following
    /// [`super::analyze_rt_with`] reuses it without re-checking or re-lowering.
    pub fn keep_ir(&mut self, keep: bool) {
        self.keep_ir = keep;
    }

    /// Drops the modules a run no longer loaded.
    pub(super) fn retain_loaded(&mut self, modules: &[Loaded]) {
        let paths: HashSet<&Path> = modules.iter().map(|m| m.path.as_path()).collect();
        self.entries
            .retain(|path, _| paths.contains(path.as_path()));
        self.parses.retain(|path, _| paths.contains(path.as_path()));
        #[cfg(feature = "native-project")]
        self.plugins.retain_loaded(&paths);
    }

    #[cfg(all(test, feature = "ide"))]
    pub(super) fn cached_paths(&self) -> (HashSet<&Path>, HashSet<&Path>) {
        (
            self.entries.keys().map(PathBuf::as_path).collect(),
            self.parses.keys().map(PathBuf::as_path).collect(),
        )
    }

    /// The parse kept of `path`, if it is of this file, text, and head catalog.
    pub(super) fn parsed(
        &self,
        path: &Path,
        file: FileId,
        text: &str,
        catalog: &HeadCatalog,
    ) -> Option<Parsed> {
        self.parses
            .get(path)
            .filter(|(kept, kept_text, kept_catalog, _)| {
                *kept == file && kept_text == text && kept_catalog.as_ref() == catalog
            })
            .map(|(_, _, _, parsed)| parsed.clone())
    }

    /// Applies `edit` to `ir`, the run's IR of the module at `path`. When
    /// `cache` keeps that same IR, it is edited in place, not copied, and
    /// the cache keeps the edited one; `edit` must then leave IR it already
    /// edited as it is, so a later run that reuses it sees the same IR.
    pub(super) fn edit_ir(
        cache: Option<&mut Self>,
        path: &Path,
        ir: &mut Arc<ir::Module>,
        edit: impl FnOnce(&mut ir::Module),
    ) {
        let kept = (cache.and_then(|cache| cache.entries.get_mut(path)))
            .map(|(_, output, _)| &mut output.ir)
            .filter(|kept| kept.as_ref().is_some_and(|kept| Arc::ptr_eq(kept, ir)));
        let Some(kept) = kept else {
            return edit(Arc::make_mut(ir));
        };
        // the cache's reference goes first, so `make_mut` finds `ir` unshared
        *kept = None;
        edit(Arc::make_mut(ir));
        *kept = Some(Arc::clone(ir));
    }

    pub(super) fn keep_parsed(
        &mut self,
        path: &Path,
        file: FileId,
        text: &str,
        catalog: Arc<HeadCatalog>,
        parsed: Parsed,
    ) {
        #[cfg(feature = "native-project")]
        if self.store.is_some() {
            return;
        }
        let entry = (file, text.to_owned(), catalog, parsed);
        self.parses.insert(path.to_path_buf(), entry);
    }
}

#[derive(PartialEq)]
struct Key {
    file: FileId,
    text: String,
    /// The effective configuration, including programmatically supplied values.
    config: Option<Config>,
    /// The official packages whose built-in modules it sees.
    packages: Option<Vec<&'static str>>,
    /// The digest of the world's implicit packages: the providers and the
    /// role table the module is checked against, which a host serving
    /// projects of several worlds tells apart.
    world: Option<u64>,
    #[cfg(not(target_arch = "wasm32"))]
    foreign_backend: types::ForeignBackendSpec,
    #[cfg(not(target_arch = "wasm32"))]
    validate_foreign_metadata: bool,
    #[cfg(not(target_arch = "wasm32"))]
    native_overrides: types::NativeOverrideEnv,
    lower: bool,
    stages_by_class: bool,
    /// An editor's entry, without the IR, is none a build reads.
    cached_ir: CachedIr,
    /// Each import's interface, without where its names are declared and
    /// their docs, which checking does not read, and whether it is a module
    /// of the project.
    imports: Vec<(Option<Arc<Interface>>, bool)>,
    virtual_contracts: Vec<Option<Arc<Interface>>>,
    virtual_capture: Option<StaticCapture>,
    /// What tells the watching plugins apart: a module without blocks is
    /// checked again when one of them changes.
    watching: Vec<String>,
    /// Active validated plugin-declared custom `@attributes`.
    plugin_attributes: Arc<[types::PluginAttribute]>,
}

impl Loader<'_> {
    /// Resolves every module after the modules it imports; an import that
    /// closes a cycle sees no interface. Without cycles, the modules of one
    /// level of the import graph are checked in parallel.
    pub(super) fn resolve_all(&mut self, edges: &[Vec<usize>]) -> Vec<Option<Interface>> {
        let mut known = Known {
            interfaces: vec![None; self.modules.len()],
            comparable: vec![None; self.modules.len()],
            digests: vec![None; self.modules.len()],
        };
        if let Some(cache) = &mut self.cache {
            cache.reasons.clear();
            cache.refresh_package_keys(&self.from_packages);
        }
        let Some(levels) = levels(edges) else {
            let mut visiting = vec![false; self.modules.len()];
            for i in 0..self.modules.len() {
                self.resolve_one(i, edges, &mut known, &mut visiting);
            }
            return known.interfaces;
        };
        for level in levels {
            let checking = self.checking();
            let outputs = parallel(&level, |i| {
                checking.module(i, &known.interfaces, &known.comparable, &known.digests)
            });
            for (i, output) in level.into_iter().zip(outputs) {
                self.apply(i, output, &mut known);
            }
        }
        known.interfaces
    }

    fn resolve_one(
        &mut self,
        i: usize,
        edges: &[Vec<usize>],
        known: &mut Known,
        visiting: &mut Vec<bool>,
    ) {
        if known.interfaces[i].is_some() || visiting[i] {
            return;
        }
        visiting[i] = true;
        for &j in &edges[i] {
            self.resolve_one(j, edges, known, visiting);
        }
        let output =
            self.checking()
                .module(i, &known.interfaces, &known.comparable, &known.digests);
        self.apply(i, output, known);
        visiting[i] = false;
    }

    fn checking(&self) -> Checking<'_> {
        Checking {
            modules: &self.modules,
            sources: self.sources,
            by_name: &self.by_name,
            from_packages: &self.from_packages,
            project: self.project,
            watching: &self.watchers.plugins,
            watched: &self.watchers.watched,
            plugin_attributes: &self.plugin_attributes,
            stages_by_class: self.stages_by_class,
            env_ctx: self.env_ctx,
            #[cfg(not(target_arch = "wasm32"))]
            package_when: self.package_when,
            #[cfg(not(target_arch = "wasm32"))]
            own_package_when: self.own_package_when,
            lowered: self.lowered.as_deref().unwrap_or(&[]),
            #[cfg(all(feature = "ide", not(target_arch = "wasm32")))]
            observe_proofs: self.ide.is_some(),
            proving: self.modules.iter().any(Loaded::has_proofs) || self.has_selected_contracts(),
            prove_contracts: self.prove_contracts,
            selected: self.prove_contracts.then_some(&self.selected_roots),
            all_contracted: &self.all_contracted,
            verified_contracts: &self.verified_contracts,
            // a failed import leaves names unresolved, and the build fails anyway;
            // during proving, clean helper modules still lower so one failed
            // contract does not cascade spurious `T082` into unrelated modules
            lower: self.lowered.is_some()
                && (self.prove_contracts
                    || self.modules.iter().any(Loaded::has_proofs)
                    || !self
                        .diagnostics
                        .iter()
                        .any(|d| d.severity == Severity::Error)),
            // an editor's run drops IR unless a selected target/environment needs
            // it for reachable-use preflight (which needs no IR types); a check
            // or build keeps full typed IR
            #[cfg(feature = "ide")]
            cached_ir: if self.ide.is_some() {
                if self.cache.as_ref().is_some_and(|c| c.keep_ir) {
                    CachedIr::Kept
                } else if self.project.is_none_or(|p| !p.config.has_selected_target()) {
                    CachedIr::Dropped
                } else {
                    CachedIr::Untyped
                }
            } else {
                CachedIr::Kept
            },
            #[cfg(not(feature = "ide"))]
            cached_ir: CachedIr::Kept,
            lower_packages_only: self.lower_packages_only,
            precompiled: &self.precompiled,
            cache: self.cache.as_deref(),
            privates: &self.privates,
            repl_private_access: &self.repl_private_access,
        }
    }

    fn apply(&mut self, i: usize, (mut output, key, digest, reason): Outcome, known: &mut Known) {
        // the package of a module is where the run found it, not its source
        if let Root::Package(package) = &self.modules[i].root {
            output.exported.package = Some(package.clone());
            output.interface.package = Some(package.clone());
        }
        known.digests[i] = digest;
        self.keep_private_view(i, &output);
        if let Some(cache) = &mut self.cache
            && cache.explain
            && self.modules[i].scope_of.is_none()
        {
            cache.reasons.push((self.modules[i].name.clone(), reason));
        }
        if let (Some(cache), Some((key, reads))) = (&mut self.cache, key) {
            known.comparable[i] = Some(comparable_copy(&output.exported));
            cache
                .entries
                .insert(self.modules[i].path.clone(), (key, output.clone(), reads));
        }
        self.packaged_qualifiers(i, &mut output.diagnostics);
        // a derive of an undeclared package said it first, of the class's module
        let said = |d: &Diagnostic| {
            d.code == codes::R021
                && (self.diagnostics.iter()).any(|e| e.code == d.code && e.span == d.span)
        };
        output.diagnostics.retain(|d| !said(d));
        self.provider_rules(i, &mut output.diagnostics);
        self.diagnostics.extend(output.diagnostics);
        if i < self.verified_contracts.len() {
            self.verified_contracts[i] = output.contracts;
        }
        if let (Some(lowered), Some(ir)) = (&mut self.lowered, output.ir) {
            lowered[i] = Some((ir, output.declarations, output.proofs));
        }
        #[cfg(feature = "ide")]
        if let Some(ide) = &mut self.ide
            && self.modules[i].scope_of.is_none()
        {
            ide.push(Analyzed::new(
                &self.modules[i],
                output.typing,
                output.interface,
            ));
            ide.extend(output.inline_ide);
        }
        known.interfaces[i] = Some(output.exported);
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

/// What the modules checked so far show their importers.
struct Known {
    interfaces: Vec<Option<Interface>>,
    /// Each one as a cache key compares it, one copy for all its importers;
    /// only with a cache.
    comparable: Vec<Option<Arc<Interface>>>,
    /// The digest of each one that importers' keys in a store take; only
    /// with a store.
    digests: Vec<Option<String>>,
}

/// A module's output, the key to keep it by in memory, the digest its
/// importers' keys in a store take, and why it was checked or reused.
type MemoryReads = Trace<Observation<Arc<Interface>>>;
type Outcome = (Output, Option<(Key, MemoryReads)>, Option<String>, Reason);

/// What checking a module reads of the loader; shared by parallel checks.
#[allow(clippy::struct_excessive_bools, reason = "one per way a run checks")]
struct Checking<'a> {
    modules: &'a [Loaded],
    sources: &'a SourceMap,
    by_name: &'a BTreeMap<String, usize>,
    from_packages: &'a BTreeMap<String, Interface>,
    project: Option<&'a Project>,
    stages_by_class: bool,
    env_ctx: &'a super::environment::EnvironmentContext,
    #[cfg(not(target_arch = "wasm32"))]
    package_when: &'a BTreeMap<String, String>,
    #[cfg(not(target_arch = "wasm32"))]
    own_package_when: Option<&'a str>,
    lower: bool,
    /// The IR of the modules checked before this level, which proofs read.
    lowered: &'a [Option<Lowered>],
    #[cfg(all(feature = "ide", not(target_arch = "wasm32")))]
    observe_proofs: bool,
    /// The run has proofs or selected contracts: its modules keep their IR for them.
    proving: bool,
    /// Whether this run verifies contracts (`Mode::Prove` / `prove_file`).
    prove_contracts: bool,
    /// When `Some`, only modules whose normalized path is in this set have
    /// their contracts verified.
    selected: Option<&'a HashSet<PathBuf>>,
    /// Every `(module, name)` declared with a contract across all loaded modules.
    all_contracted: &'a HashSet<(String, String)>,
    /// Verified contracts produced per module earlier in this run.
    verified_contracts: &'a [Vec<ir::ProvenContract>],
    cached_ir: CachedIr,
    lower_packages_only: bool,
    precompiled: &'a Precompiled,
    cache: Option<&'a ModuleCache>,
    /// The plugins that watch names of every module.
    watching: &'a [super::plugins::Watching],
    /// Every name they watch, which the checker collects.
    watched: &'a types::Watched,
    /// Active validated plugin-declared custom `@attributes`.
    plugin_attributes: &'a Arc<[types::PluginAttribute]>,
    /// What each test companion sees of its module, by the module's name.
    privates: &'a BTreeMap<String, Interface>,
    /// Per-REPL-module private-view grants (`repl_module -> focused_module`).
    repl_private_access: &'a BTreeMap<String, String>,
}

include!("checking_cache.rs");
include!("checking_core.rs");
include!("checking_reasons.rs");
include!("checking_contracts.rs");
include!("checking_certificates.rs");
include!("checking_lexical.rs");

include!("checking_inline.rs");
include!("checking_relocate.rs");
include!("checking_relocate_types.rs");
include!("checking_relocate_decls.rs");
#[cfg(feature = "native-project")]
include!("checking_stored.rs");
include!("checking_companions.rs");
include!("checking_output.rs");
