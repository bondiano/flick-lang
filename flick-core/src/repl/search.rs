//! Type-directed and fuzzy-name search (`:search [--all] <query>`) over module interfaces.
//!
//! Kept as a pure function over [`Interface`] values so the CLI REPL, the
//! browser/web REPL (`#1027`), and future LSP commands can share one index and
//! ranking engine without terminal or runtime coupling.

mod cache;
mod constraints;
mod fuzzy;
mod matcher;
mod query;
mod query_rows;
mod rows;
#[cfg(test)]
mod tests;
mod unify;

use std::collections::{BTreeSet, HashSet};
use std::fmt::Write as _;
use std::sync::Arc;

use crate::diagnostics::Diagnostic;
use crate::iface::{Entity, Interface};
use crate::sort::sort_dyn;
use crate::source::FileId;
use crate::types::{Type, builtins, show_signature};

use super::Session;

pub use cache::SearchCache;
use constraints::ClassEnv;
use fuzzy::{FuzzyScore, fuzzy_match};
use matcher::{DecomposedSig, decompose_signature, match_signature};
pub use matcher::{MatchDistance, MatchKind};
use query::{ParsedQuery, parse_search_query};

/// Default maximum number of results returned by `:search` without `--all`.
pub const DEFAULT_SEARCH_LIMIT: usize = 20;

/// Result-count cap for `:search`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
pub enum SearchLimit {
    /// Return at most [`DEFAULT_SEARCH_LIMIT`] (20) ranked matches.
    #[default]
    Default,
    /// Return every matching entry (`:search --all`).
    All,
}

impl SearchLimit {
    #[must_use]
    pub const fn max_results(self) -> Option<usize> {
        match self {
            SearchLimit::Default => Some(DEFAULT_SEARCH_LIMIT),
            SearchLimit::All => None,
        }
    }
}

/// Where an indexed module interface came from, used for tie-breaking and display.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ModuleOrigin {
    /// Defined in an earlier REPL phrase (`Repl.P<n>`).
    Session { phrase: usize },
    /// Project module in the current workspace.
    Project,
    /// Implicitly in-scope `Prelude`.
    Prelude,
    /// Standard library module.
    Std,
    /// External dependency package module.
    Dependency,
}

/// One module interface together with its [`ModuleOrigin`].
#[derive(Debug, Clone, Copy)]
pub struct InterfaceSource<'a> {
    pub interface: &'a Interface,
    pub origin: ModuleOrigin,
}

impl<'a> InterfaceSource<'a> {
    #[must_use]
    pub const fn new(interface: &'a Interface, origin: ModuleOrigin) -> Self {
        Self { interface, origin }
    }
}

/// How a single search hit matched the user's query.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SearchHitKind {
    Type(MatchDistance),
    FuzzyName,
}

/// One ranked match returned by [`SearchIndex::search`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SearchHit {
    /// Exposing module name (e.g. `List`, `Prelude`, `Repl.P1`).
    pub module: String,
    /// Exported value/constructor/operation name (e.g. `map`, `show`).
    pub name: String,
    /// Qualified display name (e.g. `List.map`, `show`, `my_fn`).
    pub display_name: String,
    /// Original scheme of the entry.
    pub scheme: Type,
    /// Rendered signature string via [`show_signature`].
    pub signature: String,
    /// Origin of the exposing module.
    pub origin: ModuleOrigin,
    /// Match classification and edit distance.
    pub match_kind: SearchHitKind,
}

/// Outcome of running a search query against a [`SearchIndex`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SearchOutcome {
    /// Ranked matches (truncated to 20 unless [`SearchLimit::All`] was requested).
    pub hits: Vec<SearchHit>,
    /// Total number of matching entries before applying [`SearchLimit`].
    pub total_matches: usize,
    /// Whether the query ran as fuzzy name search rather than type search.
    pub is_name_search: bool,
}

#[derive(Debug, Clone)]
struct IndexedEntry {
    entity: Entity,
    module: String,
    name: String,
    qualified: String,
    name_lower: String,
    qualified_lower: String,
    scheme: Type,
    decomposed: DecomposedSig,
    origin: ModuleOrigin,
}

/// Pure, immutable search index over a set of module interfaces.
#[derive(Debug, Clone, Default)]
pub struct SearchIndex {
    entries: Vec<Arc<IndexedEntry>>,
    known_types: HashSet<String>,
    class_env: ClassEnv,
}

impl SearchIndex {
    /// Builds a [`SearchIndex`] purely from a slice or iterator of [`Interface`]s.
    #[must_use]
    pub fn from_interfaces<'a>(interfaces: impl IntoIterator<Item = &'a Interface>) -> Self {
        let sources = interfaces.into_iter().map(|iface| {
            let origin = infer_origin(&iface.module);
            InterfaceSource::new(iface, origin)
        });
        Self::from_sources(sources)
    }

    /// Builds a [`SearchIndex`] purely from [`InterfaceSource`]s with explicit origins.
    #[must_use]
    pub fn from_sources<'a>(sources: impl IntoIterator<Item = InterfaceSource<'a>>) -> Self {
        cache::build_index_direct(sources)
    }

    /// Number of indexed value/constructor/operation entries.
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` when the index has no entries.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Searches the index for `query` (either a Flick type signature parsed via
    /// `parse_type_at` or a fuzzy name query).
    pub fn search(
        &self,
        query: &str,
        file: FileId,
        limit: SearchLimit,
    ) -> Result<SearchOutcome, Vec<Diagnostic>> {
        match parse_search_query(query, file, &self.known_types)? {
            ParsedQuery::Name(name) => Ok(self.search_by_name(&name, limit)),
            ParsedQuery::Type {
                ty,
                wildcards,
                allow_name_fallback,
            } => {
                let outcome = self.search_by_type(&ty, &wildcards, limit);
                if outcome.hits.is_empty() && allow_name_fallback {
                    return Ok(self.search_by_name(query.trim(), limit));
                }
                Ok(outcome)
            }
        }
    }

    /// Pure type search against an already-constructed query [`Type`].
    #[must_use]
    pub fn search_by_type(
        &self,
        query_ty: &Type,
        wildcards: &BTreeSet<String>,
        limit: SearchLimit,
    ) -> SearchOutcome {
        let decomposed_query = decompose_signature(query_ty);
        let mut scored: Vec<(MatchDistance, &IndexedEntry)> = Vec::new();
        for entry in &self.entries {
            if let Some(dist) = match_signature(
                &entry.decomposed,
                &decomposed_query,
                wildcards,
                &self.class_env,
            ) {
                scored.push((dist, entry.as_ref()));
            }
        }
        sort_dyn(&mut scored, &mut |(d1, e1), (d2, e2)| {
            d1.cmp(d2).then_with(|| tie_break(e1).cmp(&tie_break(e2)))
        });

        let total_matches = scored.len();
        let cap = limit.max_results().unwrap_or(total_matches);
        let hits = scored
            .into_iter()
            .take(cap)
            .map(|(dist, entry)| entry.to_hit(SearchHitKind::Type(dist)))
            .collect();
        SearchOutcome {
            hits,
            total_matches,
            is_name_search: false,
        }
    }

    /// Pure fuzzy name search over the same index.
    #[must_use]
    pub fn search_by_name(&self, query: &str, limit: SearchLimit) -> SearchOutcome {
        let mut scored: Vec<(FuzzyScore, &IndexedEntry)> = Vec::new();
        for entry in &self.entries {
            if let Some(score) = fuzzy_match(query, &entry.name_lower, &entry.qualified_lower) {
                scored.push((score, entry.as_ref()));
            }
        }
        sort_dyn(&mut scored, &mut |(s1, e1), (s2, e2)| {
            s1.cmp(s2).then_with(|| tie_break(e1).cmp(&tie_break(e2)))
        });

        let total_matches = scored.len();
        let cap = limit.max_results().unwrap_or(total_matches);
        let hits = scored
            .into_iter()
            .take(cap)
            .map(|(_, entry)| entry.to_hit(SearchHitKind::FuzzyName))
            .collect();
        SearchOutcome {
            hits,
            total_matches,
            is_name_search: true,
        }
    }
}

/// Formats a [`SearchOutcome`] for terminal / REPL display.
#[must_use]
pub fn format_search_outcome(outcome: &SearchOutcome, query: &str) -> String {
    if outcome.hits.is_empty() {
        return "(no matches)".to_owned();
    }
    let mut out = String::new();
    for (idx, hit) in outcome.hits.iter().enumerate() {
        if idx > 0 {
            out.push('\n');
        }
        let origin_note = match hit.origin {
            ModuleOrigin::Session { phrase } => format!("  -- <repl:{phrase}>"),
            ModuleOrigin::Prelude => "  -- Prelude".to_owned(),
            ModuleOrigin::Project | ModuleOrigin::Std | ModuleOrigin::Dependency => String::new(),
        };
        let rank_note = match hit.match_kind {
            SearchHitKind::Type(dist) => match dist.kind {
                MatchKind::Permutation => "  [permutation]",
                MatchKind::ExtraConstraints => "  [+constraint]",
                MatchKind::Exact | MatchKind::Instantiation => "",
            },
            SearchHitKind::FuzzyName => "",
        };
        let _ = write!(
            out,
            "{} : {}{origin_note}{rank_note}",
            hit.display_name, hit.signature
        );
    }
    if outcome.total_matches > outcome.hits.len() {
        let more = outcome.total_matches - outcome.hits.len();
        let _ = write!(
            out,
            "\n... ({more} more; use `:search --all {}` to show all)",
            query.trim()
        );
    }
    out
}

impl IndexedEntry {
    fn to_hit(&self, match_kind: SearchHitKind) -> SearchHit {
        let display_name = match self.origin {
            ModuleOrigin::Session { .. } | ModuleOrigin::Prelude => self.name.clone(),
            ModuleOrigin::Project | ModuleOrigin::Std | ModuleOrigin::Dependency => {
                self.qualified.clone()
            }
        };
        SearchHit {
            module: self.module.clone(),
            name: self.name.clone(),
            display_name,
            scheme: self.scheme.clone(),
            signature: show_signature(&self.scheme),
            origin: self.origin,
            match_kind,
        }
    }
}

fn tie_break(entry: &IndexedEntry) -> (u8, usize, usize, &str) {
    let bucket = match entry.origin {
        ModuleOrigin::Session { .. } | ModuleOrigin::Project => 0,
        ModuleOrigin::Prelude => 1,
        ModuleOrigin::Std if !entry.module.contains('.') => 2,
        ModuleOrigin::Std | ModuleOrigin::Dependency => 3,
    };
    let mod_depth = entry.module.matches('.').count();
    (
        bucket,
        mod_depth,
        entry.name.len(),
        entry.qualified.as_str(),
    )
}

fn infer_origin(module: &str) -> ModuleOrigin {
    if let Some(phrase) = module
        .strip_prefix("Repl.P")
        .and_then(|rest| rest.parse::<usize>().ok())
    {
        return ModuleOrigin::Session { phrase };
    }
    if module == "Prelude" {
        return ModuleOrigin::Prelude;
    }
    ModuleOrigin::Std
}

impl Session {
    /// Installs or replaces project and dependency interfaces visible to `:search`,
    /// automatically invalidating changed entries in the search index cache.
    pub fn set_extra_interfaces(&mut self, interfaces: Vec<(Interface, ModuleOrigin)>) {
        self.extra_interfaces = interfaces;
    }

    /// Invalidates the cached `:search` index (for example after `:reload`).
    pub fn invalidate_search_cache(&mut self) {
        self.search_cache.clear();
    }

    /// Searches all interfaces visible to this session (std, project modules,
    /// dependencies, and earlier REPL phrases) for a type signature or name.
    pub fn search(
        &mut self,
        query: &str,
        limit: SearchLimit,
    ) -> Result<SearchOutcome, Vec<Diagnostic>> {
        let q = self.next_query_id();
        let file = self.sources.add(format!("repl:search:{q}"), query.trim());
        let mut sources: Vec<InterfaceSource<'_>> = builtins()
            .iter()
            .map(|iface| InterfaceSource::new(iface, infer_origin(&iface.module)))
            .collect();
        for (iface, origin) in &self.extra_interfaces {
            sources.push(InterfaceSource::new(iface, *origin));
        }
        for (idx, phrase) in self.phrases.iter().enumerate() {
            sources.push(InterfaceSource::new(
                &phrase.interface,
                ModuleOrigin::Session { phrase: idx + 1 },
            ));
        }
        let index = self.search_cache.get_or_build(sources);
        index.search(query, file, limit)
    }

    /// Formats `:search [--all] <query>` results for terminal output.
    pub fn search_formatted(
        &mut self,
        query: &str,
        limit: SearchLimit,
    ) -> Result<String, Vec<Diagnostic>> {
        let outcome = self.search(query, limit)?;
        Ok(format_search_outcome(&outcome, query))
    }
}
