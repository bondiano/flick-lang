//! A run of the checks of all modules, and what it takes from each.

#[cfg(feature = "ide")]
use std::iter;
use std::mem;
use std::sync::Arc;
use std::sync::atomic::Ordering;

use super::look::{self, Known, Look, Plain};
use super::queries::{self, Body};
#[cfg(feature = "native-project")]
use super::shared_packages::{self, SharedPackages};
use super::{CachedIr, Checking, Output, private_view, viewed};
use super::{graph, levels};
use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::parallel::parallel;
use crate::project::KeptInterface;
use crate::project::load::shared::Shared;
#[cfg(feature = "ide")]
use crate::project::load::{Analyzed, Mode};
use crate::project::load::{Loaded, Loader};
use crate::query::{Engine, Reads, Stopped};
use crate::resolve::Interface;

impl Loader<'_> {
    /// Checks every module after the modules it imports, those of one level
    /// of the import graph in parallel; an import that closes a cycle sees
    /// no interface. With a cache, only the modules whose reads are others
    /// than in an earlier run.
    pub(in crate::project::load) fn resolve_all(
        &mut self,
        edges: &[Vec<usize>],
        library_target: bool,
    ) -> Resolved {
        let (levels, circular) = match levels(edges) {
            Some(levels) => (levels, false),
            None => (graph::one_by_one(edges), true),
        };
        let mut said = mem::take(&mut self.diagnostics);
        let unloaded = (said.iter())
            .filter(|d| d.severity == Severity::Error)
            .filter_map(|d| d.span.map(|span| span.file))
            .collect();
        let viewed = viewed(&self.modules, &self.repl_private_access);
        let known = Known::new(&self.modules, &levels, unloaded, viewed);
        #[cfg(feature = "native-project")]
        if let Some(cache) = &mut self.cache {
            cache.report = None;
        }
        // the graph of a program has no circles, and one search is no question
        // another run asks
        let mut graph = (self.cache.as_deref_mut())
            .filter(|cache| !circular && cache.asks_as_others())
            .map(|cache| mem::take(&mut cache.graph));
        let checking = self.checking(&known);
        #[cfg(feature = "native-project")]
        let store = (self.cache.as_deref()).and_then(|cache| cache.store.as_ref());
        #[cfg(feature = "native-project")]
        let name = store.and_then(|store| checking.graph_name(store));
        // no later run could take the answers about modules without a project
        #[cfg(feature = "native-project")]
        if store.is_some() && name.is_none() {
            graph = None;
        }
        #[cfg(feature = "native-project")]
        let mut first = None;
        #[cfg(feature = "native-project")]
        if let (Some(store), Some(name), Some(graph)) = (store, &name, &mut graph) {
            *graph = shared_packages::load(store, name).unwrap_or_else(|| {
                let shared = SharedPackages::new(&checking, store, &self.packages);
                let graph = shared.graph(store);
                first = Some(shared);
                graph
            });
        }
        #[cfg(feature = "native-project")]
        if let Some(graph) = &mut graph {
            graph.explains = self.cache.as_deref().is_some_and(|cache| cache.explain);
        }
        let engine = graph
            .as_mut()
            .map(|graph| graph.begin(queries::providers()));
        #[cfg(feature = "native-project")]
        let engine = match store {
            Some(store) => engine.map(|engine| engine.keep_in(&*store.values)),
            None => engine,
        };
        let engine = engine.as_ref();
        let Some(found) = self.found_all(&checking, engine, &levels, &mut said) else {
            (self.diagnostics, self.lowered) = (said, None);
            if let (Some(cache), Some(graph)) = (&mut self.cache, graph) {
                cache.graph = graph;
            }
            return Resolved {
                exported: vec![None; self.modules.len()],
                entry: Vec::new(),
            };
        };
        let interfaces = Interfaces {
            checking: &checking,
            engine,
        };
        let entry = self.check_entry(&|name| interfaces.named(name), library_target);
        // a check that lowers packages to save them needs no more of the others
        let compiles = self.lowered.is_some()
            && !(said.iter().chain(&entry)).any(|d| d.severity == Severity::Error);
        let exported = interfaces.of_all(|module| compiles && checking.lowers(module));
        #[cfg(feature = "ide")]
        let analyzed: Vec<Analyzed> = (found.iter().enumerate())
            .filter(|(i, _)| self.ide.is_some() && self.modules[*i].scope_of.is_none())
            .flat_map(|(i, found)| interfaces.analyzed(i, found.as_ref()))
            .collect();
        let kept = self.cache.is_some() && !checking.stores();
        self.diagnostics = said;
        #[cfg(feature = "ide")]
        if let Some(ide) = &mut self.ide {
            ide.extend(analyzed);
        }
        for (i, answer) in found.into_iter().enumerate() {
            let Some(answer) = answer else { continue };
            self.take(i, answer, kept);
        }
        if let (Some(cache), Some(graph)) = (&mut self.cache, graph) {
            #[cfg(feature = "native-project")]
            if let (Some(store), Some(name)) = (&cache.store, name)
                && (first.is_some() || graph.answered())
            {
                (store.save)(&name, &graph.save());
                if let Some(shared) = first {
                    shared.tell(store, &name);
                }
            }
            cache.tell(&graph, &self.modules);
            cache.graph = graph;
        }
        Resolved { exported, entry }
    }

    /// What the check of each module found, a level after another; none when
    /// the run is to stop. Adds what is wrong to `said`.
    fn found_all<'a>(
        &self,
        checking: &Checking<'a>,
        engine: Option<&Engine<'_, Checking<'a>>>,
        levels: &[Vec<usize>],
        said: &mut Vec<Diagnostic>,
    ) -> Option<Vec<Option<Found>>> {
        let mut found: Vec<Option<Found>> = self.modules.iter().map(|_| None).collect();
        // values that a store holds are decoded by all threads at once, not by
        // those of one level after another
        let stores = checking.stores() && (self.lowered.is_some() || checking.wants_whole());
        let lowering = checking.lowering();
        let mut ahead: Vec<Option<Found>> = match engine.filter(|_| stores) {
            Some(engine) => {
                let all: Vec<usize> = (0..self.modules.len()).collect();
                parallel(&all, |i| checking.standing(engine, i))
            }
            None => Vec::new(),
        };
        for level in levels {
            if said.iter().any(|d| d.severity == Severity::Error) {
                checking.known.failed.store(true, Ordering::Relaxed);
            }
            if checking.lowering() != lowering {
                ahead.clear();
            }
            // most answers stand after an edit, and a look at them costs less
            // than the threads for it
            let standing: Vec<Option<Found>> = (level.iter())
                .map(|&i| match ahead.get_mut(i) {
                    Some(answer) => answer.take(),
                    None => checking.standing(engine.filter(|_| !stores)?, i),
                })
                .collect();
            let rest: Vec<usize> = (level.iter().zip(&standing))
                .filter(|(_, standing)| standing.is_none())
                .map(|(&i, _)| i)
                .collect();
            let worked = parallel(&rest, |i| checking.found(engine, i));
            let mut worked = worked
                .into_iter()
                .collect::<Option<Vec<Found>>>()?
                .into_iter();
            for (&i, standing) in level.iter().zip(standing) {
                let mut answer = (standing.or_else(|| worked.next())).expect("one for each module");
                checking.known.keep(i, &answer);
                self.report(i, &mut answer.diagnostics, said);
                found[i] = Some(answer);
            }
        }
        Some(found)
    }

    fn checking<'a>(&'a self, known: &'a Known) -> Checking<'a> {
        let prove_contracts = self.mode.proves_contracts();
        let has_proofs = self.modules.iter().any(Loaded::has_proofs);
        Checking {
            modules: &self.modules,
            sources: self.sources,
            by_name: &self.by_name,
            from_packages: &self.from_packages,
            project: self.project,
            watching: &self.watchers.plugins,
            watched: &self.watchers.watched,
            projecting: &self.projectors,
            plugin_attributes: &self.plugin_attributes,
            stages_by_class: self.stages_by_class,
            env_ctx: self.env_ctx,
            own_package: self.own_package.as_deref(),
            #[cfg(not(slim))]
            package_when: self.package_when,
            #[cfg(not(slim))]
            own_package_when: self.own_package_when,
            #[cfg(all(feature = "ide", not(slim)))]
            observe_proofs: self.mode == Mode::Analyze,
            proving: has_proofs || self.has_selected_contracts(),
            prove_contracts,
            selected: prove_contracts.then_some(&self.selected_roots),
            all_contracted: &self.all_contracted,
            keeps_verdicts: self.mode.keeps_verdicts(),
            lower: self.lowered.is_some(),
            // a failed import leaves names unresolved, and the build fails anyway;
            // during proving, clean helper modules still lower so one failed
            // contract does not cascade spurious `T082` into unrelated modules
            lower_failed: prove_contracts || has_proofs,
            #[cfg(feature = "ide")]
            whole: match self.ide {
                None => Whole::Proving,
                Some(_) => Whole::Every,
            },
            #[cfg(not(feature = "ide"))]
            whole: Whole::Proving,
            // an editor's run drops IR unless a selected target/environment needs
            // it for reachable-use preflight (which needs no IR types); a check
            // or build keeps full typed IR, including export types for --fix
            #[cfg(feature = "ide")]
            cached_ir: if self.mode == Mode::Analyze {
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
            known,
            precompiled: &self.precompiled,
            cache: self.cache.as_deref(),
            stop: (self.cache.as_deref()).and_then(|cache| cache.stop.as_deref()),
            privates: &self.privates,
            repl_private_access: &self.repl_private_access,
        }
    }

    /// Adds what the check of module `i` found to what the run said.
    fn report(&self, i: usize, diagnostics: &mut Vec<Diagnostic>, said: &mut Vec<Diagnostic>) {
        self.packaged_qualifiers(i, diagnostics);
        // a derive of an undeclared package said it first, of the class's module
        diagnostics.retain(|d| {
            d.code != codes::R021 || !said.iter().any(|e| e.code == d.code && e.span == d.span)
        });
        self.provider_rules(i, diagnostics);
        said.append(diagnostics);
    }

    /// Takes what the run needs of module `i` once all are checked, the IR
    /// too unless a cache in memory `kept` it.
    fn take(&mut self, i: usize, found: Found, kept: bool) {
        if let Some(view) = found.private {
            self.privates.insert(self.modules[i].name.clone(), view);
        }
        if let Some(output) = &found.whole
            && let Some(contracts) = self.checked_contracts.get_mut(i)
        {
            contracts.clone_from(&output.contracts);
        }
        if let (Some(lowered), Some(body)) = (&mut self.lowered, found.body)
            && let Some(ir) = body.ir.get()
        {
            if !kept {
                body.ir.put(None);
            }
            lowered[i] = Some((
                ir,
                body.declarations.clone(),
                body.proofs.clone(),
                body.projections.clone(),
            ));
        }
    }
}

/// What a run has of all its modules once they are checked.
pub(in crate::project::load) struct Resolved {
    /// What each module of a build exports.
    pub(in crate::project::load) exported: Vec<Option<KeptInterface>>,
    /// What is wrong with the entries of the project.
    pub(in crate::project::load) entry: Vec<Diagnostic>,
}

/// What the check of one module found, as far as the run needs it.
pub(super) struct Found {
    pub(super) diagnostics: Vec<Diagnostic>,
    pub(super) body: Option<Arc<Body>>,
    pub(super) private: Option<Arc<Interface>>,
    pub(super) whole: Option<Arc<Output>>,
}

/// Which modules a run needs with all that their check gave.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Whole {
    /// Every module when it proves something.
    Proving,
    #[cfg(feature = "ide")]
    Every,
}

/// The interfaces of a run whose modules are all checked.
struct Interfaces<'r, 'a> {
    checking: &'r Checking<'a>,
    engine: Option<&'r Engine<'r, Checking<'a>>>,
}

impl Interfaces<'_, '_> {
    fn named(&self, name: &str) -> Option<Shared> {
        let read = |name: &str| match self.engine {
            Some(engine) => {
                let answer = engine
                    .ask(self.checking, None)
                    .get::<queries::Exported>(name);
                (*answer.expect(UNSTOPPED)).clone()
            }
            None => Plain(self.checking).exported(name),
        };
        Some(self.checking.placed_export(name, read(name)?, &read))
    }

    /// What each module that is `wanted` exports. The checks left the answers
    /// in memory, so this is no work for threads.
    fn of_all(&self, wanted: impl Fn(&Loaded) -> bool) -> Vec<Option<KeptInterface>> {
        (self.checking.modules.iter().enumerate())
            .map(|(i, module)| wanted(module).then(|| self.at(i)).flatten())
            .collect()
    }

    /// What module `i` exports, also one whose name another module has.
    fn at(&self, i: usize) -> Option<KeptInterface> {
        let module = &self.checking.modules[i];
        if self.checking.by_name.get(&module.name) == Some(&i) {
            return self.named(&module.name).map(Shared::into_counted);
        }
        let output = match self.engine {
            Some(engine) => {
                let asked = engine.ask(self.checking, None);
                asked
                    .get::<queries::Module>(&look::path_key(module))
                    .expect(UNSTOPPED)
            }
            None => Arc::clone(self.checking.known.outputs[i].get()?),
        };
        Some(Arc::clone(&output.exported).into())
    }

    #[cfg(feature = "ide")]
    fn analyzed(&self, i: usize, found: Option<&Found>) -> Vec<Analyzed> {
        let Some(output) = found.and_then(|found| found.whole.as_ref()) else {
            return Vec::new();
        };
        let interface = Arc::clone(&output.interface).into();
        let interface = look::placed(interface, &|name| self.named(name));
        let own = Analyzed::new(
            &self.checking.modules[i],
            Arc::clone(&output.typing),
            Arc::clone(interface.shared()),
        );
        iter::once(own)
            .chain(output.inline_ide.iter().cloned())
            .collect()
    }
}

/// No request after the checks is cancelled, and the levels hold no circle.
const UNSTOPPED: &str = "an answer about a module";

impl Checking<'_> {
    /// What the run needs of module `i`, from the graph of `engine` or
    /// checked here; none once the run is to stop.
    fn found(&self, engine: Option<&Engine<'_, Self>>, i: usize) -> Option<Found> {
        if self.stop.is_some_and(|stop| stop.load(Ordering::Relaxed)) {
            return None;
        }
        let loaded = &self.modules[i];
        let Some(engine) = engine else {
            let viewed = self.known.viewed.contains(&loaded.name);
            let output = Arc::new(self.module(loaded, &Plain(self)));
            return Some(Found {
                diagnostics: output.reported(),
                body: output
                    .lowering
                    .then(|| Arc::new(Body::of(self, loaded, &output))),
                private: viewed.then(|| Arc::new(private_view(&output))),
                whole: Some(output),
            });
        };
        match self.asked(&engine.ask(self, self.stop), loaded) {
            Err(Stopped::Cancelled) => None,
            found => Some(found.expect(UNSTOPPED)),
        }
    }

    /// What the run needs of module `i` when an earlier one found all of it
    /// and it still stands.
    fn standing(&self, engine: &Engine<'_, Self>, i: usize) -> Option<Found> {
        self.asked(&engine.ask(self, self.stop).standing(), &self.modules[i])
            .ok()
    }

    /// Whether the run needs all that the check of each module gave.
    fn wants_whole(&self) -> bool {
        match self.whole {
            Whole::Proving => self.proving || self.keeps_verdicts,
            #[cfg(feature = "ide")]
            Whole::Every => true,
        }
    }

    fn asked(&self, ask: &Reads<'_, Self>, loaded: &Loaded) -> Result<Found, Stopped> {
        let path = look::path_key(loaded);
        let mut diagnostics = ask.get::<queries::Said>(&path)?.diagnostics.clone();
        let body = (self.lowers(loaded))
            .then(|| ask.get::<queries::Lowering>(&path))
            .transpose()?;
        diagnostics.extend(body.iter().flat_map(|body| body.refused.iter().cloned()));
        // a build takes every interface in the end, and here several threads
        // read them from the store
        if body.is_some() && self.stores() {
            ask.peek::<queries::Exported>(&loaded.name)?;
        }
        let private = (self.known.viewed.contains(&loaded.name))
            .then(|| ask.get::<queries::Private>(&loaded.name))
            .transpose()?
            .and_then(|view| view.as_ref().clone());
        let whole = (self.wants_whole())
            .then(|| ask.get::<queries::Module>(&path))
            .transpose()?;
        Ok(Found {
            diagnostics,
            body,
            private,
            whole,
        })
    }
}
