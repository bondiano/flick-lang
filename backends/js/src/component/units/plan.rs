//! The program-wide part of an emission in units, from the summaries of its
//! modules: what each module's code may know of the others.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use flick_backend::units::{EmissionPlan, ModuleSummary, PlannedUnit, Remainder};
use flick_backend::{
    BuildRequest, BuildResult, DeclaredInputs, Diagnostic, JavascriptFile, JavascriptProjection,
    ModuleRole,
};
use flick_backend_support::bridge_select;
use flick_backend_support::reach::Key;
use serde::{Deserialize, Serialize};

use super::super::data::Data;
use super::super::emit::{known, package_json};
use super::super::{failure, launch};
use super::summary::Named;
use super::{decode, encode, supported};
use crate::codegen::{self, EffectBridge, Known, Options, ReachModule, ReachedBuiltins, SyncCalls};

/// What the code of one module may know of the rest of the program. Each list
/// holds only what the module's IR names, so a change elsewhere that it does
/// not see leaves its facts, and its code, as they were.
#[derive(Serialize, Deserialize)]
pub(super) struct Facts {
    /// Whether the adapter owns web and stream values; none without it.
    bridge: Option<(bool, bool)>,
    /// The items a built-in module keeps, by index.
    pub kept: Vec<usize>,
    /// Its own items that get a stub, with the message.
    pub stubs: Vec<(String, String)>,
    pub sync: Vec<(Key, usize, usize)>,
    /// The names other modules export from the file of a lexical prefix.
    pub layout: Vec<(Key, String)>,
    /// The output path of each physical module.
    pub files: Vec<(String, String)>,
    pub packages: Vec<(String, String)>,
    /// The modules compiled from source, where no lang item counts.
    pub sourced: Vec<String>,
}

impl Facts {
    pub(super) fn bridge(&self) -> EffectBridge {
        (self.bridge).map_or(EffectBridge::Absent, |(web, stream)| {
            EffectBridge::owning(web, stream)
        })
    }
}

struct Program<'a> {
    request: &'a BuildRequest,
    modules: Vec<Named<'a>>,
    by_name: HashMap<&'a str, usize>,
    bridge: EffectBridge,
    stubs: HashMap<Key, String>,
    sync: SyncCalls,
    reached: ReachedBuiltins,
    /// The modules of lang items and those compiled from source.
    lang_modules: BTreeSet<&'a str>,
}

pub(super) fn plan(
    request: &BuildRequest,
    summaries: &[ModuleSummary],
) -> Result<EmissionPlan, Vec<Diagnostic>> {
    let mut inputs = DeclaredInputs::new(&[], |_| None).map_err(failure)?;
    let mut data = Data::read(request, &mut inputs)?;
    supported(request, &data)?;
    data.check_exports(request)?;
    if !request
        .modules
        .iter()
        .map(|m| &m.name)
        .eq(summaries.iter().map(|s| &s.module))
    {
        return Err(failure(
            "the summaries are not those of the request's modules",
        ));
    }
    let mut modules = Vec::with_capacity(summaries.len());
    for given in summaries {
        modules.push(Named {
            name: &given.module,
            summary: decode(&given.summary)?,
        });
    }
    data.bridge = bridge(request, &data, &modules);
    data.facts = (request.modules.iter().zip(&modules))
        .map(|(meta, module)| (meta.name.clone(), launch_facts(module)))
        .collect();
    data.paths = physical_paths(request, &modules)?;
    data.check_entries(request)?;
    let lang = known(request, &data);
    let program = Program {
        request,
        by_name: (modules.iter().enumerate())
            .map(|(i, m)| (m.name, i))
            .collect(),
        bridge: data.bridge,
        stubs: stubs(&data, &modules),
        sync: sync_calls(&data, &modules),
        reached: reached(request, &modules, &lang),
        lang_modules: data
            .program
            .lang
            .iter()
            .map(|l| l.module.as_str())
            .collect(),
        modules,
    };
    let units = (0..program.modules.len())
        .map(|at| PlannedUnit {
            module: program.modules[at].name.to_owned(),
            facts: encode(&program.facts(at)),
        })
        .collect();
    Ok(EmissionPlan {
        units,
        roots: (own_modules(request).map(str::to_owned))
            .chain(request.entries.iter().filter_map(|e| e.runner.clone()))
            .collect(),
        rest: Remainder::Known(rest(request, &data, &lang)?),
    })
}

fn own_modules(request: &BuildRequest) -> impl Iterator<Item = &str> {
    (request.modules.iter())
        .filter(|m| m.role == ModuleRole::Own)
        .map(|m| m.name.as_str())
}

/// The part of a module's projection that launches read.
fn launch_facts(module: &Named<'_>) -> JavascriptProjection {
    let files = module.summary.files.iter();
    JavascriptProjection {
        builtin: false,
        exports: vec![],
        entries: module.summary.entries.clone(),
        files: files
            .map(|(module, output)| JavascriptFile {
                module: module.clone(),
                output: output.clone(),
                source_paths: 0,
            })
            .collect(),
    }
}

fn physical_paths(
    request: &BuildRequest,
    modules: &[Named<'_>],
) -> Result<BTreeMap<String, String>, Vec<Diagnostic>> {
    let mut paths: BTreeMap<_, _> = (request.modules.iter())
        .map(|m| (m.name.clone(), m.output.clone()))
        .collect();
    for (module, output) in modules.iter().flat_map(|m| &m.summary.files) {
        let old = paths.insert(module.clone(), output.clone());
        if old.is_some_and(|old| old != *output) {
            return Err(failure("conflicting physical JavaScript output paths"));
        }
    }
    Ok(paths)
}

fn bridge(request: &BuildRequest, data: &Data, modules: &[Named<'_>]) -> EffectBridge {
    // `Data::read` chose over a program without modules, which owns nothing
    if !data.bridge.available() {
        return EffectBridge::Absent;
    }
    let own: HashSet<&str> = own_modules(request).collect();
    let items: Vec<_> = (modules.iter())
        .map(|m| (m.name, m.summary.bridge_items()))
        .collect();
    let (own, builtins): (Vec<_>, Vec<_>) = (items.iter())
        .map(|(name, items)| (*name, items.as_slice()))
        .partition(|(name, _)| own.contains(name));
    let roots = (request.entries.iter())
        .filter_map(|e| Some((e.runner.clone()?, "run".to_owned())))
        .collect();
    bridge_select::select_items(
        own.into_iter(),
        builtins.into_iter(),
        EffectBridge::Available,
        roots,
    )
}

fn stubs(data: &Data, modules: &[Named<'_>]) -> HashMap<Key, String> {
    if !data.rt || data.bridge.available() {
        return HashMap::new();
    }
    let items: Vec<_> = (modules.iter())
        .map(|m| (m.name, m.summary.stub_items()))
        .collect();
    codegen::adapter_stubs(&items)
}

fn sync_calls(data: &Data, modules: &[Named<'_>]) -> SyncCalls {
    if !data.rt {
        return HashMap::new();
    }
    let calls = modules.iter().flat_map(|module| {
        (module.summary.sync_candidates())
            .filter(|c| c.holds(data.bridge))
            .map(|c| ((module.name.to_owned(), c.name), (c.dicts, c.arity)))
    });
    calls.collect()
}

fn reached(request: &BuildRequest, modules: &[Named<'_>], lang: &Known<'_>) -> ReachedBuiltins {
    let mut roots: HashSet<&str> = own_modules(request).collect();
    roots.extend(request.entries.iter().filter_map(|e| e.runner.as_deref()));
    let seeds: Vec<Key> = (request.exports.iter())
        .map(|e| (e.symbol.module.clone(), e.symbol.name.clone()))
        .collect();
    let modules: Vec<_> = modules.iter().collect();
    codegen::reachable_builtin_items(&modules, &|name| roots.contains(name), &seeds, lang)
}

/// The files that hold no module's code.
fn rest(
    request: &BuildRequest,
    data: &Data,
    lang: &Known<'_>,
) -> Result<BuildResult, Vec<Diagnostic>> {
    let options = Options {
        builtins: &[],
        paths: Some(&data.paths),
        packages: &data.packages,
        resolved: &[],
        typescript: None,
        release: false,
        workers: &HashMap::new(),
        direct: &HashSet::new(),
        labels: data.labels,
        rt: data.rt,
        effect_bridge: data.bridge,
        lang,
        adapter_stubs: None,
        types: None,
        sync_calls: None,
    };
    let mut artifacts = vec![package_json(request, false)];
    let launches = launch::generate(request, data, &options, &mut artifacts)?;
    Ok(BuildResult {
        artifacts,
        steps: vec![],
        runtime_dependencies: request.runtime_dependencies.clone(),
        launches,
        diagnostics: vec![],
    })
}

impl Program<'_> {
    fn facts(&self, at: usize) -> Facts {
        let module = &self.modules[at];
        let meta = &self.request.modules[at];
        let summary = &module.summary;
        let mut named: BTreeSet<&str> = summary.modules.iter().map(String::as_str).collect();
        named.insert(module.name);
        let others = || {
            named
                .iter()
                .filter_map(|name| self.by_name.get(name).copied())
        };
        let builtin = meta.role == ModuleRole::Builtin;
        let sourced = named.union(&self.lang_modules).filter(|name| {
            let role = self
                .by_name
                .get(*name)
                .map(|&i| self.request.modules[i].role);
            role.is_some_and(|role| role != ModuleRole::Builtin)
        });
        Facts {
            bridge: (self.bridge.available()).then(|| (self.bridge.web(), self.bridge.stream())),
            kept: (0..if builtin { module.items() } else { 0 })
                .filter(|&item| self.reached.items.contains(&(at, item)))
                .collect(),
            stubs: self.stubs_of(module),
            sync: (summary.keys.iter())
                .filter_map(|key| {
                    let &(dicts, arity) = self.sync.get(key)?;
                    Some((key.clone(), dicts, arity))
                })
                .collect(),
            layout: others()
                .map(|i| &self.modules[i])
                .flat_map(|m| {
                    (m.summary.layout.iter()).map(|(symbol, location)| {
                        ((m.name.to_owned(), symbol.clone()), location.clone())
                    })
                })
                .collect(),
            files: others()
                .flat_map(|i| {
                    let meta = &self.request.modules[i];
                    let main = (meta.name.clone(), meta.output.clone());
                    let prefixes = self.modules[i].summary.files.iter();
                    [main]
                        .into_iter()
                        .chain(prefixes.filter(|(m, _)| *m != meta.name).cloned())
                })
                .collect(),
            packages: others()
                .filter_map(|i| {
                    let meta = &self.request.modules[i];
                    Some((meta.name.clone(), meta.package.clone()?))
                })
                .collect(),
            sourced: sourced.map(|name| (*name).to_owned()).collect(),
        }
    }

    fn stubs_of(&self, module: &Named<'_>) -> Vec<(String, String)> {
        if self.stubs.is_empty() {
            return Vec::new();
        }
        let defined = (0..module.items()).flat_map(|item| module.defined(item));
        defined
            .filter_map(|name| {
                let key = (module.name.to_owned(), name);
                let message = self.stubs.get(&key)?.clone();
                Some((key.1, message))
            })
            .collect()
    }
}
