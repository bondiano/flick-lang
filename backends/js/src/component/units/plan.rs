//! The program-wide part of an emission in units, from the summaries of its
//! modules: what each module's code may know of the others.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use flick_backend::units::{EmissionPlan, ModuleSummary, PlannedUnit, Remainder};
use flick_backend::{
    BuildRequest, BuildResult, Diagnostic, Inputs, JavascriptFile, JavascriptProjection, ModuleRole,
};
use flick_backend_support::bridge_select;
use flick_backend_support::opt::eval::ReviewedPrimitives;
use flick_backend_support::reach::Key;
use flick_ir::{Exports, Initialization, Item, Module};
use serde::{Deserialize, Serialize};

use super::super::data::Data;
use super::super::emit::{known, package_json};
use super::super::{failure, launch, optimize};
use super::library::Closing;
use super::summary::Named;
use super::{decode, encode, release, supported};
use crate::codegen::{self, EffectBridge, Known, Options, ReachModule, ReachedBuiltins};

/// What the code of one module may know of the rest of the program, apart from
/// the offers it reads. A change elsewhere that it does not see leaves its
/// facts, and its code, as they were.
#[derive(Clone, Serialize, Deserialize)]
pub(super) struct Facts {
    /// Whether the adapter owns web and stream values; none without it.
    pub bridge: Option<(bool, bool)>,
    /// The items a built-in module keeps, by index.
    pub kept: Vec<usize>,
    /// The names of a built-in module that others use, in a release build.
    pub named: BTreeSet<String>,
    /// Its own items that get a stub, with the message.
    pub stubs: Vec<(String, String)>,
    /// The modules of lang items that are compiled from source, where none
    /// counts.
    pub sourced: Vec<String>,
    pub release: Option<Release>,
}

/// What every module of a release build knows.
// shortcut: another layout emits every module again; a fact of each module
// once programs edit such functions often
#[derive(Clone, Serialize, Deserialize)]
pub(super) struct Release {
    /// The type parameter a worker takes a typed array for.
    pub layouts: Vec<(Key, usize)>,
    pub primitives: ReviewedPrimitives,
}

impl Facts {
    pub(super) fn bridge(&self) -> EffectBridge {
        (self.bridge).map_or(EffectBridge::Absent, |(web, stream)| {
            EffectBridge::owning(web, stream)
        })
    }
}

struct Program<'a> {
    modules: Vec<Named<'a>>,
    bridge: EffectBridge,
    stubs: HashMap<Key, String>,
    /// The modules of lang items that are compiled from source.
    sourced: Vec<String>,
    release: Option<Release>,
}

pub(super) fn plan(
    request: &BuildRequest,
    summaries: &[ModuleSummary],
    inputs: &mut dyn Inputs,
) -> Result<EmissionPlan, Vec<Diagnostic>> {
    let mut data = Data::read(request, inputs)?;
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
    let roles: HashMap<_, _> = (request.modules.iter())
        .map(|m| (m.name.as_str(), m.role))
        .collect();
    let lang_modules: BTreeSet<_> = (data.program.lang.iter())
        .map(|l| l.module.as_str())
        .collect();
    let sourced = (lang_modules.into_iter())
        .filter(|name| (roles.get(name)).is_some_and(|&role| role != ModuleRole::Builtin));
    let program = Program {
        bridge: data.bridge,
        stubs: stubs(&data, &modules),
        sourced: sourced.map(str::to_owned).collect(),
        release: release(request).then(|| release_facts(request, &data, &modules, &lang)),
        modules,
    };
    let rest = rest(request, &data, &lang)?;
    let roots = own_modules(request).map(str::to_owned);
    if program.release.is_some() {
        return Ok(program.own_units(request, roots.collect(), rest));
    }
    let reached = reached(request, &program.modules, &exported(request), &lang);
    let units = (program.modules.iter().enumerate()).map(|(at, module)| PlannedUnit {
        module: module.name.to_owned(),
        facts: encode(&Facts {
            kept: reached.of_module(at, module).0,
            ..program.facts(module)
        }),
    });
    Ok(EmissionPlan {
        units: units.collect(),
        roots: roots.chain(runners(request)).collect(),
        rest: Remainder::Known(rest),
    })
}

pub(super) fn runners(request: &BuildRequest) -> impl Iterator<Item = String> {
    request.entries.iter().filter_map(|e| e.runner.clone())
}

/// The names the host may use.
pub(super) fn exported(request: &BuildRequest) -> Vec<Key> {
    (request.exports.iter())
        .map(|e| (e.symbol.module.clone(), e.symbol.name.clone()))
        .collect()
}

fn release_facts(
    request: &BuildRequest,
    data: &Data,
    modules: &[Named<'_>],
    lang: &Known<'_>,
) -> Release {
    let facts: Vec<_> = (modules.iter())
        .filter_map(|module| Some((module.name, module.summary.release.as_ref()?)))
        .collect();
    let makers: Vec<_> = (facts.iter())
        .map(|(name, facts)| (*name, &facts.makers[..]))
        .collect();
    let mut layouts: Vec<_> = codegen::layouts_of(&makers).into_iter().collect();
    layouts.sort();
    let known =
        (facts.iter()).filter_map(|(name, facts)| Some((*name, facts.primitives.as_ref()?)));
    let (known, rows): (Vec<_>, Vec<_>) = known
        .map(|(name, (items, rows))| (bare(name, items), (name, rows)))
        .unzip();
    Release {
        layouts,
        primitives: ReviewedPrimitives::for_js(
            &known,
            &|owner| optimize::builtin(request, owner),
            lang,
            data.rt,
            data.bridge,
            &|module, spec| {
                let (_, rows) = rows.iter().find(|(name, _)| *name == module)?;
                let (_, specifier) = rows.iter().find(|(from, _)| from == spec)?;
                Some(specifier.as_str())
            },
        ),
    }
}

fn bare(name: &str, items: &[Item]) -> Module {
    Module {
        name: name.to_owned(),
        items: items.to_vec(),
        types: vec![],
        preambles: vec![],
        labels: BTreeMap::new(),
        initialization: Initialization::default(),
        records: BTreeMap::new(),
        package: None,
        exports: Exports::default(),
        builtin: true,
    }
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

/// What the modules of the program reach of the library, and `seeds`.
pub(super) fn reached(
    request: &BuildRequest,
    modules: &[Named<'_>],
    seeds: &[Key],
    lang: &Known<'_>,
) -> ReachedBuiltins {
    let mut roots: HashSet<&str> = own_modules(request).collect();
    roots.extend(request.entries.iter().filter_map(|e| e.runner.as_deref()));
    let modules: Vec<_> = modules.iter().collect();
    codegen::reachable_builtin_items(&modules, &|name| roots.contains(name), seeds, lang)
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
    /// The units of a release build it starts with: what its own modules keep
    /// of the library is known once they are optimized.
    fn own_units(
        self,
        request: &BuildRequest,
        roots: Vec<String>,
        rest: BuildResult,
    ) -> EmissionPlan {
        let own: HashSet<&str> = own_modules(request).collect();
        let units = (self.modules.iter().filter(|m| own.contains(m.name)))
            .map(|module| PlannedUnit {
                module: module.name.to_owned(),
                facts: encode(&self.facts(module)),
            })
            .collect();
        let library = (self.modules.iter().filter(|m| !own.contains(m.name)))
            .map(|module| (module.name.to_owned(), self.facts(module)))
            .collect::<Vec<_>>();
        let summaries = (self.modules.into_iter().filter(|m| !own.contains(m.name)))
            .map(|module| module.summary);
        let library = (library.into_iter().zip(summaries))
            .map(|((name, facts), summary)| (name, facts, summary))
            .collect();
        EmissionPlan {
            units,
            roots,
            rest: Remainder::Closing(encode(&Closing {
                library,
                seeds: exported(request),
                planned: false,
                rest,
            })),
        }
    }

    fn facts(&self, module: &Named<'_>) -> Facts {
        Facts {
            bridge: (self.bridge.available()).then(|| (self.bridge.web(), self.bridge.stream())),
            kept: vec![],
            named: BTreeSet::new(),
            stubs: self.stubs_of(module),
            sourced: self.sourced.clone(),
            release: self.release.clone(),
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
