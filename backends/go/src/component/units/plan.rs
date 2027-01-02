//! The program-wide part of an emission in units, from the summaries of its
//! modules: which items are reached, and what each module's code may know of
//! the others.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use flick_backend::units::{EmissionPlan, ModuleSummary, PlannedUnit};
use flick_backend::{BuildRequest, Diagnostic, ModuleRole};
use flick_backend_support::Known;
use flick_backend_support::reach::Key;
use flick_ir::Module;
use serde::{Deserialize, Serialize};
use serde_bytes::ByteBuf;

use super::super::data::Data;
use super::summary::{Part, Summary};
use super::{closing, decode, encode, refused};
use crate::codegen::packages::{Packages, packages};
use crate::codegen::{Input, units};

/// What the code of one module may know of the rest of the program: only what
/// its reached items name, so a change elsewhere that it does not see leaves
/// its facts, and its code, as they were.
#[derive(Serialize, Deserialize)]
pub(super) struct Facts {
    /// The name of the program.
    pub program: String,
    /// The reached items of the module.
    pub items: Vec<usize>,
    /// How many of the outlined modules of its role come before it.
    pub before: usize,
    /// The packages of the modules with code among it and the outlined ones.
    pub packages: Packages,
    others: Vec<Outlined>,
}

#[derive(Serialize, Deserialize)]
struct Outlined {
    own: bool,
    declarations: ByteBuf,
    items: Vec<ByteBuf>,
}

impl Facts {
    /// The outlined modules of the program and the built-in ones.
    pub(super) fn modules(self) -> Result<(Vec<Module>, Vec<Module>), Vec<Diagnostic>> {
        let (mut own, mut builtins) = (Vec::new(), Vec::new());
        for other in self.others {
            let module = decode_module(&other.declarations, other.items.iter())?;
            if other.own {
                own.push(module);
            } else {
                builtins.push(module);
            }
        }
        Ok((own, builtins))
    }
}

fn decode_module<'a>(
    declarations: &[u8],
    items: impl Iterator<Item = &'a ByteBuf>,
) -> Result<Module, Vec<Diagnostic>> {
    Ok(Module {
        items: items.map(|item| decode(item)).collect::<Result<_, _>>()?,
        ..decode(declarations)?
    })
}

pub(super) fn plan(
    request: &BuildRequest,
    data: &Data,
    given: &[ModuleSummary],
) -> Result<EmissionPlan, Vec<Diagnostic>> {
    let [entry] = request.entries.as_slice() else {
        return Err(refused("units make one program"));
    };
    if !request.exports.is_empty() {
        return Err(refused("exports are checked over the whole program"));
    }
    if !(request.modules.iter().map(|m| &m.name)).eq(given.iter().map(|s| &s.module)) {
        return Err(refused(
            "the summaries are not those of the request's modules",
        ));
    }
    let summaries = (given.iter())
        .map(|given| decode(&given.summary))
        .collect::<Result<Vec<Summary>, _>>()?;
    let links = Links::new(request, &summaries);
    let main = (entry.symbol.module.clone(), "main".to_owned());
    let as_whole = || refused("this program is compiled as a whole");
    let main = *links.index.get(&main).ok_or_else(as_whole)?;
    let reached = links.reached(main).ok_or_else(as_whole)?;
    // the own modules, then the built-in ones
    let is_own = |at: usize| request.modules[at].role == ModuleRole::Own;
    let (mut order, builtins): (Vec<usize>, Vec<usize>) =
        (0..summaries.len()).partition(|&at| is_own(at));
    let owned = order.len();
    order.extend(builtins);

    let named_by_main = links.named_by(main);
    let mut modules = Vec::with_capacity(order.len());
    let mut looked_at = Vec::new();
    for (place, &at) in order.iter().enumerate() {
        let summary = &summaries[at];
        let items: Vec<usize> = (0..summary.items.len())
            .filter(|&i| {
                let item = &summary.items[i];
                // the constructors tell which types compiled code makes itself
                item.foreign || item.constructor || named_by_main.contains(&(at, i))
            })
            .collect();
        let used = reached.get(&at);
        looked_at.extend(
            (items.iter().enumerate())
                .filter(|(_, item)| used.is_some_and(|used| used.contains(item)))
                .map(|(i, _)| (place, i)),
        );
        let items = items.iter().map(|&i| &summary.items[i].outline.code);
        modules.push(decode_module(&summary.declarations.code, items)?);
    }
    let modules: Vec<&Module> = modules.iter().collect();
    let (own, builtins) = modules.split_at(owned);
    let input = Input {
        own,
        builtins,
        entry: &entry.symbol.module,
        suites: &[],
        test: false,
        paths: &BTreeMap::new(),
        lines: &[],
        sources: &[],
        foreign: &data.foreign,
        bindings: &data.bindings,
        lang: &Known::of(&data.program.lang),
    };
    let with_code = (order.iter())
        .filter(|at| reached.contains_key(at))
        .map(|&at| request.modules[at].name.clone())
        .collect();
    let visible: Vec<Items> = (reached.iter())
        .map(|(&at, items)| links.visible(at, items))
        .collect();
    let places = places(request, &summaries, &reached, &visible);
    let whole = units::plan(&input, looked_at, with_code, places.clone()).ok_or_else(as_whole)?;

    let mut units = Vec::with_capacity(reached.len());
    for ((at, items), others) in reached.into_iter().zip(visible) {
        let before = (others.range(..at)).filter(|&(&m, _)| is_own(m) == is_own(at));
        let facts = Facts {
            program: entry.name.clone(),
            before: before.count(),
            packages: (others.keys().chain([&at]))
                .filter_map(|&m| places.get_key_value(&request.modules[m].name))
                .map(|(module, package)| (module.clone(), package.clone()))
                .collect(),
            items: items.into_iter().collect(),
            others: (others.iter())
                .map(|(&m, items)| Outlined {
                    own: is_own(m),
                    declarations: summaries[m].declarations.code.clone(),
                    items: (items.iter())
                        .map(|&i| summaries[m].items[i].outline.code.clone())
                        .collect(),
                })
                .collect(),
        };
        units.push(PlannedUnit {
            module: request.modules[at].name.clone(),
            facts: encode(&facts),
        });
    }
    Ok(EmissionPlan {
        roots: units.iter().map(|unit| unit.module.clone()).collect(),
        units,
        rest: closing(entry.name.clone(), whole),
    })
}

/// The packages of the modules with code, `reached`, each of which may name
/// those `visible` to it.
fn places(
    request: &BuildRequest,
    summaries: &[Summary],
    reached: &Items,
    visible: &[Items],
) -> Packages {
    let place: HashMap<usize, usize> = (reached.keys().enumerate())
        .map(|(place, &at)| (at, place))
        .collect();
    let names: Vec<&str> = (reached.keys())
        .map(|&at| request.modules[at].name.as_str())
        .collect();
    let uses: Vec<BTreeSet<usize>> = (visible.iter())
        .map(|others| {
            (others.keys())
                .filter_map(|m| place.get(m).copied())
                .collect()
        })
        .collect();
    let with_go: Vec<usize> = (reached.keys().enumerate())
        .filter(|&(_, &at)| summaries[at].go_code)
        .map(|(place, _)| place)
        .collect();
    packages(&names, &uses, &with_go)
}

/// The items of a program by module.
type Items = BTreeMap<usize, BTreeSet<usize>>;

/// The names of the summaries over the whole program.
struct Links<'a> {
    summaries: &'a [Summary],
    /// The module and the item of each top-level name.
    index: HashMap<Key, (usize, usize)>,
    places: HashMap<&'a str, usize>,
}

impl<'a> Links<'a> {
    fn new(request: &'a BuildRequest, summaries: &'a [Summary]) -> Self {
        let mut index = HashMap::new();
        let mut places = HashMap::new();
        for (at, (module, summary)) in request.modules.iter().zip(summaries).enumerate() {
            places.insert(module.name.as_str(), at);
            for (i, item) in summary.items.iter().enumerate() {
                for name in &item.defined {
                    index.insert((module.name.clone(), name.clone()), (at, i));
                }
            }
        }
        Self {
            summaries,
            index,
            places,
        }
    }

    /// Where the names `keys` of module `at` are defined.
    fn defined(&self, at: usize, keys: &[u32]) -> impl Iterator<Item = (usize, usize)> {
        let names = &self.summaries[at].keys;
        (keys.iter()).filter_map(|&key| self.index.get(&names[key as usize]).copied())
    }

    /// The items `main` reaches, or `None` when one of them names a module the
    /// program does not have.
    fn reached(&self, main: (usize, usize)) -> Option<Items> {
        let mut reached = Items::new();
        let mut pending = vec![main];
        while let Some((at, i)) = pending.pop() {
            if !reached.entry(at).or_default().insert(i) {
                continue;
            }
            let summary = &self.summaries[at];
            let uses = &summary.items[i].uses;
            let mut modules = uses.iter().map(|&key| &summary.keys[key as usize].0);
            if modules.any(|module| !self.places.contains_key(module.as_str())) {
                return None;
            }
            pending.extend(self.defined(at, uses));
        }
        Some(reached)
    }

    /// `main` and what its outline names, and those name in turn.
    fn named_by(&self, main: (usize, usize)) -> HashSet<(usize, usize)> {
        let mut named = HashSet::new();
        let mut pending = vec![main];
        while let Some((at, i)) = pending.pop() {
            if named.insert((at, i)) {
                let outline = &self.summaries[at].items[i].outline;
                pending.extend(self.defined(at, &outline.keys));
            }
        }
        named
    }

    /// The other modules the code of module `at` may read when its `items` are
    /// reached, each with its items: those they name, and those these name in
    /// turn, with the declarations of their modules.
    fn visible(&self, at: usize, items: &BTreeSet<usize>) -> Items {
        let own = &self.summaries[at];
        let mut seen = Items::new();
        let mut pending: Vec<(usize, &[u32], &[u32])> = vec![(at, &[], &own.named)];
        pending.extend(items.iter().map(|&i| (at, &*own.items[i].uses, &[][..])));
        while let Some((from, keys, modules)) = pending.pop() {
            let names = &self.summaries[from].modules;
            let modules = (modules.iter())
                .filter_map(|&module| self.places.get(names[module as usize].as_str()))
                .map(|&m| (m, None));
            let keys = self.defined(from, keys).map(|(m, i)| (m, Some(i)));
            for (m, item) in modules.chain(keys).filter(|&(m, _)| m != at) {
                let module = &self.summaries[m];
                let mut follow = |part: &'a Part| pending.push((m, &part.keys, &part.modules));
                let kept = seen.entry(m).or_insert_with(|| {
                    follow(&module.declarations);
                    let items = module.items.iter().enumerate();
                    let constructors = items.filter(|(_, item)| item.constructor);
                    constructors
                        .inspect(|(_, item)| follow(&item.outline))
                        .map(|(i, _)| i)
                        .collect()
                });
                if let Some(i) = item
                    && kept.insert(i)
                {
                    follow(&module.items[i].outline);
                }
            }
        }
        seen
    }
}
