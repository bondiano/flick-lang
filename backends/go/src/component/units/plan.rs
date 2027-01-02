//! The program-wide part of an emission in units, from the summaries of its
//! modules: which items are reached, and what each module's code may know of
//! the others.
//!
//! A debug build compiles the modules as they are. A release build first
//! optimizes its own ones and gives each module its instances, and lays the
//! program out over the summaries of what came of that.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use flick_backend::units::{EmissionPlan, ModuleSummary, PlannedUnit, Remainder, UnitReport};
use flick_backend::{BuildRequest, Diagnostic, ModuleRole, Profile};
use flick_backend_support::Known;
use flick_backend_support::opt::eval::ReviewedPrimitives;
use flick_ir::Module;
use serde::{Deserialize, Serialize};
use serde_bytes::ByteBuf;

use super::super::data::Data;
use super::links::{Items, Links, Member};
use super::summary::ItemSummary;
use super::{Closing, Reported, Step, decode, encode, refused};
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
    /// Of a release build: whether the program runs one fiber alone, as far as
    /// the module has a `Ref` to make cheaper for it.
    pub single_fiber: Option<bool>,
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

fn as_whole() -> Vec<Diagnostic> {
    refused("this program is compiled as a whole")
}

static NO_PATHS: BTreeMap<String, String> = BTreeMap::new();

/// The program a plan is of.
#[derive(Serialize, Deserialize)]
pub(super) struct Program {
    pub name: String,
    /// The module whose `main` it runs.
    entry: String,
    members: Vec<Member>,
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
    let release = request.target.profile == Profile::Release;
    let members = (request.modules.iter().zip(given)).map(|(meta, given)| {
        Ok(Member {
            name: meta.name.clone(),
            own: meta.role == ModuleRole::Own,
            ready: !release,
            idle: vec![],
            summary: Some(decode(&given.summary)?),
        })
    });
    let program = Program {
        name: entry.name.clone(),
        entry: entry.symbol.module.clone(),
        members: members.collect::<Result<_, Vec<Diagnostic>>>()?,
    };
    if release {
        program.prepared(data)
    } else {
        program.laid_out(data, false)
    }
}

/// The plan that follows the `reports` of the modules a release build prepared.
pub(super) fn after(
    mut program: Program,
    data: &Data,
    reports: &[UnitReport],
) -> Result<EmissionPlan, Vec<Diagnostic>> {
    let places: HashMap<String, usize> = (program.members.iter().enumerate())
        .map(|(at, member)| (member.name.clone(), at))
        .collect();
    let (mut optimized, mut specialized) = (Vec::new(), Vec::new());
    for report in reports {
        let at = *places.get(&report.module).ok_or_else(as_whole)?;
        match decode(&report.report)? {
            Reported::Optimized => optimized.push(report.module.clone()),
            Reported::Specialized(summary) => specialized.push((at, *summary)),
            Reported::Compiled(_) => return Err(as_whole()),
        }
    }
    // the next call is given the same reports again, so the facts leave them out
    if !optimized.is_empty() {
        let units = (optimized.into_iter()).map(|module| {
            let idle = program.members[places[&module]].idle.clone();
            (module, Step::Specialize(idle))
        });
        return Ok(emission(units.collect(), &Closing::Prepared(program)));
    }
    for (at, summary) in specialized {
        let member = &mut program.members[at];
        member.ready = true;
        member.summary = Some(summary);
    }
    program.laid_out(data, true)
}

/// The plan to emit `units`, each by its step, and then to close with `rest`.
pub(super) fn emission(units: Vec<(String, Step)>, rest: &Closing) -> EmissionPlan {
    EmissionPlan {
        roots: units.iter().map(|(module, _)| module.clone()).collect(),
        units: (units.into_iter())
            .map(|(module, step)| PlannedUnit {
                module,
                facts: encode(&step),
            })
            .collect(),
        rest: Remainder::Closing(encode(rest)),
    }
}

impl Program {
    fn main(&self, links: &Links<'_>) -> Result<(usize, usize), Vec<Diagnostic>> {
        let main = (self.entry.clone(), "main".to_owned());
        links.index.get(&main).copied().ok_or_else(as_whole)
    }

    /// Without the summaries that the next call is given again.
    fn without_reported(mut self) -> Self {
        for member in self.members.iter_mut().filter(|member| member.ready) {
            member.ready = false;
            member.summary = None;
        }
        self
    }

    /// The plan that prepares the modules a release build has a part of. The
    /// optimizer makes code name only what it named, so no other one of the
    /// program's own can come to have one.
    fn prepared(mut self, data: &Data) -> Result<EmissionPlan, Vec<Diagnostic>> {
        let (reached, seen) = {
            let links = Links::new(&self.members);
            let reached = links.reached(self.main(&links)?).ok_or_else(as_whole)?;
            let seen = links.around(reached.keys().copied());
            (reached, seen)
        };
        let lang = Known::of(&data.program.lang);
        let (order, modules) = self.outlined(&|_, item| item.foreign || item.constructor)?;
        if !units::binds(&self.input(data, &order, &modules.iter().collect::<Vec<_>>(), &lang)) {
            return Err(as_whole());
        }
        let primitives = self.primitives(data, &lang)?;
        let units = (reached.iter())
            .map(|(&at, items)| {
                let member = &mut self.members[at];
                member.idle = member.idle_but(items);
                let step = if member.own {
                    Step::Optimize(primitives.clone())
                } else {
                    Step::Specialize(member.idle.clone())
                };
                (member.name.clone(), step)
            })
            .collect();
        // the plans to come look at no more of the others than their types
        for (at, member) in self.members.iter_mut().enumerate() {
            if reached.contains_key(&at) || !seen.contains(&at) {
                member.summary = None;
            }
        }
        Ok(emission(units, &Closing::Prepared(self)))
    }

    fn primitives(
        &self,
        data: &Data,
        lang: &Known<'_>,
    ) -> Result<ReviewedPrimitives, Vec<Diagnostic>> {
        let builtin = |name: &str| (self.members.iter()).any(|m| m.name == name && !m.own);
        let looked_at = (self.members.iter())
            .filter(|member| !member.own && ReviewedPrimitives::looks_at(&member.name, lang));
        let modules = looked_at.map(|member| {
            let summary = member.summary();
            let items = summary.items.iter().map(|item| &item.outline.code);
            decode_module(&summary.declarations.code, items)
        });
        let modules = modules.collect::<Result<Vec<_>, _>>()?;
        let allows = |module: &str, foreign: &_, primitive| {
            data.bindings.allows_primitive(module, foreign, primitive)
        };
        Ok(ReviewedPrimitives::build(&modules, &builtin, lang, &allows))
    }

    /// The places of the modules with a summary, those of the program before
    /// the built-in ones, and their outlines with the items `kept` tells.
    fn outlined(
        &self,
        kept: &dyn Fn((usize, usize), &ItemSummary) -> bool,
    ) -> Result<(Vec<usize>, Vec<Module>), Vec<Diagnostic>> {
        let known = (0..self.members.len()).filter(|&at| self.members[at].summary.is_some());
        let (mut order, builtins): (Vec<usize>, Vec<usize>) =
            known.partition(|&at| self.members[at].own);
        order.extend(builtins);
        let modules = order.iter().map(|&at| {
            let summary = self.members[at].summary();
            let items = summary.items.iter().enumerate();
            let items = items.filter(|&(i, item)| kept((at, i), item));
            decode_module(
                &summary.declarations.code,
                items.map(|(_, item)| &item.outline.code),
            )
        });
        let modules = modules.collect::<Result<_, _>>()?;
        Ok((order, modules))
    }

    fn input<'a>(
        &'a self,
        data: &'a Data,
        order: &[usize],
        modules: &'a [&'a Module],
        lang: &'a Known<'a>,
    ) -> Input<'a> {
        let owned = order.iter().filter(|&&at| self.members[at].own).count();
        let (own, builtins) = modules.split_at(owned);
        Input {
            own,
            builtins,
            entry: &self.entry,
            suites: &[],
            test: false,
            paths: &NO_PATHS,
            lines: &[],
            sources: &[],
            foreign: &data.foreign,
            bindings: &data.bindings,
            lang,
        }
    }

    /// The plan that compiles what the program reaches, or first prepares what
    /// only the optimized code of a release build names.
    fn laid_out(mut self, data: &Data, release: bool) -> Result<EmissionPlan, Vec<Diagnostic>> {
        let links = Links::new(&self.members);
        let main = self.main(&links)?;
        let reached = links.reached(main).ok_or_else(as_whole)?;
        let late: Vec<usize> = (reached.iter())
            .filter(|&(&at, items)| !self.members[at].is_ready_for(items))
            .map(|(&at, _)| at)
            .collect();
        if (late.iter().map(|&at| &self.members[at])).any(|member| member.own && !member.ready) {
            return Err(as_whole());
        }
        if !late.is_empty() {
            let units = late.iter().map(|&at| {
                let member = &mut self.members[at];
                member.idle = vec![];
                (member.name.clone(), Step::Specialize(vec![]))
            });
            let units = units.collect();
            return Ok(emission(units, &Closing::Prepared(self.without_reported())));
        }
        let named_by_main = links.named_by(main);
        // the constructors tell which types compiled code makes itself
        let (order, modules) = self.outlined(&|at, item| {
            item.foreign || item.constructor || named_by_main.contains(&at)
        })?;
        let looked_at = self.looked_at(&order, &reached, &|at, i| named_by_main.contains(&(at, i)));
        let modules: Vec<&Module> = modules.iter().collect();
        let lang = Known::of(&data.program.lang);
        let input = self.input(data, &order, &modules, &lang);
        let with_code = (order.iter())
            .filter(|at| reached.contains_key(at))
            .map(|&at| self.members[at].name.clone())
            .collect();
        let visible: Vec<Items> = (reached.iter())
            .map(|(&at, items)| links.visible(at, items))
            .collect();
        let places = self.places(&reached, &visible);
        let initialized = release.then(|| self.initialized(&links, &order, &reached));
        let whole = units::plan(&input, looked_at, with_code, places.clone(), initialized)
            .ok_or_else(as_whole)?;
        let spawns = |(&at, items): (&usize, &BTreeSet<usize>)| {
            let summary = self.members[at].summary();
            items.iter().any(|&i| summary.items[i].spawns)
        };
        let single_fiber = !reached.iter().any(spawns);
        let units = (reached.into_iter().zip(visible))
            .map(|((at, items), others)| {
                let mut named = self.members[at].summary().keys.iter();
                let has_refs = named.any(|(module, _)| module == "Ref");
                let facts = Facts {
                    single_fiber: release.then_some(single_fiber && has_refs),
                    ..self.facts(at, items, &others, &places)
                };
                (self.members[at].name.clone(), Step::Compile(facts))
            })
            .collect();
        let closing = Closing::Compiled {
            program: self.name.clone(),
            whole: Box::new(whole),
            live: None,
        };
        Ok(emission(units, &closing))
    }

    /// The items `reached` among those [`Self::outlined`] keeps, by the place
    /// of their module in `order` and their own in it.
    fn looked_at(
        &self,
        order: &[usize],
        reached: &Items,
        named: &dyn Fn(usize, usize) -> bool,
    ) -> Vec<(usize, usize)> {
        let of_module = |(place, &at): (usize, &usize)| {
            let items = self.members[at].summary().items.iter().enumerate();
            let kept = items
                .filter(|&(i, item)| item.foreign || item.constructor || named(at, i))
                .map(|(i, _)| i);
            let used = reached.get(&at);
            (kept.enumerate())
                .filter(|(_, item)| used.is_some_and(|used| used.contains(item)))
                .map(|(i, _)| (place, i))
                .collect::<Vec<_>>()
        };
        order.iter().enumerate().flat_map(of_module).collect()
    }

    /// The reached items in the order of their initializers.
    fn initialized(
        &self,
        links: &Links<'_>,
        order: &[usize],
        reached: &Items,
    ) -> Vec<(String, String)> {
        let mut place = vec![0; self.members.len()];
        for (at, &member) in order.iter().enumerate() {
            place[member] = at;
        }
        let items = (reached.iter())
            .flat_map(|(&at, items)| items.iter().map(move |&i| (at, i)))
            .map(|(at, i)| (place[at], i));
        let mut uses = |(at, i): (usize, usize)| {
            let used = links.used_by((order[at], i));
            used.map(|(at, i)| (place[at], i)).collect()
        };
        units::uses_first(&items.collect(), &mut uses)
            .into_iter()
            .filter_map(|(at, i)| {
                let member = &self.members[order[at]];
                let name = member.summary().items[i].defined.first()?;
                Some((member.name.clone(), name.clone()))
            })
            .collect()
    }

    fn facts(&self, at: usize, items: BTreeSet<usize>, others: &Items, places: &Packages) -> Facts {
        let own = self.members[at].own;
        let before = (others.range(..at)).filter(|&(&m, _)| self.members[m].own == own);
        Facts {
            program: self.name.clone(),
            before: before.count(),
            packages: (others.keys().chain([&at]))
                .filter_map(|&m| places.get_key_value(&self.members[m].name))
                .map(|(module, package)| (module.clone(), package.clone()))
                .collect(),
            items: items.into_iter().collect(),
            single_fiber: None,
            others: (others.iter())
                .map(|(&m, items)| {
                    let summary = self.members[m].summary();
                    Outlined {
                        own: self.members[m].own,
                        declarations: summary.declarations.code.clone(),
                        items: (items.iter())
                            .map(|&i| summary.items[i].outline.code.clone())
                            .collect(),
                    }
                })
                .collect(),
        }
    }

    /// The packages of the modules with code, `reached`, each of which may
    /// name those `visible` to it.
    fn places(&self, reached: &Items, visible: &[Items]) -> Packages {
        let place: HashMap<usize, usize> = (reached.keys().enumerate())
            .map(|(place, &at)| (at, place))
            .collect();
        let names: Vec<&str> = (reached.keys())
            .map(|&at| self.members[at].name.as_str())
            .collect();
        let uses: Vec<BTreeSet<usize>> = (visible.iter())
            .map(|others| {
                (others.keys())
                    .filter_map(|m| place.get(m).copied())
                    .collect()
            })
            .collect();
        let with_go: Vec<usize> = (reached.keys().enumerate())
            .filter(|&(_, &at)| self.members[at].summary().go_code)
            .map(|(place, _)| place)
            .collect();
        packages(&names, &uses, &with_go)
    }
}
