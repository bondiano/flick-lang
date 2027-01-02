//! What a declaration uses and what uses it, step by step. A caller that
//! gets an effect from it is never mixed with one that only reaches it.

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::slice;

use serde::Serialize;

use super::body::service_of;
use super::describe::operations;
use super::effects::{Conflict, Handled, Tracer};
use super::{
    Effect, EffectKind, EffectRow, Graph, Name, NameKind, Place, Reference, Standing, cut,
};
use crate::ide::Ide;
use crate::iface::Decl;
use crate::types::Range;

/// A declaration at some distance from the one asked about.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Reached {
    #[serde(flatten)]
    pub reference: Reference,
    pub signature: Option<String>,
    pub standing: Standing,
    pub place: Option<Place>,
    /// 1 for a direct use.
    pub distance: usize,
    /// The declaration one step nearer to the one asked about, which can be
    /// that one.
    pub via: Reference,
    /// Where one of the two uses the other.
    pub at: Option<Place>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub struct Dependencies {
    #[serde(flatten)]
    pub reference: Reference,
    pub place: Option<Place>,
    /// The nearest first.
    pub dependencies: Vec<Dependency>,
    pub omitted_dependencies: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Dependency {
    #[serde(flatten)]
    pub reached: Reached,
    /// How many names it uses in turn, listed or not.
    pub uses: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub struct Impact {
    #[serde(flatten)]
    pub reference: Reference,
    pub place: Option<Place>,
    /// What each use of it requires.
    pub effects: Option<EffectRow>,
    /// The callers whose checked requirements have one of these effects
    /// because of it, the nearest first.
    pub requiring: Vec<Requiring>,
    pub omitted_requiring: usize,
    /// The other callers: it can run in them, but none of its effects is
    /// theirs because of it.
    pub reaching: Vec<Reaching>,
    pub omitted_reaching: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Requiring {
    #[serde(flatten)]
    pub reached: Reached,
    pub requires: Vec<Effect>,
    /// Where its signature does not allow one of them.
    pub conflict: Option<Conflict>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Reaching {
    #[serde(flatten)]
    pub reached: Reached,
    /// What it handles of the effects `via` brings.
    pub handled: Vec<Handled>,
}

/// How a search got to a definition.
#[derive(Debug, Clone)]
pub(super) struct Way {
    pub distance: usize,
    pub via: Name,
    pub at: Range,
}

impl Ide<'_> {
    /// What `name` uses in `depth` steps.
    pub fn dependencies(
        &self,
        graph: &Graph,
        name: &Name,
        depth: usize,
        limit: usize,
    ) -> Dependencies {
        let (found, omitted_dependencies) = self.used(graph, slice::from_ref(name), depth, limit);
        let tracer = Tracer::new(self, graph);
        let dependencies = (found.iter())
            .map(|(used, way)| Dependency {
                reached: self.reached(&tracer, used, way, &way.via),
                uses: self.uses(graph, used).len(),
            })
            .collect();
        let place = self.declaration(graph, name, 0).place;
        Dependencies {
            reference: self.reference(name),
            place,
            dependencies,
            omitted_dependencies,
        }
    }

    /// The callers of `name` at most `depth` steps away.
    pub fn impact(&self, graph: &Graph, name: &Name, depth: usize, limit: usize) -> Impact {
        let mut tracer = Tracer::new(self, graph);
        let declaration = self.declaration(graph, name, 0);
        let own = self.label(name);
        let mut targets = vec![name.clone()];
        if let Some(effect) = &own {
            targets.extend(self.operations_of(name, effect));
        }
        let effects = match &own {
            Some(effect) => vec![effect.clone()],
            None => (self.row(name).iter())
                .flat_map(EffectRow::effects)
                .collect(),
        };
        let users = Users::of(graph);

        let mut requiring: BTreeMap<Name, (Way, Vec<Effect>)> = BTreeMap::new();
        for effect in &effects {
            for (caller, way) in tracer.requiring(&users, &targets, own.is_some(), effect) {
                let (nearest, all) =
                    (requiring.entry(caller)).or_insert_with(|| (way.clone(), Vec::new()));
                if way.distance < nearest.distance {
                    *nearest = way;
                }
                all.push(effect.clone());
            }
        }
        let mut reaching = users.reaching(&targets);
        reaching.retain(|caller, _| !requiring.contains_key(caller));

        let mut requiring = nearest(requiring, |(way, _)| way.distance);
        let mut reaching = nearest(reaching, |way| way.distance);
        let kept = requiring.partition_point(|(_, (way, _))| way.distance <= depth);
        let omitted_requiring = cut(&mut requiring, kept.min(limit));
        let kept = reaching.partition_point(|(_, way)| way.distance <= depth);
        let omitted_reaching = cut(&mut reaching, kept.min(limit));

        let requiring = (requiring.into_iter())
            .map(|(caller, (way, requires))| Requiring {
                reached: self.reached(&tracer, &caller, &way, &caller),
                conflict: (requires.iter()).find_map(|e| tracer.conflict(&caller, e)),
                requires,
            })
            .collect();
        let reaching = (reaching.into_iter())
            .map(|(caller, way)| Reaching {
                reached: self.reached(&tracer, &caller, &way, &caller),
                handled: tracer.handled_from(&caller, own.is_none().then_some(&way.via), &effects),
            })
            .collect();
        Impact {
            reference: declaration.reference,
            place: declaration.place,
            effects: declaration.effects,
            requiring,
            omitted_requiring,
            reaching,
            omitted_reaching,
        }
    }

    /// `name`, found by `way`; `user` is the one of the two that uses the
    /// other.
    fn reached(&self, tracer: &Tracer<'_>, name: &Name, way: &Way, user: &Name) -> Reached {
        let declaration = self.declaration(tracer.graph, name, 0);
        Reached {
            reference: declaration.reference,
            signature: declaration.signature,
            standing: declaration.standing,
            place: declaration.place,
            distance: way.distance,
            via: self.reference(&way.via),
            at: tracer.place_in(user, way.at),
        }
    }

    /// The effect a type is: a service or an error.
    fn label(&self, name: &Name) -> Option<Effect> {
        let kind = match self
            .export(name)
            .filter(|_| name.kind == NameKind::Type)?
            .decl
        {
            Decl::Service => EffectKind::Service,
            Decl::Error => EffectKind::Error,
            _ => return None,
        };
        Some(Effect::new(kind, &format!("{}.{}", name.module, name.name)))
    }

    fn operations_of(&self, service: &Name, effect: &Effect) -> Vec<Name> {
        let names = (self.export(service).into_iter()).flat_map(operations);
        names
            .map(|o| {
                let operation = format!("{}.{}", service.name, o.name);
                Name::new(&service.module, &operation, NameKind::Operation)
            })
            .filter(|operation| service_of(operation).as_ref() == Some(effect))
            .collect()
    }
}

/// `found` in the order of an answer: the nearest first, then by name.
fn nearest<T>(found: BTreeMap<Name, T>, distance: impl Fn(&T) -> usize) -> Vec<(Name, T)> {
    let mut found: Vec<_> = found.into_iter().collect();
    found.sort_by_key(|(_, way)| distance(way));
    found
}

/// The definitions that use each name, and where first.
struct Users<'a> {
    of: HashMap<&'a Name, Vec<(&'a Name, Range)>>,
    all: Vec<&'a Name>,
}

impl<'a> Users<'a> {
    fn of(graph: &'a Graph) -> Self {
        let mut users = Self {
            of: HashMap::new(),
            all: Vec::new(),
        };
        for definition in graph.modules.values().flat_map(|m| &m.definitions) {
            users.all.push(&definition.name);
            let mut seen = BTreeSet::new();
            for (at, used) in &definition.uses {
                if seen.insert(used) {
                    (users.of.entry(used).or_default()).push((&definition.name, *at));
                }
            }
        }
        users
    }

    /// Everything that uses `targets`, at any distance.
    fn reaching(&self, targets: &[Name]) -> BTreeMap<Name, Way> {
        let mut found: BTreeMap<Name, Way> = BTreeMap::new();
        let mut pending: VecDeque<(&Name, usize)> = targets.iter().map(|t| (t, 0)).collect();
        while let Some((used, distance)) = pending.pop_front() {
            for &(user, at) in self.of.get(used).into_iter().flatten() {
                if targets.contains(user) || found.contains_key(user) {
                    continue;
                }
                let way = Way {
                    distance: distance + 1,
                    via: used.clone(),
                    at,
                };
                found.insert(user.clone(), way);
                pending.push_back((user, distance + 1));
            }
        }
        found
    }
}

impl Tracer<'_> {
    /// The definitions that require `effect` because they use one of
    /// `targets`, at any distance. When `targets` are the effect itself,
    /// `itself`, whatever needs it by itself is a direct user.
    fn requiring(
        &mut self,
        users: &Users<'_>,
        targets: &[Name],
        itself: bool,
        effect: &Effect,
    ) -> BTreeMap<Name, Way> {
        let mut found: BTreeMap<Name, Way> = BTreeMap::new();
        let mut pending: VecDeque<(Name, usize)> = VecDeque::new();
        if itself {
            for &user in &users.all {
                let required = self.requires(user, effect) || self.conflict(user, effect).is_some();
                let Some(lead) = (required.then(|| self.leads(user, effect)))
                    .and_then(|leads| leads.into_iter().find(|lead| !lead.into))
                else {
                    continue;
                };
                let way = Way {
                    distance: 1,
                    via: targets[0].clone(),
                    at: lead.at,
                };
                found.insert(user.clone(), way);
                pending.push_back((user.clone(), 1));
            }
        } else {
            pending.extend(targets.iter().map(|t| (t.clone(), 0)));
        }
        while let Some((used, distance)) = pending.pop_front() {
            // a signature that lacks the effect keeps it from the callers
            if !self.requires(&used, effect) {
                continue;
            }
            for &(user, _) in users.of.get(&used).into_iter().flatten() {
                if targets.contains(user) || found.contains_key(user) {
                    continue;
                }
                if !self.requires(user, effect) && self.conflict(user, effect).is_none() {
                    continue;
                }
                let leads = self.leads(user, effect);
                let Some(lead) = leads.iter().find(|lead| lead.name == used) else {
                    continue;
                };
                let way = Way {
                    distance: distance + 1,
                    via: used.clone(),
                    at: lead.at,
                };
                found.insert(user.clone(), way);
                pending.push_back((user.clone(), distance + 1));
            }
        }
        found
    }

    /// Where `caller` handles those of `effects` that its uses of `used`, or
    /// any without it, need.
    fn handled_from(
        &mut self,
        caller: &Name,
        used: Option<&Name>,
        effects: &[Effect],
    ) -> Vec<Handled> {
        let body = self.body(caller);
        let mut found = Vec::new();
        for effect in effects {
            for site in body
                .needing(effect)
                .filter(|site| used.is_none_or(|used| site.name == *used))
            {
                let handled = (body.taken(site.at, effect))
                    .and_then(|h| self.handled(caller, h, effect.clone(), true));
                found.extend(handled.filter(|h| !found.contains(h)));
            }
        }
        found
    }
}
