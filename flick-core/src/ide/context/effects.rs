//! Which services and errors a definition requires, the calls that bring
//! each, and where it handles them.
//!
//! A row says what may be needed, never how often or in which order it is
//! used, so nothing here counts the calls a program makes.

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::rc::Rc;

use serde::Serialize;

use super::body::{Body, HandledBy, Handler};
use super::graph::is_error;
use super::{Definition, Effect, EffectKind, EffectRow, Graph, Name, NameKind, Place, Reference};
use super::{Standing, cut, place};
use crate::diagnostics::{Diagnostic, codes};
use crate::ide::Ide;
use crate::iface::Decl;
use crate::project::Analyzed;
use crate::types::Range;

/// How many calls are followed to count the paths of one effect.
const STEPS: usize = 1000;

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub struct Effects {
    #[serde(flatten)]
    pub reference: Reference,
    pub signature: Option<String>,
    pub standing: Standing,
    pub place: Option<Place>,
    /// The row of the written signature; `None` without one, and for what
    /// has no type of a value.
    pub declared: Option<EffectRow>,
    /// The row its body requires; `None` where there is no body to read.
    pub inferred: Option<EffectRow>,
    pub requirements: Vec<Requirement>,
    pub omitted_requirements: usize,
    /// In source order.
    pub handled: Vec<Handled>,
    pub omitted_handled: usize,
    /// What may require more than `requirements` says.
    pub unknown: Vec<Unknown>,
    pub omitted_unknown: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub struct Requirement {
    #[serde(flatten)]
    pub effect: Effect,
    /// A shortest chain of uses, each with the place where the one before it
    /// uses it. The last needs the effect by itself. Empty when no use is
    /// known to bring it.
    pub path: Vec<Step>,
    pub omitted_path: usize,
    /// How many other chains there are, as far as [`STEPS`] uses show.
    pub other_paths: usize,
    pub conflict: Option<Conflict>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Step {
    #[serde(flatten)]
    pub reference: Reference,
    pub place: Place,
}

/// A signature that does not allow what the body requires.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Conflict {
    /// The signature.
    pub annotation: Place,
    /// The code and the place of the diagnostic that says so.
    pub code: String,
    pub place: Place,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Handled {
    #[serde(flatten)]
    pub effect: Effect,
    pub by: HandledBy,
    /// Whether nothing of it is left to the code around.
    pub complete: bool,
    pub place: Place,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Unknown {
    pub reason: Reason,
    /// What it is about: a parameter, a definition or an effect.
    pub name: String,
    pub place: Option<Place>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum Reason {
    /// A function or a task from outside: who passes it decides what it runs.
    Callback,
    /// An error reaches the definition, so uses may be missing from it.
    Error,
    /// The analysis does not tell where the effect comes from or goes.
    Unresolved,
}

/// A use that brings an effect into the definition it is written in.
pub(super) struct Lead {
    pub at: Range,
    pub name: Name,
    /// Whether it needs the effect because of what it uses in turn.
    pub into: bool,
}

/// The bodies read for one answer.
pub(super) struct Tracer<'a> {
    pub ide: &'a Ide<'a>,
    pub graph: &'a Graph,
    bodies: HashMap<Name, Rc<Body>>,
}

impl<'a> Tracer<'a> {
    pub fn new(ide: &'a Ide<'a>, graph: &'a Graph) -> Self {
        Self {
            ide,
            graph,
            bodies: HashMap::new(),
        }
    }

    /// The module and definition of `name`, when the project has it.
    pub fn defined(&self, name: &Name) -> Option<(&'a Analyzed, &'a Definition)> {
        let (_, definition) = self.graph.definition(name)?;
        Some((self.ide.analysis.by_id(&name.module)?, definition))
    }

    pub fn body(&mut self, name: &Name) -> Rc<Body> {
        if let Some(body) = self.bodies.get(name) {
            return Rc::clone(body);
        }
        let body = self
            .defined(name)
            .map_or_else(Body::default, |(m, d)| Body::of(self.ide, m, d));
        let body = Rc::new(body);
        self.bodies.insert(name.clone(), Rc::clone(&body));
        body
    }

    /// Whether callers of `name` require `effect`.
    pub fn requires(&self, name: &Name, effect: &Effect) -> bool {
        self.ide.row(name).is_some_and(|row| row.names(effect))
    }

    /// The uses in `name` that bring `effect` out of it, in source order.
    pub fn leads(&mut self, name: &Name, effect: &Effect) -> Vec<Lead> {
        let body = self.body(name);
        (body.bringing(effect))
            .map(|site| Lead {
                at: site.at,
                name: site.name.clone(),
                into: self.graph.definition(&site.name).is_some()
                    && self.requires(&site.name, effect),
            })
            .collect()
    }

    /// A shortest chain of uses from `name` to one that needs `effect` by
    /// itself, a definition that only declares it included.
    fn path(&mut self, name: &Name, effect: &Effect) -> Vec<Step> {
        let mut from: HashMap<Name, (Name, Range)> = HashMap::new();
        let mut pending = VecDeque::from([name.clone()]);
        while let Some(at) = pending.pop_front() {
            let leads = self.leads(&at, effect);
            let origin = leads.iter().find(|lead| !lead.into);
            if origin.is_some() || leads.is_empty() && at != *name {
                let mut steps: Vec<Step> = (origin.iter())
                    .filter_map(|lead| self.step(&at, &lead.name, lead.at))
                    .collect();
                let mut at = &at;
                while let Some((user, used)) = from.get(at) {
                    steps.extend(self.step(user, at, *used));
                    at = user;
                }
                steps.reverse();
                return steps;
            }
            for lead in leads {
                if lead.name != *name && !from.contains_key(&lead.name) {
                    from.insert(lead.name.clone(), (at.clone(), lead.at));
                    pending.push_back(lead.name);
                }
            }
        }
        Vec::new()
    }

    fn step(&self, caller: &Name, used: &Name, at: Range) -> Option<Step> {
        Some(Step {
            reference: self.ide.reference(used),
            place: self.place_in(caller, at)?,
        })
    }

    /// Where `at` in the module of `name` is.
    pub fn place_in(&self, name: &Name, at: Range) -> Option<Place> {
        let source = (self.ide.sources).get(self.ide.analysis.by_id(&name.module)?.file);
        Some(place(&source.path, &source.text, at))
    }

    /// How many chains of uses, none through a definition twice, bring
    /// `effect` to `name`.
    fn paths(
        &mut self,
        name: &Name,
        effect: &Effect,
        above: &mut Vec<Name>,
        steps: &mut usize,
    ) -> usize {
        let leads = self.leads(name, effect);
        if leads.is_empty() {
            return usize::from(!above.is_empty());
        }
        above.push(name.clone());
        let mut found = 0;
        for lead in leads {
            if *steps == 0 {
                break;
            }
            *steps -= 1;
            if !lead.into {
                found += 1;
            } else if !above.contains(&lead.name) {
                found += self.paths(&lead.name, effect, above, steps);
            }
        }
        above.pop();
        found
    }

    /// The diagnostic that says the signature of `name` lacks `effect`: the
    /// checker reports the first use, wherever a shortest path starts.
    pub fn conflict(&self, name: &Name, effect: &Effect) -> Option<Conflict> {
        let (_, definition) = self.defined(name)?;
        let signature = definition.signature?;
        if self.requires(name, effect) {
            return None;
        }
        // rows are reported by the short name
        let short = format!("`{}`", effect.name.rsplit('.').next()?);
        let (diagnostic, at) = self
            .errors_in(name)
            .find(|(d, _)| about_rows(d) && d.message.contains(&short))?;
        Some(Conflict {
            annotation: self.place_in(name, signature)?,
            code: diagnostic.code.to_string(),
            place: self.place_in(name, at)?,
        })
    }

    /// The errors reported in the declaration of `name`.
    fn errors_in(&self, name: &Name) -> impl Iterator<Item = (&'a Diagnostic, Range)> {
        let found = self.defined(name);
        let ide = self.ide;
        found.into_iter().flat_map(move |(m, definition)| {
            let own = [Some(definition.range), definition.signature];
            (ide.analysis.diagnostics.iter())
                .filter(|d| is_error(d))
                .filter_map(move |d| {
                    let span = d.span.filter(|span| span.file == m.file)?;
                    (own.iter().flatten())
                        .any(|r| r.0 <= span.start && span.end <= r.1)
                        .then_some((d, (span.start, span.end)))
                })
        })
    }

    /// The errors that keep the analysis of `name` from being complete. One
    /// about a row does not: the checker knows both sides of it.
    fn obstacles(&self, name: &Name) -> Vec<Unknown> {
        let Some((module, definition)) = self.graph.definition(name) else {
            return Vec::new();
        };
        let about = |name: &Name, place| {
            let reference = self.ide.reference(name);
            Unknown {
                reason: Reason::Error,
                name: format!("{}.{}", reference.module, reference.name),
                place,
            }
        };
        let own = (self.errors_in(name).find(|(d, _)| !about_rows(d)))
            .map(|(_, at)| about(name, self.place_in(name, at)))
            .or_else(|| module.loose.then(|| about(name, None)));
        let mut seen = BTreeSet::new();
        let used = (definition.uses.iter())
            .filter(|(_, used)| used.kind == NameKind::Value && seen.insert(used))
            .filter(|(_, used)| {
                (self.graph.definition(used)).is_some_and(|(_, d)| !d.annotated)
                    && self.graph.reached_by_error(used)
            })
            .map(|(at, used)| about(used, self.place_in(name, *at)));
        own.into_iter().chain(used).collect()
    }

    pub fn handled(
        &self,
        name: &Name,
        handler: &Handler,
        effect: Effect,
        complete: bool,
    ) -> Option<Handled> {
        Some(Handled {
            effect,
            by: handler.by,
            complete,
            place: self.place_in(name, handler.at)?,
        })
    }
}

/// Whether `d` says that a row lacks something.
fn about_rows(d: &Diagnostic) -> bool {
    [codes::E001, codes::E002, codes::G004].contains(&d.code)
}

impl Ide<'_> {
    /// What `name` requires and why, no list longer than `limit`.
    pub fn effects(&self, graph: &Graph, name: &Name, limit: usize) -> Effects {
        let mut tracer = Tracer::new(self, graph);
        let declaration = self.declaration(graph, name, 0);
        let row = self.row(name);
        let body = tracer.body(name);
        let defined = (graph.definition(name)).is_some_and(|(_, d)| d.decl == Some(Decl::Let));
        let obstacles = tracer.obstacles(name);

        let leaving = body.leaving();
        let mut wanted: BTreeSet<Effect> = (row.iter()).flat_map(EffectRow::effects).collect();
        // what the signature lacks, and what an error keeps out of a row
        let missing = leaving.iter().filter(|effect| {
            if declaration.annotated {
                tracer.conflict(name, effect).is_some()
            } else {
                !obstacles.is_empty()
            }
        });
        wanted.extend(missing.cloned());
        let mut requirements = Vec::new();
        let mut unresolved = Vec::new();
        for effect in wanted {
            let mut path = tracer.path(name, &effect);
            let paths = tracer.paths(name, &effect, &mut Vec::new(), &mut { STEPS });
            let relayed =
                (body.holes.iter()).any(|h| h.row.as_ref().is_none_or(|row| row.names(&effect)));
            if defined && path.is_empty() && !relayed {
                unresolved.push(Unknown {
                    reason: Reason::Unresolved,
                    name: effect.name.clone(),
                    place: declaration.place.clone(),
                });
            }
            let conflict = tracer.conflict(name, &effect);
            let omitted_path = cut(&mut path, limit);
            requirements.push(Requirement {
                effect,
                path,
                omitted_path,
                other_paths: paths.saturating_sub(1),
                conflict,
            });
        }

        let mut unknown = obstacles;
        let incomplete = !unknown.is_empty();
        unknown.extend(body.holes.iter().map(|hole| Unknown {
            reason: match hole.row {
                Some(_) => Reason::Callback,
                None => Reason::Unresolved,
            },
            name: hole.name.clone(),
            place: tracer.place_in(name, hole.at),
        }));
        unknown.extend(unresolved);
        let mut handled: Vec<Handled> = (body.handlers.iter())
            .flat_map(|h| body.handled(h).into_iter().map(move |found| (h, found)))
            .filter_map(|(h, (effect, complete))| tracer.handled(name, h, effect, complete))
            .collect();
        let inferred = match &row {
            Some(_) if !defined => None,
            Some(_) if incomplete => Some(EffectRow::Unknown),
            Some(row) if declaration.annotated => Some(needed(row, &requirements, &leaving)),
            _ => declaration.effects.clone(),
        };
        Effects {
            omitted_requirements: cut(&mut requirements, limit),
            omitted_handled: cut(&mut handled, limit),
            omitted_unknown: cut(&mut unknown, limit),
            declared: row.filter(|_| declaration.annotated),
            inferred,
            reference: declaration.reference,
            signature: declaration.signature,
            standing: declaration.standing,
            place: declaration.place,
            requirements,
            handled,
            unknown,
        }
    }
}

/// The row of a body whose signature has the row `declared`: those of the
/// `requirements` it is known to bring, and the variables of the signature.
fn needed(
    declared: &EffectRow,
    requirements: &[Requirement],
    leaving: &BTreeSet<Effect>,
) -> EffectRow {
    let open = match declared {
        EffectRow::Known { open, .. } => open.clone(),
        EffectRow::Pure | EffectRow::Unknown => Vec::new(),
    };
    let mut names: BTreeMap<EffectKind, Vec<String>> = BTreeMap::new();
    for r in (requirements.iter()).filter(|r| leaving.contains(&r.effect)) {
        let names = names.entry(r.effect.kind).or_default();
        names.push(r.effect.name.clone());
    }
    if names.is_empty() && open.is_empty() && *declared == EffectRow::Pure {
        return EffectRow::Pure;
    }
    EffectRow::Known {
        services: names.remove(&EffectKind::Service).unwrap_or_default(),
        errors: names.remove(&EffectKind::Error).unwrap_or_default(),
        open,
    }
}
