//! A build in units: each answer of the backend is kept under everything its
//! call was given, and only the calls no earlier build made run.

mod answers;
mod offers;
mod pool;
mod split;

use std::collections::{BTreeMap, HashMap};
use std::sync::OnceLock;
use std::{iter, panic, thread};

use flick_ir::{ModuleChecker, ProgramView};

use super::{Failure, Generated, preflight_handshake, snapshot};
use crate::call_stack::spawn_with_call_stack;
use crate::request::{invalid_ir, program_files, validate_around, validate_source_spans_view};
use crate::shared::Shared;
use crate::units::{
    BackendUnits, Conclusion, EmissionPlan, ModuleSummary, Remainder, UNITS_CAPABILITY, UnitReport,
};
use crate::{
    BuildRequest, BuildResult, DeclaredInputs, Descriptor, Diagnostic, Policy, Profile, cache_key,
    sha256, validate_result,
};
use answers::{Answer, Traced};
pub(crate) use offers::Reader;
use offers::{Offers, Outline};
use split::{Split, Unit};

/// More plans than this for one build are those of a backend that never ends.
const PLANS: usize = 100;

/// The bytes of a program past which its calls are long ones.
const LARGE: usize = 96 << 10;

/// Where a host keeps the answers of earlier builds. `module` only groups
/// them; `key` is complete.
pub trait UnitStore: Sync {
    fn load(&self, module: &str, key: &str) -> Option<Shared>;
    /// Keeps `answer`, also one [`Self::load`] gave: what a build does not
    /// keep is of no use to the next.
    fn keep(&self, module: &str, key: &str, answer: Shared);
}

/// How much of a build in units ran.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct UnitCounts {
    /// The digest of the request and of every module of its program.
    pub request: String,
    /// The modules of the program.
    pub modules: usize,
    /// Those whose summary was made anew.
    pub summarized: usize,
    /// Whether the plan was made anew.
    pub planned: bool,
    /// The units the build consists of.
    pub units: usize,
    /// Those emitted anew.
    pub emitted: usize,
    /// Whether a closing call ran.
    pub concluded: bool,
}

/// Why a build did not finish in units.
enum Stop {
    /// The backend refused a call: the whole program is to be generated.
    Refused,
    Failed(Failure),
}

impl From<Failure> for Stop {
    fn from(failure: Failure) -> Self {
        Self::Failed(failure)
    }
}

fn protocol(why: impl Into<String>) -> Stop {
    Stop::Failed(Failure::Protocol(why.into()))
}

/// Whether the backend emits a build of `profile` in units.
pub fn emits_units(descriptor: &Descriptor, profile: Profile) -> bool {
    let profile = match profile {
        Profile::Debug => "debug",
        Profile::Release => "release",
    };
    (descriptor.capabilities.iter())
        .any(|c| c.version == "0.1.0" && c.name.strip_prefix(UNITS_CAPABILITY) == Some(profile))
}

/// The generation of `request` in units, whose `program` is `program`, not
/// encoded. `None` when the backend refuses one of them: the generation of
/// the whole program then does it, or tells what is wrong. With `replay`, the
/// same backend with instances of its own, it makes each call that runs again.
pub fn generate_units(
    backend: &(dyn BackendUnits + Sync),
    request: &BuildRequest,
    program: &ProgramView<'_>,
    policy: &Policy,
    read: impl FnMut(&str) -> Option<Vec<u8>>,
    store: &dyn UnitStore,
    replay: Option<&(dyn BackendUnits + Sync)>,
) -> Result<Option<(Generated, UnitCounts)>, Failure> {
    let generate = || {
        let (descriptor, _) = preflight_handshake(backend, request, policy, false)?;
        let mut inputs = snapshot(backend, request, None, read)?;
        validate_around(request, program, &mut inputs, policy.limits, |_, _| Ok(()))
            .map_err(protocol)?;
        let units = Units {
            backend,
            program,
            descriptor: &descriptor,
            split: Split::new(request, program, &inputs).map_err(protocol)?,
            store,
            replay,
        };
        let (result, counts) = units.build()?;
        // diagnostics name files of the program, which no unit knows
        if !result.diagnostics.is_empty() {
            return Err(Stop::Refused);
        }
        let order = validate_result(request, &result, policy, &mut inputs).map_err(protocol)?;
        let generated = Generated {
            result,
            order,
            replayed: replay.is_some(),
        };
        Ok((generated, counts))
    };
    match generate() {
        Ok(built) => Ok(Some(built)),
        Err(Stop::Refused) => Ok(None),
        Err(Stop::Failed(failure)) => Err(failure),
    }
}

struct Units<'a> {
    backend: &'a (dyn BackendUnits + Sync),
    program: &'a ProgramView<'a>,
    descriptor: &'a Descriptor,
    split: Split<'a>,
    store: &'a dyn UnitStore,
    replay: Option<&'a (dyn BackendUnits + Sync)>,
}

/// An answer, and whether its call ran.
struct Answered<T> {
    value: T,
    ran: bool,
}

/// The units of a build by the place of their module in the program, each
/// with its module.
type Emitted = BTreeMap<usize, (String, Answered<Traced>)>;

impl Units<'_> {
    fn build(&self) -> Result<(BuildResult, UnitCounts), Stop> {
        let units = self.units()?;
        let outlines = self.outlines(&units)?;
        let keys = units.iter().map(|unit| unit.key.clone());
        let mut counts = UnitCounts {
            request: key(&iter::once(cache_key(&self.split.plan()))
                .chain(keys)
                .collect::<Vec<_>>()),
            modules: units.len(),
            summarized: outlines.iter().filter(|o| o.ran).count(),
            ..UnitCounts::default()
        };
        let first = self.plan(&units, &outlines)?;
        counts.planned = first.ran;
        let outlines = outlines.into_iter().map(|outline| outline.value);
        let names = units.iter().map(|unit| unit.name.clone());
        let mut offers = Offers::default();
        offers.add(names.zip(outlines));
        let mut plan = first.value;
        let mut emitted = Emitted::new();
        for _ in 0..PLANS {
            let offered = self.emissions(&units, &plan, &offers, &mut emitted)?;
            offers.add(offered);
            let mut result = match plan.rest {
                Remainder::Known(result) => result,
                Remainder::Closing(facts) => {
                    let closed = self.conclude(&facts, &emitted)?;
                    counts.concluded |= closed.ran;
                    match closed.value {
                        Conclusion::Finished(result) => result,
                        Conclusion::More(more) => {
                            plan = more;
                            continue;
                        }
                    }
                }
            };
            counts.units = emitted.len();
            counts.emitted = emitted.values().filter(|(_, unit)| unit.ran).count();
            result.artifacts = (emitted.into_values())
                .flat_map(|(_, unit)| unit.value.unit.artifacts)
                .chain(result.artifacts)
                .collect();
            return Ok((result, counts));
        }
        Err(protocol("the backend planned units without an end"))
    }

    /// The units in the order of the request's modules.
    fn units(&self) -> Result<Vec<Unit>, Stop> {
        let units = pool::all(self.split.len(), |at| {
            let unit = self
                .split
                .unit(at)
                .map_err(protocol)?
                .ok_or(Stop::Refused)?;
            // the generation of the whole program tells which item needs it
            let lacks = (unit.request.target.required_capabilities.iter())
                .any(|c| !self.descriptor.capabilities.contains(c));
            if lacks { Err(Stop::Refused) } else { Ok(unit) }
        });
        units.into_iter().collect()
    }

    fn outlines(&self, units: &[Unit]) -> Result<Vec<Answered<Outline>>, Stop> {
        let files = program_files(self.program).map_err(protocol)?;
        // the declarations of the whole program, once a module needs them
        let checker = OnceLock::new();
        let check = |unit: &Unit, inputs: &DeclaredInputs| {
            let checker = checker.get_or_init(|| ModuleChecker::new(self.program, &|_| false));
            let problems = checker.module(unit.module, &|_| false, &files);
            if !problems.is_empty() {
                return Err(invalid_ir(&problems));
            }
            validate_source_spans_view(&unit.program(self.program), &unit.texts(inputs)?)
        };
        let outlines = pool::all(units.len(), |at| {
            let unit = &units[at];
            let key = key(&["summary", &unit.key]);
            self.answer(
                &unit.name,
                &key,
                |_| true,
                || {
                    let inputs = self.split.inputs(unit).map_err(protocol)?;
                    check(unit, &inputs).map_err(protocol)?;
                    let request = unit.call(self.program);
                    self.call_for(request, |backend| {
                        backend.summarize(request, &mut inputs.clone())
                    })
                    .map(|outline| Outline::new(&outline))
                },
            )
        });
        outlines.into_iter().collect()
    }

    fn plan(
        &self,
        units: &[Unit],
        outlines: &[Answered<Outline>],
    ) -> Result<Answered<EmissionPlan>, Stop> {
        let request = self.split.plan();
        let mut parts = vec!["plan".to_owned(), cache_key(&request)];
        parts.extend(outlines.iter().map(|o| o.value.summary_digest().to_owned()));
        self.answer(
            "",
            &key(&parts),
            |_| true,
            || {
                let summaries: Vec<_> = (units.iter().zip(outlines))
                    .map(|(unit, outline)| ModuleSummary {
                        module: unit.name.clone(),
                        summary: outline.value.summary().to_vec(),
                    })
                    .collect();
                let inputs = self.split.shared_inputs(&request).map_err(protocol)?;
                self.call_beside(|backend| backend.plan(&request, &summaries, &mut inputs.clone()))
            },
        )
    }

    /// What a plan leaves to a closing call with `facts`.
    fn conclude(&self, facts: &[u8], emitted: &Emitted) -> Result<Answered<Conclusion>, Stop> {
        let request = self.split.plan();
        let mut parts = vec!["conclude".to_owned(), cache_key(&request), sha256(facts)];
        for (module, unit) in emitted.values() {
            parts.push(sha256(module.as_bytes()));
            parts.push(unit.value.report_digest.clone());
        }
        self.answer(
            "",
            &key(&parts),
            |_| true,
            || {
                let reports: Vec<_> = (emitted.values())
                    .map(|(module, unit)| UnitReport {
                        module: module.clone(),
                        report: unit.value.report.to_vec(),
                    })
                    .collect();
                let inputs = self.split.shared_inputs(&request).map_err(protocol)?;
                self.call_beside(|backend| {
                    backend.conclude(&request, facts, &reports, &mut inputs.clone())
                })
            },
        )
    }

    /// Puts the units the roots of `plan` lead to in the place of those
    /// `emitted` has of the modules it names, and gives what they offer.
    fn emissions(
        &self,
        units: &[Unit],
        plan: &EmissionPlan,
        offers: &Offers,
        emitted: &mut Emitted,
    ) -> Result<Vec<(String, Outline)>, Stop> {
        let units: HashMap<&str, &Unit> = units.iter().map(|u| (u.name.as_str(), u)).collect();
        let planned: HashMap<&str, usize> = (plan.units.iter().enumerate())
            .map(|(at, unit)| (unit.module.as_str(), at))
            .collect();
        if planned.len() != plan.units.len() || planned.keys().any(|m| !units.contains_key(m)) {
            return Err(protocol(
                "the backend planned an unknown or repeated module",
            ));
        }
        let roots: Vec<_> = (plan.roots.iter())
            .map(|root| planned.get(root.as_str()).copied())
            .collect::<Option<_>>()
            .ok_or_else(|| protocol("the backend named a root it did not plan"))?;
        let reached = pool::reached(planned.len(), roots, |at| {
            let given = &plan.units[at];
            let answered = self.emission(units[given.module.as_str()], &given.facts, offers);
            let needs = (answered.iter())
                .flat_map(|answered| &answered.value.unit.needs)
                .filter_map(|module| planned.get(module.as_str()).copied())
                .collect();
            (answered, needs)
        });
        let mut offered = Vec::new();
        for (given, answered) in plan.units.iter().zip(reached) {
            let unit = units[given.module.as_str()];
            let earlier = emitted.remove(&unit.module);
            if let Some(mut answered) = answered.transpose()? {
                answered.ran |= earlier.is_some_and(|(_, unit)| unit.ran);
                let offers = Outline::decode(answered.value.offers.clone());
                offered.extend(offers.map(|offers| (unit.name.clone(), offers)));
                emitted.insert(unit.module, (unit.name.clone(), answered));
            }
        }
        Ok(offered)
    }

    /// The code of `unit` and what it offers, kept until an offer it read is
    /// another.
    fn emission(
        &self,
        unit: &Unit,
        facts: &[u8],
        offers: &Offers,
    ) -> Result<Answered<Traced>, Stop> {
        let key = key(&["emission", &unit.key, &sha256(facts)]);
        let holds = |kept: &Traced| kept.reads.hold(offers);
        self.answer(&unit.name, &key, holds, || {
            let reader = Reader::new(offers);
            let inputs = (self.split.inputs(unit).map_err(protocol)?).offering(reader.clone());
            let request = unit.call(self.program);
            let emit =
                |backend: &dyn BackendUnits| backend.emit(request, facts, &mut inputs.clone());
            let unit = self.call_for(request, emit)?;
            Ok(Traced::new(reader.reads(), unit))
        })
    }

    /// The answer kept under `key` if it still `holds`, or the one `call` gives.
    fn answer<T: Answer>(
        &self,
        module: &str,
        key: &str,
        holds: impl FnOnce(&T) -> bool,
        call: impl FnOnce() -> Result<T, Stop>,
    ) -> Result<Answered<T>, Stop> {
        if let Some(bytes) = self.store.load(module, key)
            && let Some(value) = T::decode(bytes.clone())
            && holds(&value)
        {
            self.store.keep(module, key, bytes);
            return Ok(Answered { value, ran: false });
        }
        let value = call()?;
        self.store.keep(module, key, value.encode().into());
        Ok(Answered { value, ran: true })
    }

    /// One call for the unit of `request` and its determinism replay, which
    /// only follows the call when the unit is small: starting a thread for each
    /// of those took longer than the replays.
    fn call_for<T: PartialEq + Send>(
        &self,
        request: &BuildRequest,
        run: impl Fn(&dyn BackendUnits) -> Result<T, Vec<Diagnostic>> + Sync,
    ) -> Result<T, Stop> {
        if request.program.len() > LARGE {
            return self.call_beside(run);
        }
        let first = checked(self.backend, &run)?;
        match self.replay {
            Some(replay) => stable(first, &checked(replay, &run)?),
            None => Ok(first),
        }
    }

    /// One long call beside its determinism replay.
    fn call_beside<T: PartialEq + Send>(
        &self,
        run: impl Fn(&dyn BackendUnits) -> Result<T, Vec<Diagnostic>> + Sync,
    ) -> Result<T, Stop> {
        let Some(replay) = self.replay else {
            return checked(self.backend, &run);
        };
        let (first, again) = thread::scope(|scope| {
            let again = spawn_with_call_stack(scope, || checked(replay, &run));
            let first = checked(self.backend, &run);
            let again = (again.join()).unwrap_or_else(|payload| panic::resume_unwind(payload));
            (first, again)
        });
        stable(first?, &again?)
    }
}

fn checked<T>(
    backend: &dyn BackendUnits,
    run: impl Fn(&dyn BackendUnits) -> Result<T, Vec<Diagnostic>>,
) -> Result<T, Stop> {
    // a canceled build ends in the generation of the whole program
    (backend.check_cancelled())
        .and_then(|()| run(backend))
        .map_err(|_| Stop::Refused)
}

fn stable<T: PartialEq>(first: T, again: &T) -> Result<T, Stop> {
    if first == *again {
        Ok(first)
    } else {
        Err(Stop::Failed(Failure::Unstable))
    }
}

/// A digest over `parts`, each a digest or a name without line breaks.
fn key(parts: &[impl AsRef<str>]) -> String {
    let parts: Vec<_> = parts.iter().map(AsRef::as_ref).collect();
    sha256(parts.join("\n").as_bytes())
}
