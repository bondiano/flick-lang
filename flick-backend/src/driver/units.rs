//! A build in units: each answer of the backend is kept under everything its
//! call was given, and only the calls no earlier build made run.

mod answers;
mod pool;
mod split;

use std::collections::HashMap;
use std::sync::OnceLock;
use std::{panic, thread};

use flick_ir::{ModuleChecker, ProgramView};

use super::{Failure, Generated, preflight_handshake, snapshot};
use crate::call_stack::spawn_with_call_stack;
use crate::request::{invalid_ir, program_files, validate_around, validate_source_spans_view};
use crate::units::{
    BackendUnits, EmissionPlan, EmittedUnit, ModuleSummary, Remainder, UNITS_CAPABILITY, UnitReport,
};
use crate::{
    BuildRequest, BuildResult, DeclaredInputs, Descriptor, Diagnostic, Policy, Profile, cache_key,
    sha256, validate_result,
};
use answers::Answer;
use split::{Split, Unit};

/// Where a host keeps the answers of earlier builds. `module` only groups
/// them; `key` is complete.
pub trait UnitStore: Sync {
    fn load(&self, module: &str, key: &str) -> Option<Vec<u8>>;
    /// Keeps `answer`, also one [`Self::load`] gave: what a build does not
    /// keep is of no use to the next.
    fn keep(&self, module: &str, key: &str, answer: Vec<u8>);
}

/// How much of a build in units ran.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct UnitCounts {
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
    /// Whether the plan's closing call ran.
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

impl Units<'_> {
    fn build(&self) -> Result<(BuildResult, UnitCounts), Stop> {
        let units = self.units()?;
        let summaries = self.summaries(&units)?;
        let summarized = summaries.iter().filter(|s| s.ran).count();
        let plan = self.plan(&units, summaries)?;
        let emitted = self.emissions(&units, &plan.value)?;
        let rest = match plan.value.rest {
            Remainder::Known(value) => Answered { value, ran: false },
            Remainder::Closing(facts) => self.conclude(&facts, &emitted)?,
        };
        let counts = UnitCounts {
            modules: units.len(),
            summarized,
            planned: plan.ran,
            units: emitted.len(),
            emitted: emitted.iter().filter(|(_, unit)| unit.ran).count(),
            concluded: rest.ran,
        };
        let mut result = rest.value;
        let rest = result.artifacts;
        result.artifacts = (emitted.into_iter())
            .flat_map(|(_, unit)| unit.value.artifacts)
            .chain(rest)
            .collect();
        Ok((result, counts))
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

    fn summaries(&self, units: &[Unit]) -> Result<Vec<Answered<Vec<u8>>>, Stop> {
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
        let summaries = pool::all(units.len(), |at| {
            let unit = &units[at];
            self.answer(&unit.name, &key(&["summary", &unit.key]), || {
                let inputs = self.split.inputs(unit).map_err(protocol)?;
                check(unit, &inputs).map_err(protocol)?;
                let request = unit.call(self.program);
                self.call(|backend| backend.summarize(request, &mut inputs.clone()))
            })
        });
        summaries.into_iter().collect()
    }

    fn plan(
        &self,
        units: &[Unit],
        summaries: Vec<Answered<Vec<u8>>>,
    ) -> Result<Answered<EmissionPlan>, Stop> {
        let request = self.split.plan();
        let mut parts = vec!["plan".to_owned(), cache_key(&request)];
        parts.extend(summaries.iter().map(|s| sha256(&s.value)));
        self.answer("", &key(&parts), || {
            let summaries: Vec<_> = (units.iter().zip(summaries))
                .map(|(unit, summary)| ModuleSummary {
                    module: unit.name.clone(),
                    summary: summary.value,
                })
                .collect();
            let inputs = self.split.shared_inputs(&request).map_err(protocol)?;
            self.call_beside(|backend| backend.plan(&request, &summaries, &mut inputs.clone()))
        })
    }

    /// The remainder a plan leaves to a closing call with `facts`.
    fn conclude(
        &self,
        facts: &[u8],
        emitted: &[(String, Answered<EmittedUnit>)],
    ) -> Result<Answered<BuildResult>, Stop> {
        let request = self.split.plan();
        let mut parts = vec!["conclude".to_owned(), cache_key(&request), sha256(facts)];
        for (module, unit) in emitted {
            parts.push(sha256(module.as_bytes()));
            parts.push(sha256(&unit.value.report));
        }
        self.answer("", &key(&parts), || {
            let reports: Vec<_> = (emitted.iter())
                .map(|(module, unit)| UnitReport {
                    module: module.clone(),
                    report: unit.value.report.clone(),
                })
                .collect();
            let inputs = self.split.shared_inputs(&request).map_err(protocol)?;
            self.call_beside(|backend| {
                backend.conclude(&request, facts, &reports, &mut inputs.clone())
            })
        })
    }

    /// The units the roots of `plan` lead to with their modules, in the order
    /// of the program.
    fn emissions(
        &self,
        units: &[Unit],
        plan: &EmissionPlan,
    ) -> Result<Vec<(String, Answered<EmittedUnit>)>, Stop> {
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
        let emitted = pool::reached(planned.len(), roots, |at| {
            let given = &plan.units[at];
            let unit = units[given.module.as_str()];
            let key = key(&["emission", &unit.key, &sha256(&given.facts)]);
            let answered: Result<Answered<EmittedUnit>, _> = self.answer(&unit.name, &key, || {
                let inputs = self.split.inputs(unit).map_err(protocol)?;
                let request = unit.call(self.program);
                self.call(|backend| backend.emit(request, &given.facts, &mut inputs.clone()))
            });
            let needs = (answered.iter())
                .flat_map(|unit| &unit.value.needs)
                .filter_map(|module| planned.get(module.as_str()).copied())
                .collect();
            (answered, needs)
        });
        let mut emitted: Vec<_> = (plan.units.iter().zip(emitted))
            .filter_map(|(given, unit)| Some((units[given.module.as_str()], unit?)))
            .collect();
        emitted.sort_by_key(|(unit, _)| unit.module);
        (emitted.into_iter())
            .map(|(unit, answered)| Ok((unit.name.clone(), answered?)))
            .collect()
    }

    /// The answer kept under `key`, or the one `call` gives.
    fn answer<T: Answer>(
        &self,
        module: &str,
        key: &str,
        call: impl FnOnce() -> Result<T, Stop>,
    ) -> Result<Answered<T>, Stop> {
        if let Some(bytes) = self.store.load(module, key)
            && let Some(value) = T::decode(&bytes)
        {
            self.store.keep(module, key, bytes);
            return Ok(Answered { value, ran: false });
        }
        let value = call()?;
        self.store.keep(module, key, value.encode());
        Ok(Answered { value, ran: true })
    }

    /// One call and then its determinism replay, on a thread of the pool.
    /// Starting a thread for each replay took longer than the replays.
    fn call<T: PartialEq>(
        &self,
        run: impl Fn(&dyn BackendUnits) -> Result<T, Vec<Diagnostic>>,
    ) -> Result<T, Stop> {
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
