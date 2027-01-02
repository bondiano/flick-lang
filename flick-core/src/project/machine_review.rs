//! A file about a machine, opened beside its chart: what a search found or a
//! program recorded, held beside what the program in the editor does now.

use std::ptr;

use flick_explore::form::Inputs;
use flick_explore::review::{Facts, File, Reviewed};
use flick_explore::trace::{Checked, Verdict, check_in_view};
use flick_explore::{Assumption, At, Evidence, Explored, Form, Record, Report};
use flick_ir::TypeRef;
use flick_spec::{Machine, Reader};
use serde::{Deserialize, Serialize};

use super::machine_claims::{Again, KnownSpec, Stale};
use super::machines::{FoundMachine, FoundSpec, Marked};

/// A file that a person opened.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Opened {
    pub text: String,
    /// Which of its records to go through: without one the first that says that
    /// something does not hold.
    #[serde(default)]
    pub at: Option<usize>,
}

/// A value of the program.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Named {
    pub module: String,
    pub name: String,
}

impl Named {
    fn is(&self, value: &Marked) -> bool {
        self.module == value.module && self.name == value.name
    }
}

impl From<&Marked> for Named {
    fn from(value: &Marked) -> Self {
        Named {
            module: value.module.clone(),
            name: value.name.clone(),
        }
    }
}

/// What a file says, beside the run of its inputs.
#[derive(Debug, Clone, Serialize)]
pub struct Review {
    /// All that the file is about, and which of it this is.
    pub titles: Vec<String>,
    pub at: usize,
    /// The specs that nothing was checked of, each with the reason.
    pub unread: Vec<String>,
    pub machine: Named,
    /// The system that the inputs are of, which the reader may have picked.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub system: Option<Named>,
    /// That of the claim, when they were given to another one.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub claimed: Option<Named>,
    /// All systems that take these inputs.
    pub systems: Vec<Named>,
    pub standing: Standing,
    pub facts: Facts,
    /// What the check takes as given.
    pub assumptions: Vec<Assumption>,
    /// The `fairness` clauses, as `weak Deliver`.
    pub fairness: Vec<String>,
    /// Where the source had the property.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub place: Option<At>,
    #[serde(flatten)]
    pub reviewed: Reviewed,
}

/// Whether what the file says is so of the program in the editor.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "is", content = "why", rename_all = "kebab-case")]
pub enum Standing {
    /// It was made again here from the file.
    Again,
    /// It is about this program, and only another search can make it again.
    Search,
    /// It is about this machine, and only the file of the run can show it.
    Run,
    /// This part of the program is another one now.
    Changed(&'static str),
    NoCondition,
    /// The steps do not lead to where the condition does not hold.
    Lost,
    /// It cannot be held beside the program, for this reason.
    Unknown(String),
}

/// What a run of a file is given to, before it runs.
pub(super) struct Reading<'a> {
    pub review: Review,
    pub found: &'a FoundMachine,
    pub spec: Option<KnownSpec<'a>>,
    /// What the check of a trace came to.
    pub checked: Option<Checked>,
}

/// The specs of a program with the machines that they are for.
pub(super) struct Specs<'a> {
    pub machines: &'a [FoundMachine],
    pub all: &'a [FoundSpec],
    /// Why the viewed file may not be told of a machine.
    pub withheld: &'a dyn Fn(&FoundMachine, &Machine) -> Option<String>,
}

impl<'a> Specs<'a> {
    /// The first spec of the machine that is checked on this system.
    pub fn on(
        &self,
        reader: &mut Reader<'_>,
        system: &Named,
        found: &FoundMachine,
    ) -> Option<KnownSpec<'a>> {
        self.all.iter().find_map(|spec| {
            let of = spec.system.as_ref()?;
            let known = system.is(&of.value).then(|| self.known(reader, spec))?;
            known.ok().filter(|known| ptr::eq(known.found, found))
        })
    }

    fn known(&self, reader: &mut Reader<'_>, spec: &'a FoundSpec) -> Result<KnownSpec<'a>, String> {
        KnownSpec::new(self.machines, reader, spec).map_err(|why| why.what)
    }

    /// The systems with the machine whose actions have the type.
    fn taking(
        &self,
        reader: &mut Reader<'_>,
        found: &FoundMachine,
        action: &TypeRef,
    ) -> Vec<Named> {
        let mut all: Vec<Named> = Vec::new();
        for spec in self.all {
            let Some(system) = &spec.system else { continue };
            let named = Named::from(&system.value);
            if all.contains(&named) {
                continue;
            }
            let known = self.known(reader, spec).ok();
            let known = known.filter(|known| ptr::eq(known.found, found));
            let of = known.as_ref().and_then(|one| one.spec.system.as_ref());
            if of.is_some_and(|of| of.action == *action) {
                all.push(named);
            }
        }
        all
    }

    /// What the file says and where it is to run. An error says why there is
    /// nothing to go through. `picked` is the system that was chosen in place
    /// of that of the file. Only this `reader` knows the functions of a system.
    pub fn read(
        &self,
        reader: &mut Reader<'_>,
        opened: &Opened,
        picked: Option<&Named>,
        hides: &dyn Fn(&str, &str) -> bool,
    ) -> Result<Reading<'a>, String> {
        match File::read(&opened.text)? {
            File::Trace(trace) => {
                let module = &trace.start.machine.name;
                let (found, machine) = self.machine(module, None)?;
                let adapter = &trace.start.adapter;
                let mut review = review(found, vec![adapter.to_string()], 0);
                review.assumptions = vec![Assumption::AdapterTellsAll];
                let inputs = Inputs {
                    model: Explored::Machine(machine),
                    machine,
                    hides,
                };
                let same = found.digest.as_ref() == Some(&trace.start.machine.digest);
                let checked = same.then(|| check_in_view(inputs, &trace));
                review.reviewed = Reviewed::of_trace(inputs, &trace, checked.as_ref());
                // another machine says nothing of the file, but its lines tell
                // whether all of them are there
                let verdict = match &checked {
                    Some(checked) => checked.verdict.clone(),
                    None => trace.whole().err().unwrap_or(Verdict::Conforms),
                };
                if let Verdict::Broken { line, why } = &verdict {
                    return Err(format!("the file is of no run: line {line}: {why}"));
                }
                if let Some(checked) = &checked {
                    // the steps of the file are in the view already
                    let evidence = checked.after(Vec::new(), adapter);
                    review.facts = evidence.as_ref().map_or_else(Facts::default, Facts::new);
                    review.standing = Standing::Again;
                } else {
                    review.standing = Standing::Changed("the machine");
                    review.facts.kind = "trace";
                    if let Verdict::Incomplete { line, why } = &verdict {
                        review.facts.line = Some(*line);
                        review.facts.why = Some(why.clone());
                    }
                }
                Ok(Reading {
                    review,
                    found,
                    spec: None,
                    checked,
                })
            }
            File::Evidence(report) => self.record(reader, &report, opened.at, picked, hides),
        }
    }

    fn record(
        &self,
        reader: &mut Reader<'_>,
        report: &Report,
        at: Option<usize>,
        picked: Option<&Named>,
        hides: &dyn Fn(&str, &str) -> bool,
    ) -> Result<Reading<'a>, String> {
        let unread = report.unread.iter();
        let unread = unread.map(|one| format!("{}: {}", one.spec, one.why));
        let unread: Vec<_> = unread.collect();
        let broken = || (report.records.iter()).position(|one| one.evidence.is_against());
        let at = at.or_else(broken).unwrap_or(0);
        let Some(record) = report.records.get(at) else {
            return Err(if unread.is_empty() {
                "the file has no such record".to_owned()
            } else {
                unread.join("; ")
            });
        };
        let claim = &record.claim;
        let (found, machine) = self.machine(&claim.machine.module, Some(&claim.machine.name))?;
        let titles = report.records.iter().map(title).collect();
        let mut review = review(found, titles, at);
        review.unread = unread;
        review.facts = Facts::new(&record.evidence);
        review.assumptions.clone_from(&claim.assumptions);
        let fairness = claim.fairness.iter();
        let fairness = fairness.map(|fair| {
            let how = if fair.strong { "strong" } else { "weak" };
            format!("{how} {}", fair.action)
        });
        review.fairness = fairness.collect();
        review.place.clone_from(&record.at);
        let (spec, standing) = self.held(reader, record, found);
        review.standing = standing;
        let of = spec.as_ref().and_then(KnownSpec::system);
        let picked = picked.filter(|picked| of.is_none_or(|of| !picked.is(of)));
        let other = picked.and_then(|one| self.on(reader, one, found));
        review.claimed = of.filter(|_| other.is_some()).map(Named::from);
        let spec = other.or(spec);
        review.system = spec.as_ref().and_then(KnownSpec::system).map(Named::from);
        let system = spec.as_ref().and_then(|spec| spec.spec.system.as_ref());
        if let Some(system) = system {
            review.systems = self.taking(reader, found, &system.action);
        }
        let inputs = Inputs {
            model: system.map_or(Explored::Machine(machine), Explored::System),
            machine,
            hides,
        };
        review.reviewed = Reviewed::of_evidence(inputs, &record.evidence);
        Ok(Reading {
            review,
            found,
            spec,
            checked: None,
        })
    }

    /// The spec that the record is of, and whether it is still so.
    fn held(
        &self,
        reader: &mut Reader<'_>,
        record: &Record,
        found: &FoundMachine,
    ) -> (Option<KnownSpec<'a>>, Standing) {
        let claim = &record.claim;
        if claim.property.form == Form::RecordedRun {
            let same = claim.machine.digest.is_some() && claim.machine.digest == found.digest;
            let standing = if same {
                Standing::Run
            } else {
                Standing::Changed("the machine")
            };
            return (None, standing);
        }
        let of = &claim.property;
        let mut specs = self.all.iter();
        let spec = specs.find(|one| one.value.module == of.module && one.value.named() == of.spec);
        let Some(spec) = spec else {
            let why = format!("no spec `{}` in {}", of.spec, of.module);
            return (None, Standing::Unknown(why));
        };
        match self.known(reader, spec) {
            Err(why) => (None, Standing::Unknown(why)),
            // the steps are of a machine that this spec says nothing of
            Ok(known) if !ptr::eq(known.found, found) => (None, Standing::Changed("the machine")),
            Ok(known) => {
                let standing = match known.again_in_view(record, reader) {
                    Ok(Again::Led) => Standing::Again,
                    Ok(Again::Search(_)) => Standing::Search,
                    Err(Stale::Changed(what)) => Standing::Changed(what),
                    Err(Stale::NoCondition) => Standing::NoCondition,
                    Err(Stale::Lost) => Standing::Lost,
                    Err(why @ Stale::TooLarge) => Standing::Unknown(why.to_string()),
                };
                (Some(known), standing)
            }
        }
    }

    /// The machine that a file names by its module, and by the name of its
    /// block where the file has that.
    fn machine(
        &self,
        module: &str,
        name: Option<&str>,
    ) -> Result<(&'a FoundMachine, &'a Machine), String> {
        let mut machines = self.machines.iter();
        let found = machines.find(|found| {
            found.value.module == module && name.is_none_or(|name| found.value.named() == name)
        });
        let found =
            found.ok_or_else(|| format!("the program has no machine in the module {module}"))?;
        let machine = found.open().map_err(|why| why.what)?;
        match (self.withheld)(found, machine) {
            Some(why) => Err(why),
            None => Ok((found, machine)),
        }
    }
}

fn review(found: &FoundMachine, titles: Vec<String>, at: usize) -> Review {
    Review {
        titles,
        at,
        unread: Vec::new(),
        machine: Named::from(&found.value),
        system: None,
        claimed: None,
        systems: Vec::new(),
        standing: Standing::Search,
        facts: Facts::default(),
        assumptions: Vec::new(),
        fairness: Vec::new(),
        place: None,
        reviewed: Reviewed::default(),
    }
}

fn title(record: &Record) -> String {
    let of = &record.claim.property;
    match &record.evidence {
        Evidence::Trace { adapter, .. }
        | Evidence::PartialTrace { adapter, .. }
        | Evidence::Divergence { adapter, .. } => format!("{}: {adapter}", of.name),
        _ => format!("{}: {}", of.spec, of.name),
    }
}
