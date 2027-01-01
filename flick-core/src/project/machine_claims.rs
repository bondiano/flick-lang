//! The spec of a machine as the project has it now, and whether what a file
//! says of it is still so.

use std::fmt;

use flick_explore::{Claim, Explored, Property, Record, Spec, Subject, spec as read};
use flick_ir::IrType;
use flick_spec::{Machine, Place, Reader, Unsupported, declared, same_model};

use super::machines::{FoundMachine, FoundSpec, Marked};

/// A spec, read, with the machine that it is for.
pub struct KnownSpec<'a> {
    pub found: &'a FoundMachine,
    pub machine: &'a Machine,
    pub spec: Spec,
    pub(super) of: &'a FoundSpec,
}

/// Why a record is not of what the project has now.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Stale {
    /// This part of its claim is about something else.
    Changed(&'static str),
    NoCondition,
    /// The machine does not come there by its steps.
    Lost,
    /// Its states take more memory than a view has for a run.
    TooLarge,
}

/// How a record that is not stale was made again.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Again {
    /// By its steps.
    Led,
    /// Only another search can, which gives this property its evidence.
    Search(usize),
}

impl fmt::Display for Stale {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Stale::Changed(what) => write!(f, "{what} is not the one that was checked"),
            Stale::NoCondition => f.write_str("the spec has no such condition"),
            Stale::Lost => {
                f.write_str("its steps do not lead to where the condition does not hold")
            }
            Stale::TooLarge => f.write_str(
                "its states are too large for a view, and `flick spec replay` checks it",
            ),
        }
    }
}

impl Marked {
    /// The name in the source of the block that gives the value.
    pub fn named(&self) -> &str {
        self.name.split('$').next().unwrap_or(&self.name)
    }

    /// What evidence about the value calls it.
    pub fn subject(&self, digest: Option<&String>) -> Subject {
        Subject {
            module: self.module.clone(),
            name: self.named().to_owned(),
            digest: digest.cloned(),
        }
    }
}

impl FoundMachine {
    /// The rules, when this project may read them.
    pub fn open(&self) -> Result<&Machine, Unsupported> {
        let machine = self.machine.as_ref().map_err(Clone::clone)?;
        match &self.value.package {
            Some(package) if !machine.publish => Err(refused(format!(
                "a machine whose rules `{package}` keeps to itself: its block does not say `publish model`"
            ))),
            _ => Ok(machine),
        }
    }
}

impl<'a> KnownSpec<'a> {
    /// The machine of a spec, the spec itself, or what keeps them from being
    /// checked.
    pub fn new(
        machines: &'a [FoundMachine],
        reader: &mut Reader<'_>,
        of: &'a FoundSpec,
    ) -> Result<Self, Unsupported> {
        let found = (machines.iter())
            .find(|found| {
                let types = declared(reader, &found.value.code, &found.value.name);
                types.is_some_and(|(types, _)| types.first() == Some(&of.state))
            })
            .ok_or_else(|| refused("a machine that has no `machine` block".into()))?;
        let machine = found.open()?;
        let spec = read(reader, machine, &of.value.code, &of.value.name)?;
        match &of.system {
            Some(system) if !system.uses.contains(&found.value.code) => {
                let [name, of] = [&system.value.name, &found.value.module];
                return Err(refused(format!(
                    "the machine of {of} in `{name}`, which never calls it"
                )));
            }
            // its digest would be of nothing
            None if spec.system.is_some() => {
                return Err(refused(
                    "a system that is no value of a module with the type `System`: give it a name and a signature".into(),
                ));
            }
            Some(_) => {}
            None => of_block(reader, of, found, machine).map_err(refused)?,
        }
        Ok(Self {
            found,
            machine,
            spec,
            of,
        })
    }

    pub fn claim(&self, property: &Property, reader: &mut Reader<'_>) -> Claim {
        let system = self.of.system.as_ref();
        let machines = (
            self.found.value.subject(self.found.digest.as_ref()),
            system.map(|system| system.value.subject(system.digest.as_ref())),
        );
        let of = self.of.value.subject(self.of.digest.as_ref());
        Claim::new(machines, (&of, &self.spec), property, reader)
    }

    /// Makes a record again by its steps, without a search.
    pub fn again(&self, record: &Record, reader: &mut Reader<'_>) -> Result<Again, Stale> {
        self.replayed(record, reader, false)
    }

    /// The same for a file that a person opened: it may come from anywhere, and
    /// a view has less room than a search.
    pub fn again_in_view(&self, record: &Record, reader: &mut Reader<'_>) -> Result<Again, Stale> {
        self.replayed(record, reader, true)
    }

    fn replayed(
        &self,
        record: &Record,
        reader: &mut Reader<'_>,
        in_view: bool,
    ) -> Result<Again, Stale> {
        let of = &record.claim.property;
        let mut properties = self.spec.properties.iter().enumerate();
        let (i, property) = properties
            .find(|(_, property)| property.name == of.name && property.rule.form() == of.form)
            .ok_or(Stale::NoCondition)?;
        if let Some(what) = record.claim.changed(&self.claim(property, reader)) {
            return Err(Stale::Changed(what));
        }
        let model = Explored::of(self.machine, &self.spec);
        if in_view && record.evidence.is_large(model, reader) {
            return Err(Stale::TooLarge);
        }
        match (record.evidence).replays(model, reader, &self.spec, property) {
            Some(true) => Ok(Again::Led),
            Some(false) => Err(Stale::Lost),
            None => Ok(Again::Search(i)),
        }
    }

    /// The system that the machine is checked in.
    pub fn system(&self) -> Option<&Marked> {
        self.of.system.as_ref().map(|system| &system.value)
    }
}

fn refused(what: String) -> Unsupported {
    Unsupported {
        what,
        at: Place::default(),
    }
}

/// The rules of a block say nothing of a machine that shows or does
/// something else, or takes other completions.
fn of_block(
    reader: &mut Reader<'_>,
    spec: &FoundSpec,
    found: &FoundMachine,
    machine: &Machine,
) -> Result<(), String> {
    let [own, of_block] = [&spec.value, &found.value].map(|v| (&*v.code, &*v.name));
    if !same_model(reader, own, of_block) {
        return Err(format!(
            "a machine made from the `machine` block of `{}`: only the one that the block gives has rules to read",
            found.value.module
        ));
    }
    let types = declared(reader, own.0, own.1);
    match types.as_ref().and_then(|(types, _)| types.get(3)) {
        Some(of) if matches!(**of, IrType::Named { .. }) && *of != machine.completion => {
            Err(format!(
                "completions of the type `{of}`: those of the machine have the type `{}`",
                machine.completion
            ))
        }
        _ => Ok(()),
    }
}
