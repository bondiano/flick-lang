//! That one machine of a program decides as another one does, in a form that a
//! file can keep and another process can check.

use std::fmt;

use flick_explore::sim::{Simulation, Unlike};
use flick_explore::{Explored, Subject};
use flick_ir::{Span, TypeRef};
use flick_spec::{Machine, Reader, SEMANTICS, System, Term, Unsupported, declared, machine};
use serde::{Deserialize, Serialize};

use super::machines::{Descriptions, Marked};
use crate::canonical::address::ArtifactHash;

/// Two machines of a program, and the states of them that stand for each other.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MachineSim {
    /// The version of what a step means.
    pub semantics: u32,
    pub reference: Subject,
    /// A `machine` block or a `Machine.Model`, which may have other states.
    pub candidate: Subject,
    pub simulation: Simulation,
}

impl MachineSim {
    /// What a search for the candidate was given: the code of the reference.
    pub fn input(&self) -> ArtifactHash {
        let digest = self.reference.digest.as_deref().unwrap_or_default();
        ArtifactHash::from_payload(digest.as_bytes())
    }
}

/// Why one machine is not known to decide as another.
#[derive(Debug, Clone, PartialEq)]
pub enum NotSimulated {
    /// The program has no such value, or none that is a machine.
    Unknown(String),
    /// The claim is about other code, by the name of what changed.
    Stale(String),
    Unlike(Unlike),
}

/// A machine, or a model alone.
enum Side {
    Machine(Box<Machine>),
    Model(Box<System>),
}

impl Side {
    fn explored(&self) -> Explored<'_> {
        match self {
            Side::Machine(machine) => Explored::Machine(machine),
            Side::Model(model) => Explored::System(model),
        }
    }
}

impl Descriptions<'_> {
    /// Compares the machine `candidate` with `reference`, each a module and a
    /// name, in every state that they reach and for every input.
    ///
    /// # Errors
    ///
    /// When they differ, or when not every state and input can be tried.
    pub fn simulation(
        &self,
        reference: (&str, &str),
        candidate: (&str, &str),
    ) -> Result<MachineSim, NotSimulated> {
        let mut reader = self.reader();
        let [(reference, left), (candidate, right)] =
            self.sides(&mut reader, [reference, candidate])?;
        let found = Simulation::find(&mut reader, left.explored(), right.explored());
        Ok(MachineSim {
            semantics: SEMANTICS,
            reference,
            candidate,
            simulation: found.map_err(NotSimulated::Unlike)?,
        })
    }

    /// Whether `claim` holds of this program. Both machines are run again, and
    /// nothing that the claim says is believed.
    ///
    /// # Errors
    ///
    /// When it is about other code, or is not what comes out here.
    pub fn simulates(&self, claim: &MachineSim) -> Result<(), NotSimulated> {
        if claim.semantics != SEMANTICS {
            return Err(NotSimulated::Stale("the meaning of a step".into()));
        }
        let mut reader = self.reader();
        let named = [&claim.reference, &claim.candidate];
        let sides = self.sides(
            &mut reader,
            named.map(|subject| (&*subject.module, &*subject.name)),
        )?;
        for ((now, _), then) in sides.iter().zip(named) {
            // code without an address is about no other build
            if now.digest.is_none() || now != then {
                let name = format!("`{}.{}`", then.module, then.name);
                return Err(NotSimulated::Stale(name));
            }
        }
        let [(_, left), (_, right)] = &sides;
        let checked = (claim.simulation).check(&mut reader, left.explored(), right.explored());
        checked.map_err(NotSimulated::Unlike)
    }

    fn sides(
        &self,
        reader: &mut Reader<'_>,
        named: [(&str, &str); 2],
    ) -> Result<[(Subject, Side); 2], NotSimulated> {
        let mut side = |(module, name): (&str, &str)| {
            let value = self.value(module, name);
            let value = value.ok_or_else(|| unknown(module, name))?;
            let (types, at) =
                declared(reader, &value.code, name).ok_or_else(|| unknown(module, name))?;
            let side = read(reader, &value, &types, at)
                .map_err(|why| NotSimulated::Unlike(Unlike::Unsupported(why)))?;
            let subject = Subject {
                module: module.to_owned(),
                name: name.to_owned(),
                digest: self.behavior(reader, &value, &types),
            };
            Ok((subject, side))
        };
        Ok([side(named[0])?, side(named[1])?])
    }
}

fn unknown(module: &str, name: &str) -> NotSimulated {
    NotSimulated::Unknown(format!("`{module}.{name}`"))
}

/// The machine that a value is. A block is over six types, and a model over
/// five: nobody but the block knows what its completions do.
fn read(
    reader: &mut Reader<'_>,
    value: &Marked,
    types: &[TypeRef],
    at: Span,
) -> Result<Side, Unsupported> {
    if let [state, event, command, reason, view] = types {
        reader.refresh();
        let model = reader.global(&value.code, &value.name, at);
        let types = [state, event, command, reason, view];
        let system = System::new(reader, types, model, Term::bool(true), at)?;
        return Ok(Side::Model(Box::new(system)));
    }
    let machine = machine(reader, (&value.code, &value.name), None)?;
    Ok(Side::Machine(Box::new(machine)))
}

impl fmt::Display for NotSimulated {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unknown(name) => write!(f, "{name} is no machine of this program"),
            Self::Stale(what) => write!(f, "{what} changed since then"),
            Self::Unlike(why) => why.fmt(f),
        }
    }
}
