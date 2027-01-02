//! What one search for a better program found, as a file keeps it.
//!
//! A build with such a file asks nobody for a better program. It reads the one
//! in the file, and believes nothing that the file says about it:
//! [`Run::replay`] has the evidence checked again. An answer that was checked
//! before counts without that only as the [`Accepted`] of this process.

mod code;

use std::fmt;

use super::certified::{Accepted, Certified, Claim};
use crate::ir::identity::ArtifactHash;
use crate::ir::machine_sim::{MachineSim, NotSimulated};

/// One search, whether it found something or not.
#[derive(Debug, Clone, PartialEq)]
pub struct Run {
    pub request: Request,
    pub outcome: Outcome,
    pub report: Report,
}

/// Who searched, and for what.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Request {
    /// The package of the plugin.
    pub plugin: String,
    /// The digest of its component. A replay compares it and does not run it.
    pub component: ArtifactHash,
    /// The bytes of the program that it got, or [`MachineSim::input`].
    pub input: ArtifactHash,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Outcome {
    /// Another program, and what the checker found out about it: the scope that
    /// is verified, and nothing else of the run is.
    Program {
        result: Certified,
        claims: Vec<Claim>,
    },
    /// A machine that decides as another one does, and may keep its states in
    /// another form. No part of the program is replaced.
    Machines(MachineSim),
    /// The program stays as it is, for this reason.
    Nothing(String),
}

/// What was said about the quality of the result and about the search. Nobody
/// checks it, and no build depends on it.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Report {
    /// What a model expects. Nothing was run for it.
    pub estimates: Vec<Estimate>,
    /// What was measured.
    pub measurements: Vec<Measurement>,
    pub feasibility: Option<Feasibility>,
    pub coverage: Option<Coverage>,
    /// What the search left without an answer.
    pub unresolved: Vec<String>,
}

/// A number of a model for the program before and after.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Estimate {
    pub metric: String,
    pub before: u64,
    pub after: u64,
}

/// The raw runs of the program before and after in one environment.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Measurement {
    /// With its unit, as `time, ns`.
    pub metric: String,
    pub environment: String,
    pub before: Vec<u64>,
    pub after: Vec<u64>,
}

/// Whether the result is good enough by a policy.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Feasibility {
    pub policy: String,
    pub version: u32,
    pub met: bool,
}

/// How much of a grammar was searched.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Coverage {
    pub grammar: String,
    pub version: u32,
    pub tried: u64,
    /// Whether nothing of the grammar is left.
    pub whole: bool,
}

/// Why a build goes on without a run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outdated {
    /// Another plugin made it.
    Plugin,
    /// Another version of the plugin made it.
    Component,
    /// The program is another one now.
    Input,
    /// The evidence does not hold here.
    Refused(String),
    /// The evidence holds, and is about other code or other rules than the run.
    Claims,
}

impl Run {
    /// The program of the run for a build that would ask for `wanted`, or `None`
    /// when the run found none. `check` is the checker of this process. Nobody can
    /// check that there is nothing to find: who uses a `None` has to say so.
    ///
    /// # Errors
    ///
    /// When the run is no answer for this build.
    pub fn replay(
        &self,
        wanted: &Request,
        check: impl FnOnce(&Certified) -> Result<Accepted, String>,
    ) -> Result<Option<Accepted>, Outdated> {
        let Request {
            plugin,
            component,
            input,
        } = &self.request;
        for (same, why) in [
            (*plugin == wanted.plugin, Outdated::Plugin),
            (*component == wanted.component, Outdated::Component),
            (*input == wanted.input, Outdated::Input),
        ] {
            if !same {
                return Err(why);
            }
        }
        let (result, claims) = match &self.outcome {
            Outcome::Program { result, claims } => (result, claims),
            Outcome::Nothing(_) => return Ok(None),
            Outcome::Machines(_) => {
                let why = "it compares two machines, and has no program";
                return Err(Outdated::Refused(why.into()));
            }
        };
        let accepted = check(result).map_err(Outdated::Refused)?;
        // a key names the code that a part reaches, the library's too, and the rules
        if accepted.claims() == claims {
            Ok(Some(accepted))
        } else {
            Err(Outdated::Claims)
        }
    }

    /// The two machines of the run, when `check`, which has the program of this
    /// process, finds again what the run says of them.
    ///
    /// # Errors
    ///
    /// When the run is no answer for this program.
    pub fn machines(
        &self,
        check: impl FnOnce(&MachineSim) -> Result<(), NotSimulated>,
    ) -> Result<&MachineSim, Outdated> {
        let Outcome::Machines(claim) = &self.outcome else {
            return Err(Outdated::Refused("it compares no machines".into()));
        };
        if self.request.input != claim.input() {
            return Err(Outdated::Input);
        }
        check(claim).map_err(|why| Outdated::Refused(why.to_string()))?;
        Ok(claim)
    }
}

impl fmt::Display for Outdated {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Plugin => f.write_str("another plugin made it"),
            Self::Component => f.write_str("another version of the plugin made it"),
            Self::Input => f.write_str("the program changed since then"),
            Self::Refused(why) => f.write_str(why),
            Self::Claims => f.write_str("the code or the rules that it relies on changed"),
        }
    }
}
