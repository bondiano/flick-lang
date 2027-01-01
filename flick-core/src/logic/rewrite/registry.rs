//! Which rules a proof may apply, and since when.
//!
//! `docs/formal/rewrite-catalog.md` lists the rules that are planned and how
//! far each one is. Nothing there allows an application. Only an entry of
//! [`REGISTRY`] does, for one version of one variant in one [`Mode`].

use std::collections::BTreeMap;
use std::fmt;

use super::Profile;
use super::numbers::LITERALS;
use super::rules::{
    CALL_AS_LET, CALL_OF_VALUE, DATA, DEFINITION, LET_IN_LET, LET_OF_LOCAL, LET_OF_VALUE,
    LET_UNUSED,
};

#[cfg(test)]
mod tests;

/// Who applies a variant. To be admitted for one says nothing about the other.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    /// A pass, at one place and in one direction.
    Local,
    /// Equality saturation, in both directions and wherever a side occurs.
    EGraph,
}

/// One form of a rule of the catalog, with its own premises.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Variant {
    /// Such as `RW-D04/value`.
    pub name: &'static str,
    /// Another one for each change of the form, of a premise or of the profile.
    pub version: u32,
    pub profile: &'static Profile,
}

#[derive(Debug, Clone, Copy)]
pub enum Change {
    Admit(Variant, Mode),
    /// For every mode, and for good: a repaired rule is another version.
    Revoke {
        name: &'static str,
        version: u32,
        why: &'static str,
    },
}

/// A list that is only appended to. Its version is its length, so an older
/// version is the start of a newer one.
#[derive(Debug, Clone, Copy)]
pub struct Registry(&'static [Change]);

/// What the checker of this compiler admits.
pub const REGISTRY: Registry = Registry(&[
    Change::Admit(CALL_OF_VALUE, Mode::Local),
    Change::Admit(CALL_AS_LET, Mode::Local),
    Change::Admit(LET_OF_VALUE, Mode::Local),
    Change::Admit(LET_OF_LOCAL, Mode::Local),
    Change::Admit(LET_UNUSED, Mode::Local),
    Change::Admit(LET_IN_LET, Mode::Local),
    Change::Admit(DEFINITION[0], Mode::Local),
    Change::Admit(DEFINITION[1], Mode::Local),
    Change::Admit(DEFINITION[2], Mode::Local),
    Change::Admit(DATA[0], Mode::Local),
    Change::Admit(DATA[1], Mode::Local),
    Change::Admit(DATA[2], Mode::Local),
    Change::Admit(DATA[3], Mode::Local),
    Change::Admit(DATA[4], Mode::Local),
    Change::Admit(DATA[5], Mode::Local),
    Change::Admit(DATA[6], Mode::Local),
    Change::Admit(DATA[7], Mode::Local),
    Change::Admit(DATA[8], Mode::Local),
    Change::Admit(DATA[9], Mode::Local),
    Change::Admit(DATA[10], Mode::Local),
    Change::Admit(DATA[11], Mode::Local),
    Change::Admit(DATA[12], Mode::Local),
    Change::Admit(DATA[13], Mode::Local),
    Change::Admit(DATA[14], Mode::Local),
    Change::Admit(DATA[15], Mode::Local),
    Change::Admit(LITERALS, Mode::Local),
]);

/// That a proof may apply a variant. Only a [`Registry`] makes one.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Permit {
    variant: Variant,
    mode: Mode,
    registry: u32,
}

/// Why a proof may not apply a variant.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Denied {
    /// Nothing admits this version in any mode, whatever the catalog says.
    Proposed,
    /// It is admitted, and not for this mode.
    Mode,
    /// The registry of this version revoked it.
    Revoked { since: u32, why: &'static str },
    /// There is no registry of this version.
    Registry { version: u32 },
}

/// What a run that was recorded with an older registry is worth today.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Replay {
    /// Its result may be used.
    Stands(Permit),
    /// Its steps can be shown, and its result is not used.
    Revoked { since: u32, why: &'static str },
}

impl Permit {
    pub fn variant(&self) -> Variant {
        self.variant
    }

    pub fn mode(&self) -> Mode {
        self.mode
    }

    /// The version of the registry that was asked.
    pub fn registry(&self) -> u32 {
        self.registry
    }
}

impl Registry {
    /// The registry that a test needs.
    #[cfg(all(test, feature = "native-project"))]
    pub(crate) const fn of(changes: &'static [Change]) -> Self {
        Self(changes)
    }

    pub fn version(self) -> u32 {
        u32::try_from(self.0.len()).unwrap_or(u32::MAX)
    }

    /// The registry as it was.
    pub fn at(self, version: u32) -> Result<Self, Denied> {
        let list = usize::try_from(version).ok().and_then(|n| self.0.get(..n));
        list.map(Self).ok_or(Denied::Registry { version })
    }

    /// What a new proof may apply in `mode`, each in its last version.
    pub fn admitted(self, mode: Mode) -> BTreeMap<String, u32> {
        let listed = self.0.iter().filter_map(|change| match change {
            Change::Admit(variant, _) => Some(variant),
            Change::Revoke { .. } => None,
        });
        listed
            .filter(|rule| self.permit(rule.name, rule.version, mode).is_ok())
            .map(|rule| (rule.name.to_owned(), rule.version))
            .collect()
    }

    /// Whether a new proof may apply `name` of `version` in `mode`.
    pub fn permit(self, name: &str, version: u32, mode: Mode) -> Result<Permit, Denied> {
        let mut answer = Err(Denied::Proposed);
        for (since, change) in (1..).zip(self.0) {
            match *change {
                Change::Admit(variant, admitted)
                    if variant.name == name && variant.version == version =>
                {
                    if admitted == mode {
                        answer = Ok(Permit {
                            variant,
                            mode,
                            registry: self.version(),
                        });
                    } else if answer.is_err() {
                        answer = Err(Denied::Mode);
                    }
                }
                Change::Revoke {
                    name: n,
                    version: v,
                    why,
                } if n == name && v == version => return Err(Denied::Revoked { since, why }),
                _ => {}
            }
        }
        answer
    }

    /// The same question about a run that names the registry it was made with.
    /// That one has to have admitted the variant, and this one says whether it
    /// still does.
    pub fn replay(
        self,
        recorded: u32,
        name: &str,
        version: u32,
        mode: Mode,
    ) -> Result<Replay, Denied> {
        self.at(recorded)?.permit(name, version, mode)?;
        match self.permit(name, version, mode) {
            Err(Denied::Revoked { since, why }) => Ok(Replay::Revoked { since, why }),
            now => now.map(Replay::Stands),
        }
    }
}

impl fmt::Display for Denied {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Proposed => f.write_str("the registry does not admit this rule"),
            Self::Mode => f.write_str("the registry admits this rule for another mode"),
            Self::Revoked { since, why } => {
                write!(
                    f,
                    "version {since} of the registry revoked this rule: {why}"
                )
            }
            Self::Registry { version } => {
                write!(f, "there is no version {version} of the registry")
            }
        }
    }
}
