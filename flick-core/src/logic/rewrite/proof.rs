//! The proof of a replacement as it is stored and sent
//! (`"flick:rewrite-proof:v1"`, schema `1`): `docs/formal/rewrites.md`.
//!
//! Whoever finds a proof writes a [`Graph`]: steps that each state an equation
//! in a scope and name the steps before them that they follow from. The names
//! of its locals and the order of its steps are free. [`Graph::encode`] gives
//! the one form of it, and [`Proof::decode`] reads no other.
//!
//! A proof that can be read is well formed and may still be wrong. It has no
//! field that says it was checked: [`Proof::replay`] checks every step again.

use std::error::Error;
use std::fmt;
use std::rc::Rc;
use std::slice;

use crate::canonical::address::{ActionKey, ProofHash};
use crate::canonical::cbor::{CborError, DecodeLimits, FrameError};
use crate::logic::{Equation, Pat, Term, Ty};

mod env;
mod read;
mod replay;
mod shape;
#[cfg(test)]
mod tests;
mod write;

pub use replay::{Question, Rejected};

pub const PROOF_DOMAIN: &str = "flick:rewrite-proof:v1";
pub const PROOF_SCHEMA: u8 = 1;
/// What a reader accepts at most, before it allocates.
pub const PROOF_LIMITS: DecodeLimits = DecodeLimits {
    max_bytes: 1024 * 1024,
    max_depth: 256,
    max_items: 262_144,
};
pub const MAX_NODES: usize = 4096;
/// Uses of a step by another one.
pub const MAX_EDGES: usize = 16_384;
/// The longest way from the last step to one that follows from none.
pub const MAX_DEPTH: usize = 1024;
/// The locals of one scope, and the fields of one constructor.
pub const MAX_LOCALS: usize = 256;
/// What the steps hold when each has its own copy of its terms and its scope.
/// A term is written once and may be used by every step.
pub const MAX_EXPANDED: usize = 1024 * 1024;

/// A proof of its last step.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Graph {
    /// The question it answers: `RewriteClaim::key`.
    pub claim: ActionKey,
    /// The version of the registry that its rules are looked up in.
    pub registry: u32,
    pub scopes: Vec<Scope>,
    pub nodes: Vec<Node>,
}

/// What a step may speak of, after the scope it is in.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Scope {
    /// What the place of the region gives: the first scope, and no other.
    Given {
        locals: Vec<(Rc<str>, Ty)>,
        facts: Vec<(Rc<str>, Equation)>,
    },
    /// One more local, which may have any value.
    Local { outer: usize, name: Rc<str>, ty: Ty },
    /// `local` has the form of `case`: a literal, or a constructor with a name
    /// for each field. The names are new locals.
    Case {
        outer: usize,
        local: Rc<str>,
        case: Pat,
    },
}

/// One step: in `scope`, its equation holds.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Node {
    pub scope: usize,
    /// The name and the version of the profile that the equation keeps.
    pub profile: (String, u32),
    pub equation: Equation,
    pub step: Step,
}

/// Why an equation holds. A number is a step before this one, in the same scope
/// or in one around it. Steps meet in sides that are written the same: what only
/// computes to the same is a step of its own.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Step {
    /// Both sides compute to the same.
    Compute,
    /// The other direction.
    Flip(usize),
    /// Two steps that share their middle.
    Chain([usize; 2]),
    /// The term with each side of the step in place of the name.
    Under(Rc<str>, Term, usize),
    /// Two functions are equal where a new local is their argument. The step is
    /// in the scope with that local.
    Pointwise(usize),
    /// A step for each form of one local, each in the scope of its form.
    Cases(Vec<usize>),
    /// A fact of the place, by its name.
    Given(Rc<str>),
    Apply(Application),
}

/// A rule with everything it is applied to.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Application {
    pub rule: String,
    pub version: u32,
    /// A type for each of its type variables, in the order of their names.
    pub types: Vec<(String, Ty)>,
    /// Its variables, in the order it declares them.
    pub values: Vec<(String, Term)>,
    /// Its premises, in the order it declares them.
    pub premises: Vec<usize>,
}

/// A graph that was read, in its one form.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Proof {
    graph: Graph,
    hash: ProofHash,
}

/// Why something is no proof at all.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Malformed {
    Frame(FrameError),
    /// There is more of this than a reader accepts.
    Limit(&'static str),
    Invalid(&'static str),
}

impl Step {
    /// The steps it follows from.
    pub fn premises(&self) -> &[usize] {
        match self {
            Self::Compute | Self::Given(_) => &[],
            Self::Flip(p) | Self::Under(_, _, p) | Self::Pointwise(p) => slice::from_ref(p),
            Self::Chain(both) => both,
            Self::Cases(arms) => arms,
            Self::Apply(rule) => &rule.premises,
        }
    }
}

impl Graph {
    /// The frame `["flick:rewrite-proof:v1", 1, payload]`. Two graphs that
    /// differ in names, in order, in copies or in unused parts give the same.
    ///
    /// # Errors
    ///
    /// A graph that [`Proof::decode`] would refuse.
    pub fn encode(&self) -> Result<Vec<u8>, Malformed> {
        let bytes = write::write(self)?;
        read::read(&bytes)?;
        Ok(bytes)
    }
}

impl Proof {
    /// # Errors
    ///
    /// Bytes past the limits, of another frame or schema, with a step that
    /// follows from itself, or that [`Graph::encode`] would not write.
    pub fn decode(bytes: &[u8]) -> Result<Self, Malformed> {
        let graph = read::read(bytes)?;
        if write::write(&graph)? != bytes {
            return Err(Malformed::Invalid("the proof is not in its one form"));
        }
        Ok(Self {
            graph,
            hash: ProofHash::from_payload(bytes),
        })
    }

    pub fn graph(&self) -> &Graph {
        &self.graph
    }

    /// The address of these steps. It says nothing about whether they are right.
    pub fn hash(&self) -> ProofHash {
        self.hash
    }
}

impl From<FrameError> for Malformed {
    fn from(why: FrameError) -> Self {
        Self::Frame(why)
    }
}

impl From<CborError> for Malformed {
    fn from(why: CborError) -> Self {
        Self::Frame(FrameError::from(why))
    }
}

impl fmt::Display for Malformed {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Frame(why) => why.fmt(f),
            Self::Limit(what) => write!(f, "the proof has too many {what}"),
            Self::Invalid(why) => f.write_str(why),
        }
    }
}

impl Error for Malformed {}
