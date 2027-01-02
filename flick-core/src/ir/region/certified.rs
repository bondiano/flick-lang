//! What an IR plugin gives back together with evidence, and whether the host
//! takes it.
//!
//! The plugin names the parts that it changed and offers evidence for each. It
//! has no way to name a profile, a rule, a registry or a checker: those are the
//! [`Terms`] of the host. The result is taken as a whole or not at all.

pub(super) mod code;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use flick_ir::{Expr, Module};
use sha2::{Digest, Sha256};

use super::after::After;
use super::replace::{Kept, Offer, claim};
use super::strict::Forms;
use super::{NotTaken, Source, Stale, Taken, keeps_ownership, part, part_mut};
use crate::ir::identity::{
    ActionKey, ArtifactHash, Obligation, RewriteMode, RewritePolicy, RewriteTarget, RewriteTask,
    SemanticProfile,
};
use crate::logic::rewrite::numbers::Folds;
use crate::logic::rewrite::proof::Proof;
use crate::logic::rewrite::registry::{Mode, REGISTRY};
use crate::logic::rewrite::{
    Basis, Evidence, MACHINE_STEP, NUMBERS, PURE_VALUE, Profile, RESULT_STEPS, Reach, Rulebook,
    Rules, Undecided,
};

/// A program with evidence for each part in which it differs from the one that
/// the plugin was given.
#[derive(Debug, Clone, PartialEq)]
pub struct Certified {
    /// [`digest`] of the bytes that the plugin was given.
    pub input: [u8; 32],
    /// A `Program` of the IR, in CBOR.
    pub program: Vec<u8>,
    pub changes: Vec<Change>,
}

/// One part of a function that is another expression now.
#[derive(Debug, Clone, PartialEq)]
pub struct Change {
    pub module: String,
    pub function: String,
    /// The way from the body of the function, as in [`Source::take`].
    pub path: Vec<u32>,
    /// The facts of the place that the evidence relies on.
    pub assumes: Vec<String>,
    pub evidence: Offered,
}

/// The [`Evidence`] that a plugin can send.
#[derive(Debug, Clone, PartialEq)]
pub enum Offered {
    Proof(Proof),
    EveryCase,
    Folds(Folds),
    Linear,
    Steps(Reach),
}

/// What the host holds every plugin to.
#[derive(Debug, Clone)]
pub struct Terms<'a> {
    /// The profiles that evidence may be about.
    pub profiles: &'a [Profile],
    /// The rules that a proof may use, each in one version.
    pub rules: BTreeMap<String, u32>,
    pub book: Rulebook<'a>,
    pub target: RewriteTarget,
    /// How much work the evidence of one result may take, for all its changes
    /// together.
    pub work: u64,
}

/// What a change takes of [`Terms::work`] besides its evidence: its place is
/// looked up and both parts get an address.
const CHANGE: u64 = 1_000;

/// A program of which this process has checked every change. Only
/// [`Source::accept`] makes one, and it has neither a copy nor bytes: what another
/// process found out is checked again.
#[derive(Debug)]
pub struct Accepted {
    input: [u8; 32],
    modules: Vec<Module>,
    claims: Vec<Claim>,
}

/// That a part of the program was replaced by its equal, and how that is known.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Claim {
    pub module: String,
    pub function: String,
    pub path: Vec<u32>,
    pub profile: &'static Profile,
    pub basis: Basis,
    /// The digest of the evidence.
    pub evidence: ArtifactHash,
    /// `RewriteClaim::key`: the two sides, the code they reach, the
    /// declarations of the program and the terms of the host.
    pub key: ActionKey,
}

/// Why nothing of a result is taken.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Denied {
    /// It was made from another program.
    Input,
    /// The program of the build has no addresses.
    Addresses(String),
    /// The program differs in a part of this module that no change names.
    Unclaimed { module: String },
    /// Two changes are about one part, or one is inside the other.
    Overlap { function: String },
    /// There is no region at the place of a change.
    Place { function: String, why: NotTaken },
    /// The host asks for no evidence of this profile.
    Profile {
        function: String,
        name: &'static str,
    },
    /// The work for the evidence of all changes was done before this one.
    Work { function: String },
    /// The evidence does not show that the two parts are equal.
    Evidence { function: String, why: Box<Kept> },
}

/// The digest of a program as a plugin gets it.
pub fn digest(program: &[u8]) -> [u8; 32] {
    Sha256::digest(program).into()
}

impl Accepted {
    pub fn claims(&self) -> &[Claim] {
        &self.claims
    }

    /// What was checked, to look at.
    pub fn program(&self) -> &[Module] {
        &self.modules
    }

    /// The modules, for a build that still has the program `input`, in the bytes
    /// that a plugin gets.
    pub fn modules(self, input: &[u8]) -> Option<Vec<Module>> {
        (self.input == digest(input)).then_some(self.modules)
    }
}

impl Offered {
    /// The profile that the evidence is about.
    pub fn profile(&self) -> &'static Profile {
        match self {
            Self::Proof(_) | Self::EveryCase => &PURE_VALUE,
            Self::Folds(_) | Self::Linear => &NUMBERS,
            Self::Steps(_) => &MACHINE_STEP,
        }
    }

    fn evidence(&self) -> Evidence<'_> {
        match self {
            Self::Proof(proof) => Evidence::Proof(proof),
            Self::EveryCase => Evidence::EveryCase,
            Self::Folds(folds) => Evidence::Folds(folds),
            Self::Linear => Evidence::Linear,
            Self::Steps(reach) => Evidence::Steps(reach),
        }
    }
}

impl<'a> Terms<'a> {
    /// What the compiler of this version holds the plugins of a build to. They
    /// run before a backend does, so no backend is named.
    pub fn of_build(rules: &'a Rules, compiler: &str) -> Self {
        Self {
            profiles: &[PURE_VALUE, NUMBERS, MACHINE_STEP],
            rules: REGISTRY.admitted(Mode::Local),
            book: Rulebook {
                registry: REGISTRY,
                rules,
            },
            target: RewriteTarget {
                backend: "flick/ir".into(),
                component: ArtifactHash::from_payload(compiler.as_bytes()),
                environment: "any".into(),
                profile: "any".into(),
                options: BTreeMap::new(),
            },
            work: RESULT_STEPS,
        }
    }

    /// The question that evidence about a replacement for `taken` answers.
    pub fn task(&self, taken: &Taken, profile: &Profile) -> RewriteTask {
        let policy = |name: &str| RewritePolicy {
            name: name.into(),
            version: 1,
            bounds: BTreeMap::new(),
        };
        RewriteTask {
            semantics: SemanticProfile::current(),
            mode: RewriteMode::Optimize,
            profile: (profile.name.into(), profile.version),
            obligation: Obligation::Equal,
            place: taken.place().clone(),
            region: taken.term().clone(),
            interfaces: taken.interfaces(),
            registry: self.book.registry.version(),
            rules: self.rules.clone(),
            // the host searches for nothing, and takes what is equal
            grammar: policy("ir-plugin"),
            feasibility: policy("any"),
            budget: BTreeMap::new(),
            target: self.target.clone(),
        }
    }
}

impl Source<'_> {
    /// Whether `written`, the modules of the program in `result`, may stand for
    /// `given`, the modules that the plugin got as the bytes `input`. All other
    /// modules of this revision are as they were. Nothing here says that the
    /// IR is valid.
    ///
    /// Each change is checked against this revision, and then the program with
    /// all of them: no new part may reach the function that it stands in. So
    /// every definition keeps its values, and what is shown of one part still
    /// holds with the others.
    ///
    /// # Errors
    ///
    /// When one change has no evidence that holds, or the program may not end
    /// with it. Then nothing is replaced.
    pub fn accept(
        &self,
        (given, input): (&[Module], &[u8]),
        (result, written): (&Certified, &[Module]),
        terms: &Terms,
    ) -> Result<Accepted, Denied> {
        if result.input != digest(input) {
            return Err(Denied::Input);
        }
        let mut expected = given.to_vec();
        let mut claims: Vec<Claim> = Vec::new();
        let mut work = terms.work;
        let view = self.view();
        let forms = Forms::new(*self, &view);
        for change in &result.changes {
            let function = || format!("{}.{}", change.module, change.function);
            let apart = claims.iter().all(|known| {
                (&known.module, &known.function) != (&change.module, &change.function)
                    || !(known.path.starts_with(&change.path)
                        || change.path.starts_with(&known.path))
            });
            if !apart {
                return Err(Denied::Overlap {
                    function: function(),
                });
            }
            let (claim, candidate) = self.change(change, (written, &forms), terms, &mut work)?;
            claims.push(claim);
            let part = (expected.iter_mut().find(|ir| ir.name == change.module))
                .and_then(|ir| part_mut(ir, &change.function, &change.path));
            *part.ok_or_else(|| Denied::Place {
                function: function(),
                why: NotTaken::Nowhere,
            })? = candidate;
        }
        if given.len() != written.len() {
            return Err(Denied::Unclaimed {
                module: String::new(),
            });
        }
        let after = After::new(self.modules, &expected);
        let mut started = BTreeSet::new();
        for claim in &claims {
            let ir = expected.iter().find(|ir| ir.name == claim.module);
            let part = ir.and_then(|ir| part(ir, &claim.function, &claim.path));
            let held = part.ok_or(Stale::Region).and_then(|part| {
                after.allows((&claim.module, &claim.function), part)?;
                if started.insert(&claim.module) {
                    after.starts(&claim.module)?;
                }
                Ok(())
            });
            held.map_err(|why| Denied::Evidence {
                function: format!("{}.{}", claim.module, claim.function),
                why: Box::new(Kept::Stale(why)),
            })?;
        }
        for (before, after) in given.iter().zip(&expected) {
            if !written.contains(after) {
                let module = after.name.clone();
                return Err(Denied::Unclaimed { module });
            }
            let changed = claims.iter().find(|claim| claim.module == after.name);
            if let Some(claim) = changed
                && !keeps_ownership(before, after)
            {
                return Err(Denied::Evidence {
                    function: format!("{}.{}", claim.module, claim.function),
                    why: Box::new(Kept::Stale(Stale::Ownership)),
                });
            }
        }
        let mut kept: Vec<&Reach> = Vec::new();
        for change in &result.changes {
            if let Offered::Steps(reach) = &change.evidence
                && !kept.contains(&reach)
            {
                kept.push(reach);
                let kept = self.keeps_states(&expected, reach, &mut work);
                kept.map_err(|why| {
                    let function = format!("{}.{}", change.module, change.function);
                    match work {
                        0 => Denied::Work { function },
                        _ => Denied::Evidence {
                            function,
                            why: Box::new(Kept::Undecided(Undecided::Unsupported(why))),
                        },
                    }
                })?;
            }
        }
        Ok(Accepted {
            input: result.input,
            modules: expected,
            claims,
        })
    }

    /// The evidence of one change, and what then stands at its place.
    fn change(
        &self,
        change: &Change,
        (written, forms): (&[Module], &Forms),
        terms: &Terms,
        work: &mut u64,
    ) -> Result<(Claim, Expr), Denied> {
        let function = || format!("{}.{}", change.module, change.function);
        let place = |why| Denied::Place {
            function: function(),
            why,
        };
        let evidence = |why| Denied::Evidence {
            function: function(),
            why: Box::new(why),
        };
        let done = || Denied::Work {
            function: function(),
        };
        *work = work.checked_sub(CHANGE).ok_or_else(done)?;
        let profile = change.evidence.profile();
        if !terms.profiles.contains(profile) {
            return Err(Denied::Profile {
                function: function(),
                name: profile.name,
            });
        }
        let taken = (self.take(&change.module, &change.function, &change.path)).map_err(place)?;
        let (module, candidate) = (written.iter().find(|ir| ir.name == change.module))
            .and_then(|ir| Some((ir, part(ir, &change.function, &change.path)?)))
            .ok_or_else(|| place(NotTaken::Nowhere))?;
        let strict = forms.strict(&taken, module, work);
        strict.map_err(|why| match *work {
            0 => done(),
            _ => evidence(Kept::Stale(why)),
        })?;
        let task = terms.task(&taken, profile);
        let assumes: Vec<&str> = change.assumes.iter().map(String::as_str).collect();
        let offer = Offer {
            candidate,
            assumes: &assumes,
            evidence: change.evidence.evidence(),
        };
        let judged = self.judge(&taken, &task, &offer, terms.book, work);
        let (checked, basis) = judged.map_err(|why| match *work {
            0 => done(),
            _ => evidence(why),
        })?;
        let claim = Claim {
            module: change.module.clone(),
            function: change.function.clone(),
            path: change.path.clone(),
            profile,
            basis,
            evidence: (change.evidence.digest())
                .ok_or_else(|| evidence(Kept::Task("evidence that has no frame")))?,
            key: claim(&task, &checked).map_err(evidence)?,
        };
        Ok((claim, taken.typed(candidate)))
    }
}

impl fmt::Display for Denied {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Input => f.write_str("it was made from another program"),
            Self::Addresses(why) => write!(f, "the program has no addresses: {why}"),
            Self::Unclaimed { module } if module.is_empty() => {
                f.write_str("it has other modules than the build")
            }
            Self::Unclaimed { module } => {
                write!(
                    f,
                    "`{module}` changed in a part that it has no evidence for"
                )
            }
            Self::Overlap { function } => {
                write!(f, "two changes of `{function}` are about one part")
            }
            Self::Place { function, why } => match why {
                NotTaken::Nowhere => write!(f, "`{function}` has no such part"),
                NotTaken::Under => write!(
                    f,
                    "the part of `{function}` is inside a loop, a handler or a local function"
                ),
                NotTaken::Type(why) => write!(f, "the type of the part of `{function}`: {why}"),
                NotTaken::NoAddress => write!(f, "`{function}` reaches code of the host"),
            },
            Self::Profile { function, name } => write!(
                f,
                "the evidence for `{function}` is about `{name}`, which this build does not take"
            ),
            Self::Work { function } => write!(
                f,
                "its changes take too long to check: the work for all of them is done at `{function}`"
            ),
            Self::Evidence { function, why } => {
                write!(f, "the evidence for `{function}` does not hold: {why}")
            }
        }
    }
}
