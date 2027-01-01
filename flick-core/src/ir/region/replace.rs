//! From a region and what a proposer offers for it to the new module, or to the
//! reason why there is none.

use std::fmt;

use flick_ir::{Expr, Module};

use super::steps::Steps;
use super::{Source, Stale, Taken};
use crate::ir::identity::{
    ActionKey, Obligation, RewriteClaim, RewriteMode, RewriteTask, RewriteTerm, SemanticProfile,
};
use crate::logic::rewrite::proof::Proof;
use crate::logic::rewrite::{
    Admission, Asked, Basis, Evidence, MACHINE_STEP, NUMBERS, Plan, Profile, RESULT_STEPS, Refusal,
    Rulebook, Undecided, Verdict, Witness,
};
use crate::logic::{Program, Term, term};

/// What a proposer hands over. None of it is believed.
#[derive(Debug, Clone, Copy)]
pub struct Offer<'a> {
    pub candidate: &'a Expr,
    /// The names of the facts of the place that it relies on.
    pub assumes: &'a [&'a str],
    pub evidence: Evidence<'a>,
}

/// Why the region stays as it is.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Kept {
    /// The task is not about this region: this differs.
    Task(&'static str),
    /// Nothing shows that the two are equal.
    Undecided(Undecided),
    /// They are not.
    Different(Witness),
    /// They differ in a step of a machine. What the place knows of the locals
    /// was not asked.
    Step(Instance),
    Stale(Stale),
}

/// What comes of one run where the two sides differ.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Instance {
    /// The locals with their values, as a program writes them.
    pub locals: Vec<(String, String)>,
    pub region: String,
    pub candidate: String,
}

impl fmt::Display for Instance {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let locals: Vec<_> = (self.locals.iter())
            .map(|(name, value)| format!("{name} = {value}"))
            .collect();
        let (region, candidate) = (&self.region, &self.candidate);
        write!(
            f,
            "with {} the part gives {region}, and the new one {candidate}",
            locals.join(", ")
        )
    }
}

impl fmt::Display for Kept {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Task(what) => write!(f, "the task differs in {what}"),
            Self::Undecided(why) => why.fmt(f),
            Self::Different(_) => f.write_str("the two parts give different values"),
            Self::Step(instance) => instance.fmt(f),
            Self::Stale(Stale::Region) => f.write_str("the program is another one now"),
            Self::Stale(Stale::Candidate) => f.write_str("the new part has no address"),
            Self::Stale(Stale::Ownership) => {
                f.write_str("a caller may write to a value that is shared now")
            }
            Self::Stale(Stale::Recursive) => {
                f.write_str("the new part calls the function that it stands in")
            }
            Self::Stale(Stale::Cycle) => {
                f.write_str("the new part names a module that needs the module of the function")
            }
            Self::Stale(Stale::Form(why)) => {
                write!(f, "the new part is no expression of the compiler: {why}")
            }
        }
    }
}

/// The address of the question whether `checked` may stand for the region.
pub(super) fn claim(task: &RewriteTask, checked: &RewriteTerm) -> Result<ActionKey, Kept> {
    let claim = task.hash().and_then(|task| {
        let candidate = checked.clone();
        RewriteClaim { task, candidate }.key()
    });
    claim.map_err(|_| Kept::Task("a part that has no frame"))
}

/// Whether `task` asks for a region equal to `taken`.
fn asks(task: &RewriteTask, taken: &Taken) -> Result<(), Kept> {
    if task.semantics != SemanticProfile::current() {
        return Err(Kept::Task("the version of the semantics"));
    }
    if (&task.place, &task.region) != (&taken.place, &taken.term) {
        return Err(Kept::Task("the region"));
    }
    if task.interfaces != taken.interfaces {
        return Err(Kept::Task("the declarations"));
    }
    match (task.mode, task.obligation) {
        (RewriteMode::Optimize, Obligation::Equal) => Ok(()),
        _ => Err(Kept::Undecided(Undecided::Unsupported(
            "only a region and its equal are compared".into(),
        ))),
    }
}

/// A candidate in the place of a region, and what a proof of it has to be about.
struct Asking<'b> {
    region: Admission,
    candidate: Term,
    checked: RewriteTerm,
    asked: Asked<'b>,
}

impl Source<'_> {
    /// The module of `taken` with the candidate in its place, and why it may
    /// stand there. Everything about the two sides is found out here: `offer`
    /// says where to look.
    ///
    /// # Errors
    ///
    /// When nothing shows that they are equal, or the new program may not end.
    /// The program is as it was.
    pub fn replace(
        &self,
        taken: &Taken,
        task: &RewriteTask,
        offer: &Offer<'_>,
        book: Rulebook<'_>,
    ) -> Result<(Module, Basis), Kept> {
        let mut work = RESULT_STEPS;
        let (checked, basis) = self.judge(taken, task, offer, book, &mut work)?;
        let module = (self.put(taken, &checked, offer.candidate)).map_err(Kept::Stale)?;
        Ok((module, basis))
    }

    /// That the candidate is equal to `taken` in this program, and the address
    /// that it was checked under. The program with it is another question. `work`
    /// is as in [`Admission::decide`].
    pub(super) fn judge<'b>(
        &self,
        taken: &Taken,
        task: &'b RewriteTask,
        offer: &Offer<'_>,
        book: Rulebook<'b>,
        work: &mut u64,
    ) -> Result<(RewriteTerm, Basis), Kept> {
        let names = (self as &dyn Program, self.lang);
        let profile = Profile::find(&task.profile.0, task.profile.1);
        let (checked, decided) = if profile == Some(&NUMBERS) || profile == Some(&MACHINE_STEP) {
            asks(task, taken)?;
            if !offer.assumes.is_empty() {
                let why = "no fact of the place is used for numbers and machines";
                return Err(Kept::Undecided(Undecided::Unsupported(why.into())));
            }
            let (checked, asked) = self.about(taken, task, offer.candidate, book)?;
            let decided = if profile == Some(&NUMBERS) {
                let region = &taken.region;
                region.compute(offer.candidate, offer.evidence, &asked, names, work)
            } else {
                Ok(Verdict::Equal(self.step(taken, offer, work)?))
            };
            (checked, decided)
        } else {
            let asking = self.ask(taken, task, (offer.candidate, offer.assumes), book)?;
            let region = asking.region;
            let decided =
                region.decide(asking.candidate, offer.evidence, &asking.asked, names, work);
            (asking.checked, decided)
        };
        match decided.map_err(Kept::Undecided)? {
            Verdict::Equal(basis) => Ok((checked, basis)),
            Verdict::Different(witness) => Err(Kept::Different(witness)),
        }
    }

    /// Why the candidate decides as the region does, in each state of a machine.
    fn step(&self, taken: &Taken, offer: &Offer<'_>, work: &mut u64) -> Result<Basis, Kept> {
        let unsupported = |why: &str| Kept::Undecided(Undecided::Unsupported(why.into()));
        let Evidence::Steps(reach) = offer.evidence else {
            return Err(unsupported("the evidence is not about a machine"));
        };
        match self.steps(taken, offer.candidate, reach, work) {
            Ok(runs) => Ok(Basis::Steps(runs)),
            Err(Steps::Different(instance)) => Err(Kept::Step(instance)),
            Err(Steps::Exhausted) => Err(Kept::Undecided(Undecided::Exhausted)),
            Err(Steps::Unknown(why)) => Err(unsupported(&why)),
        }
    }

    /// A proof to offer for what a pass of the optimizer made of `taken`, by
    /// one rule of the task if one says it. Nothing has checked it yet.
    ///
    /// # Errors
    ///
    /// When no proof about this candidate could be accepted.
    pub fn certify<'b>(
        &self,
        taken: &Taken,
        task: &'b RewriteTask,
        candidate: &Expr,
        book: Rulebook<'b>,
    ) -> Result<Proof, Kept> {
        let asking = self.ask(taken, task, (candidate, &[]), book)?;
        let names = (self as &dyn Program, self.lang);
        let proof = (asking.region).certify(asking.candidate, &asking.asked, names);
        proof.map_err(Kept::Undecided)
    }

    fn ask<'b>(
        &self,
        taken: &Taken,
        task: &'b RewriteTask,
        (expr, assumes): (&Expr, &[&str]),
        book: Rulebook<'b>,
    ) -> Result<Asking<'b>, Kept> {
        asks(task, taken)?;
        let outside = |refused| Kept::Undecided(Undecided::Refused(refused));
        let plan = Plan {
            profile: (&task.profile.0, task.profile.1),
            laws: &[],
            assumes,
        };
        let region = self.admit(taken, plan).map_err(outside)?;
        let candidate = term(expr).map_err(|refused| outside(Refusal::Outside(refused)))?;
        let (checked, asked) = match self.about(taken, task, expr, book) {
            // code of the host has no address, and is refused for what it is
            Err(stale @ Kept::Stale(Stale::Candidate)) => {
                let why = region.statement(candidate, (self, self.lang)).err();
                return Err(why.map_or(stale, outside));
            }
            about => about?,
        };
        Ok(Asking {
            region,
            candidate,
            checked,
            asked,
        })
    }

    /// The address of a candidate, and what evidence for it has to be about.
    fn about<'b>(
        &self,
        taken: &Taken,
        task: &'b RewriteTask,
        candidate: &Expr,
        book: Rulebook<'b>,
    ) -> Result<(RewriteTerm, Asked<'b>), Kept> {
        let checked = (self.candidate(taken, candidate)).ok_or(Kept::Stale(Stale::Candidate))?;
        let asked = Asked {
            claim: claim(task, &checked)?,
            registry: task.registry,
            rules: &task.rules,
            book,
        };
        Ok((checked, asked))
    }
}
