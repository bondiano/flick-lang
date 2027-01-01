//! From a region and what a proposer offers for it to the new module, or to the
//! reason why there is none.

use flick_ir::{Expr, Module};

use super::{Source, Stale, Taken};
use crate::ir::identity::{Obligation, RewriteClaim, RewriteMode, RewriteTask, SemanticProfile};
use crate::logic::rewrite::{
    Asked, Basis, Evidence, Plan, Refusal, Rulebook, Undecided, Verdict, Witness,
};
use crate::logic::{Program, term};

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
    Stale(Stale),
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

impl Source<'_> {
    /// The module of `taken` with the candidate in its place, and why it may
    /// stand there. Everything about the two sides is found out here: `offer`
    /// says where to look.
    ///
    /// # Errors
    ///
    /// When nothing shows that they are equal. The program is as it was.
    pub fn replace<'b>(
        &self,
        taken: &Taken,
        task: &'b RewriteTask,
        offer: &Offer<'_>,
        book: Rulebook<'b>,
    ) -> Result<(Module, Basis), Kept> {
        asks(task, taken)?;
        let outside = |refused| Kept::Undecided(Undecided::Refused(refused));
        let plan = Plan {
            profile: (&task.profile.0, task.profile.1),
            laws: &[],
            assumes: offer.assumes,
        };
        let region = self.admit(taken, plan).map_err(outside)?;
        let side = term(offer.candidate).map_err(|refused| outside(Refusal::Outside(refused)))?;
        let names = (self as &dyn Program, self.lang);
        let Some(checked) = self.candidate(taken, offer.candidate) else {
            // code of the host has no address, and is refused for what it is
            let why = region.statement(side, names).err();
            return Err(why.map_or(Kept::Stale(Stale::Candidate), outside));
        };
        let claim = task.hash().and_then(|task| {
            let candidate = checked.clone();
            RewriteClaim { task, candidate }.key()
        });
        let asked = Asked {
            claim: claim.map_err(|_| Kept::Task("a part of it has no frame"))?,
            registry: task.registry,
            rules: &task.rules,
            book,
        };
        let decided = region.decide(side, offer.evidence, &asked, names);
        let basis = match decided.map_err(Kept::Undecided)? {
            Verdict::Equal(basis) => basis,
            Verdict::Different(witness) => return Err(Kept::Different(witness)),
        };
        let module = (self.put(taken, &checked, offer.candidate)).map_err(Kept::Stale)?;
        Ok((module, basis))
    }
}
