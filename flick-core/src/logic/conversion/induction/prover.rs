//! The prover's side: a proof without the traces of its conversions, and the
//! kernel's own reduction to fill them in.

use std::collections::{BTreeMap, HashSet};

use super::evidence::{Dom, Event, Evidence, Lemma, Proof, Statement, Term};
use super::{Definitions, Known, Step};
use crate::logic::Failure;

/// The evidence of `lemmas`, whose conversions carry no trace yet. A false
/// step gets the honest trace of its sides: the check is what refuses it.
pub(super) fn evidence(definitions: &Definitions, lemmas: Vec<Lemma>) -> Result<Evidence, Failure> {
    let mut called = HashSet::new();
    let mut traced = Vec::with_capacity(lemmas.len());
    for Lemma { statement, proof } in lemmas {
        let mut prover = Prover {
            known: Known {
                definitions,
                equations: &definitions.equations,
                lemmas: Vec::new(),
            },
            called: &mut called,
        };
        let proof = prover.trace(&statement.params, &statement.left, &statement.right, proof)?;
        traced.push(Lemma { statement, proof });
    }
    let used = (definitions.equations.iter()).filter(|e| called.contains(&e.name));
    Ok(Evidence {
        definitions: used
            .map(|e| (e.name.clone(), e.digest.clone()))
            .collect::<BTreeMap<_, _>>(),
        lemmas: traced,
    })
}

struct Prover<'e> {
    known: Known<'e>,
    called: &'e mut HashSet<String>,
}

impl Prover<'_> {
    fn trace(
        &mut self,
        ctx: &[Dom],
        left: &Term,
        right: &Term,
        proof: Proof,
    ) -> Result<Proof, Failure> {
        Ok(match proof {
            Proof::Conv(..) => Proof::Conv(self.events(left)?, self.events(right)?),
            Proof::Symm(p) => Proof::Symm(Box::new(self.trace(ctx, right, left, *p)?)),
            Proof::Trans(mid, p, q) => {
                let p = self.trace(ctx, left, &mid, *p)?;
                let q = self.trace(ctx, &mid, right, *q)?;
                Proof::Trans(mid, Box::new(p), Box::new(q))
            }
            Proof::Cong {
                context,
                left,
                right,
                proof,
            } => {
                let proof = Box::new(self.trace(ctx, &left, &right, *proof)?);
                Proof::Cong {
                    context,
                    left,
                    right,
                    proof,
                }
            }
            Proof::Use(lemma, args) => {
                for arg in &args {
                    self.events(arg)?;
                }
                Proof::Use(lemma, args)
            }
            Proof::Ind(slot, branches) => {
                let cases = ctx.get(slot).and_then(|d| d.cases(slot, ctx.len()));
                let mut traced = Vec::with_capacity(branches.len());
                for (name, proof) in branches {
                    let case = cases.iter().flatten().find(|c| c.name == name);
                    let proof = match case {
                        Some(case) => {
                            let ctx: Vec<Dom> = ctx.iter().copied().chain(case.added).collect();
                            let left = left.put(slot, &case.value);
                            let right = right.put(slot, &case.value);
                            self.trace(&ctx, &left, &right, proof)?
                        }
                        None => proof,
                    };
                    traced.push((name, proof));
                }
                Proof::Ind(slot, traced)
            }
            hyp @ Proof::Hyp(_) => hyp,
        })
    }

    fn events(&mut self, term: &Term) -> Result<Vec<Event>, Failure> {
        let (_, steps) = self.known.reduced(term)?;
        let mut events = Vec::with_capacity(steps.len());
        for step in steps {
            match step {
                Step::Call { name, .. } => {
                    self.called.insert(name.clone());
                    events.push(Event::Call(name));
                }
                Step::Arm(i) => events.push(Event::Arm(i)),
                // arithmetic is no part of what a conversion of this fragment may retrace
                Step::Branch(_) | Step::Op(..) | Step::Prim(..) => {}
            }
        }
        Ok(events)
    }
}

/// A lemma of `params` whose sides are `left` and `right`.
pub(super) fn lemma(params: &[Dom], left: Term, right: Term, proof: Proof) -> Lemma {
    Lemma {
        statement: Statement {
            params: params.to_vec(),
            left,
            right,
        },
        proof,
    }
}
