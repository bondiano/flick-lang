//! An experiment: a checked rule of induction over a static index. It is
//! compiled for tests only, so no inference, conversion or browser build
//! reaches it.
//!
//! An index lemma says that two index terms are equal for every value of its
//! parameters. Its proof is a finite tree whose leaves are conversions, which
//! the kernel of `same_type` retraces. Induction eliminates one parameter: a
//! branch reuses the slot of the parameter for its recursive field, so the
//! hypothesis is the goal itself, read at that slot, and it proves nothing
//! at the parameter or at a larger index. A proof changes no reduction:
//! outside it the two sides of a lemma stay as different as they were.
//!
//! The evidence is data (`evidence.rs`). A reader replays it over the
//! definitions it checked itself, for the goal it states itself. The same
//! rule is written apart from this one in the reference model
//! (`flick-model/src/type_let/induction.rs`) and in Lean
//! (`Formal/TypeIndex/Induction/Rule.lean`), which proves it sound.

#[path = "induction/cases.rs"]
mod cases;
#[path = "induction/evidence.rs"]
mod evidence;
#[path = "induction/lean.rs"]
mod lean;
#[path = "induction/prover.rs"]
mod prover;
#[path = "induction/tests.rs"]
mod tests;

use std::iter;

use super::reduce::{Kernel, Stop};
use super::{Conversion, Equation, Step, check};
use crate::logic::{Failure, Refused};
use crate::source::Span;
use crate::types::{Index, Type};
use evidence::{Dom, Event, Evidence, Proof, Statement, Term};

/// What the reader of an evidence checked itself: a module and the equations
/// of its `type let`s.
struct Definitions {
    module: String,
    equations: Vec<Equation>,
    span: Span,
}

/// The goal of an induction, which its recursive branches may use at `slot`.
struct Hypothesis {
    slot: usize,
    left: Term,
    right: Term,
}

/// One branch of an elimination: its constructor, what it gives the
/// parameter, and whether it has a recursive field.
struct Case {
    name: &'static str,
    value: Term,
    added: Option<Dom>,
    recursive: bool,
}

impl Dom {
    /// The branches of an elimination of `slot` among `n` parameters. The
    /// head of a list is any term, in a new slot.
    fn cases(self, slot: usize, n: usize) -> Option<[Case; 2]> {
        let base = |name, value| Case {
            name,
            value,
            added: None,
            recursive: false,
        };
        let step = |name, value, added| Case {
            name,
            value,
            added,
            recursive: true,
        };
        match self {
            Dom::Nat => Some([
                base("Zero", Term::Nat(0)),
                step("Succ", Term::Var(slot).succ(), None),
            ]),
            Dom::List => Some([
                base("Nil", Term::app("Nil", [])),
                step(
                    "Cons",
                    Term::app("Cons", [Term::Var(n), Term::Var(slot)]),
                    Some(Dom::Any),
                ),
            ]),
            Dom::Any => None,
        }
    }
}

/// Replays `evidence` for `goal` over the definitions of the reader. Its last
/// lemma has to state that goal, and each definition it names has to be the
/// reader's own.
fn replay(definitions: &Definitions, goal: &Statement, evidence: &Evidence) -> Result<(), Failure> {
    let span = definitions.span;
    let invalid = |why: String| Failure::Invalid { span, why };
    let mut equations = Vec::with_capacity(evidence.definitions.len());
    for (name, digest) in &evidence.definitions {
        let known = (definitions.equations.iter())
            .find(|e| e.name == *name && e.digest == *digest)
            .ok_or_else(|| invalid(format!("the definition of `{name}` is not the reader's")))?;
        equations.push(known.clone());
    }
    if evidence.lemmas.last().map(|l| &l.statement) != Some(goal) {
        return Err(invalid("the evidence proves another goal".to_owned()));
    }
    for (i, lemma) in evidence.lemmas.iter().enumerate() {
        let Statement {
            params,
            left,
            right,
        } = &lemma.statement;
        if !left.scoped(params.len()) || !right.scoped(params.len()) {
            return Err(invalid(format!("lemma {i} names what it does not bind")));
        }
        let known = Known {
            definitions,
            equations: &equations,
            lemmas: (evidence.lemmas[..i].iter())
                .map(|l| &l.statement)
                .collect(),
        };
        known.prove(params, None, left, right, &lemma.proof)?;
    }
    Ok(())
}

/// The equations of an evidence and the lemmas checked before.
struct Known<'e> {
    definitions: &'e Definitions,
    equations: &'e [Equation],
    lemmas: Vec<&'e Statement>,
}

impl Known<'_> {
    fn invalid(&self, why: impl Into<String>) -> Failure {
        Failure::Invalid {
            span: self.definitions.span,
            why: why.into(),
        }
    }

    fn ty(&self, term: &Term) -> Result<Type, Failure> {
        term.ty(self.definitions)
            .ok_or_else(|| self.invalid(format!("{term:?} is no index term")))
    }

    /// Whether `proof` proves `left = right` under `ctx`.
    fn prove(
        &self,
        ctx: &[Dom],
        hypothesis: Option<&Hypothesis>,
        left: &Term,
        right: &Term,
        proof: &Proof,
    ) -> Result<(), Failure> {
        match proof {
            Proof::Conv(a, b) => {
                let sides = [self.ty(left)?, self.ty(right)?];
                check(
                    &Conversion {
                        shown: [format!("{left:?}"), format!("{right:?}")],
                        sides,
                        equations: self.equations.to_vec(),
                        aliases: Vec::new(),
                        trace: [self.steps(a), self.steps(b)],
                    },
                    self.definitions.span,
                )
            }
            Proof::Symm(proof) => self.prove(ctx, hypothesis, right, left, proof),
            Proof::Trans(mid, first, second) => {
                self.prove(ctx, hypothesis, left, mid, first)?;
                self.prove(ctx, hypothesis, mid, right, second)
            }
            Proof::Cong {
                context,
                left: a,
                right: b,
                proof,
            } => {
                if *left != context.fill(a) || *right != context.fill(b) {
                    return Err(self.invalid("a congruence is about other sides"));
                }
                self.prove(ctx, hypothesis, a, b, proof)
            }
            Proof::Hyp(index) => match hypothesis {
                Some(h) if *index == Term::Var(h.slot) && *left == h.left && *right == h.right => {
                    Ok(())
                }
                Some(_) => Err(self.invalid(
                    "the hypothesis holds for the goal at the recursive field and nothing else",
                )),
                None => Err(self.invalid("no induction gives a hypothesis here")),
            },
            Proof::Use(lemma, args) => {
                let Some(lemma) = self.lemmas.get(*lemma) else {
                    return Err(self.invalid("a proof uses only the lemmas before it"));
                };
                if *left != lemma.left.instance(args) || *right != lemma.right.instance(args) {
                    return Err(self.invalid("the lemma at these arguments says something else"));
                }
                if args.len() != lemma.params.len() {
                    return Err(self.invalid("a lemma takes one argument for each parameter"));
                }
                (lemma.params.iter().zip(args)).try_for_each(|(d, arg)| self.value(ctx, *d, arg))
            }
            Proof::Ind(slot, branches) => self.induction(ctx, *slot, left, right, branches),
        }
    }

    fn induction(
        &self,
        ctx: &[Dom],
        slot: usize,
        left: &Term,
        right: &Term,
        branches: &[(String, Proof)],
    ) -> Result<(), Failure> {
        let Some(cases) = ctx.get(slot).and_then(|d| d.cases(slot, ctx.len())) else {
            return Err(self.invalid("only a natural or a list has an induction rule"));
        };
        if !left.scoped(ctx.len()) || !right.scoped(ctx.len()) {
            return Err(self.invalid("a goal names what nothing binds"));
        }
        if !(cases.iter().map(|c| c.name)).eq(branches.iter().map(|(name, _)| name.as_str())) {
            return Err(self.invalid("an elimination has one branch for each constructor"));
        }
        for (case, (_, proof)) in cases.iter().zip(branches) {
            let inner: Vec<Dom> = ctx.iter().copied().chain(case.added).collect();
            let hypothesis = case.recursive.then(|| Hypothesis {
                slot,
                left: left.clone(),
                right: right.clone(),
            });
            self.prove(
                &inner,
                hypothesis.as_ref(),
                &left.put(slot, &case.value),
                &right.put(slot, &case.value),
                proof,
            )?;
        }
        Ok(())
    }

    /// Whether `arg` reduces to a value of `domain`.
    fn value(&self, ctx: &[Dom], domain: Dom, arg: &Term) -> Result<(), Failure> {
        let span = self.definitions.span;
        let (normal, _) = self.reduced(arg)?;
        let normal = match normal {
            Ok(normal) => normal,
            Err(Stop::Domain(why) | Stop::Outside(why)) => {
                return Err(Failure::Refused(Refused { span, why }));
            }
            Err(Stop::Budget | Stop::Limit(_)) => return Err(Failure::Exhausted { span }),
            Err(Stop::Stuck) => Type::Error,
        };
        if is_value(ctx, domain, &normal) {
            Ok(())
        } else {
            Err(Failure::Unproved {
                span,
                left: format!("{arg:?}"),
                right: format!("{domain:?}"),
                note: Some("an argument of a lemma has to be a value of its domain".to_owned()),
            })
        }
    }

    /// The normal form of `term` over the equations of the evidence, with
    /// the steps the kernel took.
    fn reduced(&self, term: &Term) -> Result<(Result<Type, Stop>, Vec<Step>), Failure> {
        let ty = self.ty(term)?;
        let mut kernel = Kernel::new(
            (self.equations.iter()).map(|e| (e.module.as_str(), e.name.as_str(), &*e.body)),
            iter::empty(),
            self.definitions.span.file,
        );
        let normal = kernel.normal(&ty);
        Ok((normal, kernel.trace))
    }

    fn steps(&self, events: &[Event]) -> Vec<Step> {
        let step = |event: &Event| match event {
            Event::Call(name) => Step::Call {
                module: self.definitions.module.clone(),
                name: name.clone(),
            },
            Event::Arm(i) => Step::Arm(*i),
        };
        events.iter().map(step).collect()
    }
}

/// Whether a normal form is built of the constructors of `domain` and of
/// parameters of that domain. A call that waits is no value: it may have none.
fn is_value(ctx: &[Dom], domain: Dom, normal: &Type) -> bool {
    let of = |name: &str| {
        let slot = name.strip_prefix('x').and_then(|n| n.parse::<usize>().ok());
        slot.and_then(|slot| ctx.get(slot)) == Some(&domain)
    };
    match (domain, normal) {
        (Dom::Any, _) => true,
        (_, Type::Var(name)) => of(name),
        (_, Type::Index(index)) => match (domain, &**index) {
            (Dom::Nat, Index::Int(n)) => *n >= 0,
            (Dom::Nat, Index::Succ(n)) => is_value(ctx, domain, n),
            (Dom::List, Index::List(_)) => true,
            (Dom::List, Index::Cons(_, tail)) => is_value(ctx, domain, tail),
            _ => false,
        },
        _ => false,
    }
}
