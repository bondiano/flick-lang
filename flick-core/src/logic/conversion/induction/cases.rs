//! The proofs of the experiment and the evidence it refuses, each with the
//! goal its reader states and the answer it gets. `tests.rs` keeps them in
//! `tests/index_induction`, whose files the reference model replays too, and
//! in Lean.

use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use super::Definitions;
use super::evidence::Dom::{Any, List, Nat};
use super::evidence::{Dom, Evidence, Lemma, Proof, Statement, Term};
use super::prover::{evidence, lemma};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub(super) struct Example {
    pub(super) name: String,
    pub(super) answer: String,
    pub(super) goal: Statement,
    /// Kept as data: a case may be no evidence at all.
    pub(super) evidence: Value,
}

fn var(slot: usize) -> Term {
    Term::Var(slot)
}

fn zero() -> Term {
    Term::Nat(0)
}

fn add(a: Term, b: Term) -> Term {
    Term::app("Add", [a, b])
}

fn down(n: Term) -> Term {
    Term::app("Down", [n])
}

fn pred(n: Term) -> Term {
    Term::app("Pred", [n])
}

fn vec(n: Term, a: Term) -> Term {
    Term::app("Vec", [n, a])
}

fn map_id(xs: Term) -> Term {
    Term::app("Map", [Term::app("Id", []), xs])
}

/// A conversion whose traces the prover fills in.
fn conv() -> Proof {
    Proof::Conv(Vec::new(), Vec::new())
}

fn trans(mid: Term, first: Proof, second: Proof) -> Proof {
    Proof::Trans(mid, Box::new(first), Box::new(second))
}

fn symm(proof: Proof) -> Proof {
    Proof::Symm(Box::new(proof))
}

fn cong(context: Term, left: Term, right: Term, proof: Proof) -> Proof {
    Proof::Cong {
        context,
        left,
        right,
        proof: Box::new(proof),
    }
}

fn hyp(slot: usize) -> Proof {
    Proof::Hyp(var(slot))
}

fn ind<const N: usize>(slot: usize, branches: [(&str, Proof); N]) -> Proof {
    Proof::Ind(slot, branches.map(|(name, p)| (name.to_owned(), p)).into())
}

/// `Add n 0 = n`: `Succ` of both sides of the hypothesis.
pub(super) fn add_zero_right() -> Lemma {
    let step = trans(
        add(var(0), zero()).succ(),
        conv(),
        cong(Term::Hole.succ(), add(var(0), zero()), var(0), hyp(0)),
    );
    lemma(
        &[Nat],
        add(var(0), zero()),
        var(0),
        ind(0, [("Zero", conv()), ("Succ", step)]),
    )
}

/// `Vec (Add n 0) a = Vec n a`, by the lemma before it.
fn vec_add_zero(proof: Proof) -> Lemma {
    lemma(
        &[Nat, Any],
        vec(add(var(0), zero()), var(1)),
        vec(var(0), var(1)),
        proof,
    )
}

fn vec_by_lemma() -> Proof {
    cong(
        vec(Term::Hole, var(1)),
        add(var(0), zero()),
        var(0),
        Proof::Use(0, vec![var(0)]),
    )
}

/// `Add n (Succ m) = Succ (Add n m)`.
fn add_succ_right() -> Lemma {
    let (n, m) = (|| var(0), || var(1));
    let step = trans(
        add(n(), m().succ()).succ(),
        conv(),
        trans(
            add(n(), m()).succ().succ(),
            cong(
                Term::Hole.succ(),
                add(n(), m().succ()),
                add(n(), m()).succ(),
                hyp(0),
            ),
            conv(),
        ),
    );
    lemma(
        &[Nat, Nat],
        add(n(), m().succ()),
        add(n(), m()).succ(),
        ind(0, [("Zero", conv()), ("Succ", step)]),
    )
}

/// `Add n m = Add m n`, by the two lemmas before it.
fn add_comm() -> Lemma {
    let (n, m) = (|| var(0), || var(1));
    let base = trans(m(), conv(), symm(Proof::Use(0, vec![m()])));
    let step = trans(
        add(n(), m()).succ(),
        conv(),
        trans(
            add(m(), n()).succ(),
            cong(Term::Hole.succ(), add(n(), m()), add(m(), n()), hyp(0)),
            symm(Proof::Use(1, vec![m(), n()])),
        ),
    );
    lemma(
        &[Nat, Nat],
        add(n(), m()),
        add(m(), n()),
        ind(0, [("Zero", base), ("Succ", step)]),
    )
}

/// `Down n = 0`: the hypothesis is the goal of the step.
fn down_zero() -> Lemma {
    lemma(
        &[Nat],
        down(var(0)),
        zero(),
        ind(
            0,
            [
                ("Zero", conv()),
                ("Succ", trans(down(var(0)), conv(), hyp(0))),
            ],
        ),
    )
}

/// `Down n = Down m`, as both are 0.
fn same_down() -> Lemma {
    lemma(
        &[Nat, Nat],
        down(var(0)),
        down(var(1)),
        trans(
            zero(),
            Proof::Use(0, vec![var(0)]),
            symm(Proof::Use(0, vec![var(1)])),
        ),
    )
}

/// `Map Id xs = xs`.
fn map_id_law() -> Lemma {
    let cons = |tail| Term::app("Cons", [var(1), tail]);
    let step = trans(
        cons(map_id(var(0))),
        conv(),
        cong(cons(Term::Hole), map_id(var(0)), var(0), hyp(0)),
    );
    lemma(
        &[List],
        map_id(var(0)),
        var(0),
        ind(0, [("Nil", conv()), ("Cons", step)]),
    )
}

/// The lemmas the experiment proves. The first two are conversions alone.
fn proved() -> Vec<(&'static str, Vec<Lemma>)> {
    let left_step = add(var(0).succ(), var(1));
    vec![
        (
            "add_zero_left",
            vec![lemma(&[Nat], add(zero(), var(0)), var(0), conv())],
        ),
        (
            "add_succ_left",
            vec![lemma(
                &[Nat, Nat],
                left_step,
                add(var(0), var(1)).succ(),
                conv(),
            )],
        ),
        ("add_zero_right", vec![add_zero_right()]),
        (
            "vec_add_zero",
            vec![add_zero_right(), vec_add_zero(vec_by_lemma())],
        ),
        ("down_zero", vec![down_zero()]),
        ("map_id", vec![map_id_law()]),
        (
            "add_comm",
            vec![add_zero_right(), add_succ_right(), add_comm()],
        ),
    ]
}

/// `Add n 0 = n` by an induction with these branches.
fn right_zero_by(branches: Vec<(&str, Proof)>) -> Vec<Lemma> {
    let branches = (branches.into_iter())
        .map(|(name, p)| (name.to_owned(), p))
        .collect();
    vec![right_zero(Proof::Ind(0, branches))]
}

/// `Add n 0 = n` by `proof`.
fn right_zero(proof: Proof) -> Lemma {
    Lemma {
        proof,
        ..add_zero_right()
    }
}

/// The step of `Add n 0 = n` with `proof` for what the hypothesis proves.
fn right_zero_step(proof: Proof) -> Proof {
    trans(
        add(var(0), zero()).succ(),
        conv(),
        cong(Term::Hole.succ(), add(var(0), zero()), var(0), proof),
    )
}

/// `Add arg 0 = arg` by the lemma, for an `arg` over `params`.
fn right_zero_at(params: &[Dom], arg: Term) -> Vec<Lemma> {
    let by = Proof::Use(0, vec![arg.clone()]);
    vec![
        add_zero_right(),
        lemma(params, add(arg.clone(), zero()), arg, by),
    ]
}

/// An example by its name, its answer and its lemmas, before they are traced.
type Refused = (&'static str, &'static str, Vec<Lemma>);

/// Eliminations, lemmas and hypotheses used where the rule does not allow it.
fn misused() -> Vec<Refused> {
    let hyp_at = |index| right_zero_step(Proof::Hyp(index));
    vec![
        (
            "missing_branch",
            "malformed",
            right_zero_by(vec![("Zero", conv())]),
        ),
        (
            "repeated_branch",
            "malformed",
            right_zero_by(vec![("Zero", conv()), ("Zero", conv())]),
        ),
        (
            "branch_of_another_domain",
            "malformed",
            right_zero_by(vec![("Nil", conv()), ("Cons", conv())]),
        ),
        (
            "circular_lemma",
            "malformed",
            vec![right_zero(Proof::Use(0, vec![var(0)]))],
        ),
        (
            "lemma_after_its_use",
            "malformed",
            vec![right_zero(Proof::Use(1, vec![var(0)])), add_zero_right()],
        ),
        (
            "hypothesis_at_the_original_argument",
            "malformed",
            right_zero_by(vec![("Zero", conv()), ("Succ", hyp_at(var(0).succ()))]),
        ),
        (
            "hypothesis_at_a_larger_argument",
            "malformed",
            right_zero_by(vec![
                ("Zero", conv()),
                ("Succ", hyp_at(var(0).succ().succ())),
            ]),
        ),
        (
            "hypothesis_for_the_whole_goal",
            "malformed",
            right_zero_by(vec![("Zero", conv()), ("Succ", hyp(0))]),
        ),
        (
            "hypothesis_in_the_base",
            "malformed",
            right_zero_by(vec![("Zero", hyp(0)), ("Succ", right_zero_step(hyp(0)))]),
        ),
        (
            "hypothesis_without_an_induction",
            "malformed",
            vec![right_zero(hyp(0))],
        ),
    ]
}

/// Proofs of the right shape whose equations, values or budget do not hold.
fn unsound() -> Vec<Refused> {
    let false_step = trans(add(var(0), zero()), conv(), hyp(0));
    vec![
        (
            "false_successor_equation",
            "unproved",
            right_zero_by(vec![("Zero", conv()), ("Succ", false_step)]),
        ),
        (
            "false_closed_equation",
            "disproved",
            vec![lemma(&[], zero().succ(), zero(), conv())],
        ),
        ("plain_conversion", "unproved", vec![right_zero(conv())]),
        (
            "no_global_rewrite",
            "unproved",
            vec![add_zero_right(), vec_add_zero(conv())],
        ),
        (
            "no_injectivity",
            "malformed",
            vec![
                down_zero(),
                same_down(),
                lemma(
                    &[Nat, Nat],
                    var(0),
                    var(1),
                    Proof::Use(1, vec![var(0), var(1)]),
                ),
            ],
        ),
        (
            "pred_of_zero_as_a_natural",
            "outside",
            right_zero_at(&[], pred(zero())),
        ),
        (
            "pred_of_a_parameter_as_a_natural",
            "unproved",
            right_zero_at(&[Nat], pred(var(0))),
        ),
        (
            "down_of_pred_of_zero",
            "outside",
            vec![
                down_zero(),
                lemma(
                    &[],
                    down(pred(zero())),
                    zero(),
                    Proof::Use(0, vec![pred(zero())]),
                ),
            ],
        ),
        (
            "pred_of_zero_equals_itself",
            "outside",
            vec![lemma(&[], pred(zero()), pred(zero()), conv())],
        ),
        (
            "any_term_as_a_natural",
            "unproved",
            right_zero_at(&[Any], var(0)),
        ),
        (
            "induction_on_any_term",
            "malformed",
            vec![lemma(
                &[Any],
                var(0),
                var(0),
                ind(0, [("Zero", conv()), ("Succ", conv())]),
            )],
        ),
        (
            "exhausted_budget",
            "exhausted",
            vec![lemma(
                &[],
                add(Term::Nat(500), zero()),
                Term::Nat(500),
                conv(),
            )],
        ),
        (
            "unbound_variable",
            "malformed",
            vec![lemma(&[Nat], var(1), var(1), conv())],
        ),
    ]
}

/// Honest evidence with one thing changed after it was written.
fn tampered(honest: &Evidence) -> Vec<(&'static str, Statement, Value)> {
    let goal = honest.lemmas[0].statement.clone();
    let value = json!(honest);
    let with = |pointer: &str, new: Value| {
        let mut value = value.clone();
        *value.pointer_mut(pointer).expect("a place in the evidence") = new;
        value
    };
    let base = "/lemmas/0/proof/ind/1/0/1/conv/0";
    let other_goal = Statement {
        right: var(0).succ(),
        ..goal.clone()
    };
    vec![
        ("altered_goal", other_goal, value.clone()),
        (
            "altered_statement",
            goal.clone(),
            with("/lemmas/0/statement/right", json!(["Succ", "x0"])),
        ),
        (
            "altered_digest",
            goal.clone(),
            with("/definitions/Add", json!("0000000000000000")),
        ),
        (
            "definition_left_out",
            goal.clone(),
            with("/definitions", json!({})),
        ),
        ("altered_step", goal.clone(), with(base, json!(["Add", 1]))),
        ("dropped_step", goal.clone(), with(base, json!(["Add"]))),
        (
            "added_step",
            goal.clone(),
            with(base, json!(["Add", 0, "Add"])),
        ),
        ("no_lemma", goal.clone(), with("/lemmas", json!([]))),
        (
            "unknown_rule",
            goal.clone(),
            with("/lemmas/0/proof", json!({ "trusted": [] })),
        ),
        (
            "unknown_definition",
            goal,
            with("/definitions", json!({ "Add": "", "Trusted": "" })),
        ),
    ]
}

/// Every example in the order the files keep.
pub(super) fn examples(definitions: &Definitions) -> Vec<Example> {
    let export = |lemmas| evidence(definitions, lemmas).expect("the prover reads its own terms");
    let example = |name: &str, answer: &str, evidence: &Evidence| Example {
        name: name.to_owned(),
        answer: answer.to_owned(),
        goal: (evidence.lemmas.last().expect("a lemma")).statement.clone(),
        evidence: json!(evidence),
    };
    let honest = export(vec![add_zero_right()]);
    let tampered = (tampered(&honest).into_iter()).map(|(name, goal, evidence)| Example {
        name: name.to_owned(),
        answer: "malformed".to_owned(),
        goal,
        evidence,
    });
    (proved().into_iter())
        .map(|(name, lemmas)| example(name, "proved", &export(lemmas)))
        .chain(
            (misused().into_iter().chain(unsound()))
                .map(|(name, answer, lemmas)| example(name, answer, &export(lemmas))),
        )
        .chain(tampered)
        .collect()
}

impl Proof {
    /// The rules of the proof and the steps its conversions retrace.
    pub(super) fn size(&self) -> (usize, usize) {
        let sum = |parts: &[(usize, usize)]| {
            (parts.iter()).fold((1, 0), |(r, s), (rules, steps)| (r + rules, s + steps))
        };
        match self {
            Proof::Conv(a, b) => (1, a.len() + b.len()),
            Proof::Symm(p) | Proof::Cong { proof: p, .. } => sum(&[p.size()]),
            Proof::Trans(_, p, q) => sum(&[p.size(), q.size()]),
            Proof::Hyp(_) | Proof::Use(..) => (1, 0),
            Proof::Ind(_, branches) => {
                sum(&branches.iter().map(|(_, p)| p.size()).collect::<Vec<_>>())
            }
        }
    }
}

/// `Add n 0 = n` at the number `n`: by conversion, and by the lemma.
pub(super) fn at_number(n: u64) -> [Vec<Lemma>; 2] {
    let by_conversion = lemma(&[], add(Term::Nat(n), zero()), Term::Nat(n), conv());
    [vec![by_conversion], right_zero_at(&[], Term::Nat(n))]
}
