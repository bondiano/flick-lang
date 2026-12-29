//! The arithmetic certificates as a Lean replay (`just formal-proofs`). The
//! refutations come from the search and the range certificates from the
//! contract prover; the altered ones are made from those. Every answer the
//! replay states is the one a checker of the compiler gave. The points and
//! the values at them are written here by hand.

mod lean;

use std::path::Path;
use std::{env, fs};

use super::super::state::{INT_MAX, INT_MIN};
use super::super::{
    ContractCert, ContractFailure, ContractSpec, IntCmpOp, LeafCert, PathCert, RangeCert, Term,
    VerifiedContracts, check_contract_cert, prove_contract,
};
use super::{FakeProgram, lang, span, tadd, tcmp, tint, tneg, tsub, tvar};
use crate::logic::omega::{BUDGET, Linear, Outcome, Proof, Step, check, decide};
use crate::logic::{DOMAIN_V2, Data, Ty};

/// A system of facts with a certificate.
#[derive(Clone)]
struct Refutation {
    name: &'static str,
    facts: Vec<Linear>,
    vars: usize,
    proof: Proof,
    /// Integers that satisfy the facts, and the value of each fact there: a
    /// certificate of these facts must be refused.
    point: Option<(Vec<i128>, Vec<i128>)>,
}

fn lin(terms: &[(usize, i128)], constant: i128) -> Linear {
    Linear::new(terms.iter().copied(), constant).expect("small")
}

/// `form == 0`, as two facts.
fn zero(form: &Linear) -> [Linear; 2] {
    [form.clone(), form.neg().expect("small")]
}

/// `lo <= x_v <= hi`.
fn between(v: usize, lo: i128, hi: i128) -> [Linear; 2] {
    [lin(&[(v, 1)], -lo), lin(&[(v, -1)], hi)]
}

fn refute(facts: &[Linear], vars: usize) -> Proof {
    match decide(facts, vars, BUDGET) {
        Outcome::Refuted(proof) => proof,
        other => panic!("{facts:?} is not refuted: {other:?}"),
    }
}

/// Facts the search refutes.
fn refuted() -> Vec<Refutation> {
    let systems = [
        // x <= -5 and x >= -4
        (
            "negative_constants",
            1,
            vec![lin(&[(0, -1)], -5), lin(&[(0, 1)], 4)],
        ),
        // 2x >= 1 and 2x <= 1
        ("divisor", 1, zero(&lin(&[(0, 2)], -1)).to_vec()),
        // 6x + 4y == 3
        (
            "divisor_of_two",
            2,
            zero(&lin(&[(0, 6), (1, 4)], -3)).to_vec(),
        ),
        // x < y and y < x + 1
        (
            "strict_bounds",
            2,
            vec![lin(&[(0, -1), (1, 1)], -1), lin(&[(0, 1), (1, -1)], 0)],
        ),
        // x <= 2147483647 and x > 2147483647
        (
            "past_the_largest_int",
            1,
            vec![lin(&[(0, -1)], INT_MAX), lin(&[(0, 1)], -INT_MAX - 1)],
        ),
        // -2^127 * x >= 0 and x >= 1
        (
            "smallest_coefficient",
            1,
            vec![lin(&[(0, i128::MIN)], 0), lin(&[(0, 1)], -1)],
        ),
        // 3x + 5y == 1 with 0 <= x, y <= 1
        (
            "fresh_variable",
            2,
            [
                zero(&lin(&[(0, 3), (1, 5)], -1)),
                between(0, 0, 1),
                between(1, 0, 1),
            ]
            .concat(),
        ),
        // Pugh's example: rational points, whose integer neighbours all fail
        // 27 <= 11x + 13y <= 45 and -10 <= 7x - 9y <= 4
        (
            "dark_shadow",
            2,
            vec![
                lin(&[(0, 11), (1, 13)], -27),
                lin(&[(0, -11), (1, -13)], 45),
                lin(&[(0, 7), (1, -9)], 10),
                lin(&[(0, -7), (1, 9)], 4),
            ],
        ),
    ];
    (systems.into_iter())
        .map(|(name, vars, facts)| Refutation {
            name,
            vars,
            proof: refute(&facts, vars),
            facts,
            point: None,
        })
        .collect()
}

/// A certificate that must be refused, of facts that hold at `point` with
/// the values `values`.
fn forged<const N: usize>(
    name: &'static str,
    facts: &[Linear; N],
    proof: Proof,
    point: &[i128],
    values: [i128; N],
) -> Refutation {
    Refutation {
        name,
        facts: facts.to_vec(),
        vars: point.len(),
        proof,
        point: Some((point.to_vec(), values.to_vec())),
    }
}

fn steps(steps: Vec<Step>, last: usize) -> Proof {
    Proof::Derive(steps, Box::new(Proof::Absurd(last)))
}

/// `x0 + constant` and `-x0 + constant`.
fn x(constant: i128) -> Linear {
    lin(&[(0, 1)], constant)
}

fn minus_x(constant: i128) -> Linear {
    lin(&[(0, -1)], constant)
}

/// `0 >= 0`, which is its own negation.
fn nothing() -> Step {
    Step::Comb(Vec::new())
}

fn sum(i: usize, j: usize) -> Step {
    Step::Comb(vec![(i, 1), (j, 1)])
}

fn fresh(eq: usize, neg: usize, m: i128, form: Linear) -> Step {
    Step::Fresh { eq, neg, m, form }
}

/// Certificates of facts an integer point satisfies. Most would be accepted
/// if `check` left out the condition the name says; the others end in a fact
/// that is no contradiction.
fn forgeries() -> Vec<Refutation> {
    [forged_steps(), forged_indices(), forged_splits()].concat()
}

fn forged_steps() -> Vec<Refutation> {
    vec![
        // the proof of 2x == 1
        forged(
            "other_facts",
            &[lin(&[(0, 2)], 0), lin(&[(0, -2)], 0)],
            refute(&zero(&lin(&[(0, 2)], -1)), 1),
            &[0],
            [0, 0],
        ),
        forged(
            "zero_is_no_contradiction",
            &[x(0), minus_x(0)],
            steps(vec![sum(0, 1)], 2),
            &[0],
            [0, 0],
        ),
        // 3x >= 3 divided by 2 is no x >= 2
        forged(
            "divisor_of_no_coefficient",
            &[lin(&[(0, 3)], -3), minus_x(1)],
            steps(vec![Step::Tighten(0, 2), sum(1, 2)], 3),
            &[1],
            [0, 0],
        ),
        // 2x >= 4 divided by -2 is x <= 2
        forged(
            "negative_divisor",
            &[lin(&[(0, 2)], -4), x(-3)],
            steps(vec![Step::Tighten(0, -2), sum(1, 2)], 3),
            &[3],
            [2, 0],
        ),
        // x >= 2 without x >= 1
        forged(
            "negative_combination",
            &[x(-2), x(-1)],
            steps(vec![Step::Comb(vec![(0, 1), (1, -1)])], 2),
            &[3],
            [1, 2],
        ),
        // `x >= 0` and `x <= 1` are no equality, so `x` may be odd
        forged(
            "no_equality",
            &[x(0), minus_x(1), x(-1)],
            steps(
                vec![
                    fresh(0, 1, 2, x(0)),
                    sum(1, 4),
                    Step::Tighten(5, 2),
                    sum(2, 3),
                    Step::Tighten(7, 2),
                    sum(6, 8),
                ],
                9,
            ),
            &[1],
            [1, 0, 0],
        ),
        // 2x == 0 does not make x - 1 a multiple of 3
        forged(
            "no_multiple",
            &[lin(&[(0, 2)], 0), lin(&[(0, -2)], 0)],
            steps(
                vec![
                    fresh(0, 1, 3, x(-1)),
                    Step::Tighten(0, 2),
                    Step::Tighten(1, 2),
                    sum(2, 4),
                    Step::Tighten(6, 3),
                    sum(3, 5),
                    Step::Tighten(8, 3),
                    sum(7, 9),
                ],
                10,
            ),
            &[0],
            [0, 0],
        ),
        // 2s == 2s + 2
        forged(
            "form_with_the_fresh_variable",
            &[x(-1)],
            steps(vec![nothing(), fresh(1, 1, 2, lin(&[(1, 2)], 2))], 2),
            &[1],
            [0],
        ),
        forged("missing_fact", &[x(0)], Proof::Absurd(1), &[0], [0]),
    ]
}

/// A fresh variable that a fact already names.
fn forged_indices() -> Vec<Refutation> {
    let reuse = || {
        let unit = || fresh(1, 1, 1, Linear::constant(0));
        steps(vec![nothing(), unit(), unit(), sum(0, 5)], 6)
    };
    let mut out = vec![
        // the second fresh variable is not the first of the facts
        forged("reused_variable", &[x(-1)], reuse(), &[1], [0]),
    ];
    // the fresh variable would be the one the fact names but `vars` does not count
    let once = steps(
        vec![nothing(), fresh(1, 1, 1, Linear::constant(0)), sum(0, 3)],
        4,
    );
    out.push(Refutation {
        vars: 0,
        ..forged("uncounted_variable", &[x(-1)], once, &[1], [0])
    });
    // the counter at its largest value: one more would be variable 0
    out.push(Refutation {
        vars: usize::MAX,
        ..forged("last_index", &[x(-1)], reuse(), &[1], [0])
    });
    out
}

fn forged_splits() -> Vec<Refutation> {
    // the next variable is `value`, which contradicts fact 1 by side `side`
    let defines = |value, side| {
        steps(
            vec![
                nothing(),
                fresh(2, 2, 1, Linear::constant(value)),
                sum(1, side),
            ],
            5,
        )
    };
    let gap = || Box::new(steps(vec![sum(0, 2)], 3));
    vec![
        // x >= 1, or x <= -1: the second half also has x == 0
        forged(
            "split_with_a_gap",
            &[minus_x(0), x(0)],
            Proof::Split(x(-1), gap(), Box::new(steps(vec![sum(1, 2)], 3))),
            &[0],
            [0, 0],
        ),
        // each half then defines the variable it is split on another way
        forged(
            "split_on_the_fresh_variable",
            &[x(-1)],
            Proof::Split(
                lin(&[(1, 1)], 0),
                Box::new(defines(-1, 4)),
                Box::new(defines(0, 3)),
            ),
            &[1],
            [0],
        ),
        // the proof of the first half given for both
        forged(
            "omitted_branch",
            &[minus_x(0), x(0)],
            Proof::Split(x(-1), gap(), gap()),
            &[0],
            [0, 0],
        ),
    ]
}

/// Facts no integer satisfies, whose certificate leaves `i128`: a limit gives
/// no proof. Beside each, one that stays inside.
fn limits() -> Vec<Refutation> {
    let facts = zero(&lin(&[(0, 1 << 126)], 0));
    let facts = [
        facts[0].clone(),
        Linear {
            constant: -1,
            ..facts[1].clone()
        },
    ];
    let scaled = |c| steps(vec![Step::Comb(vec![(0, c), (1, c)])], 2);
    let halves = |constant| {
        let absurd = || Box::new(Proof::Absurd(0));
        Proof::Split(Linear::constant(constant), absurd(), absurd())
    };
    let example = |name, facts: &[Linear], vars, proof| Refutation {
        name,
        facts: facts.to_vec(),
        vars,
        proof,
        point: None,
    };
    let never = [Linear::constant(-1)];
    vec![
        example("coefficient_inside", &facts, 1, scaled(1)),
        example("coefficient_outside", &facts, 1, scaled(2)),
        example("constant_inside", &never, 0, halves(i128::MAX)),
        example("constant_outside", &never, 0, halves(i128::MIN)),
    ]
}

/// A body with its range certificates.
struct Body {
    name: &'static str,
    params: &'static [&'static str],
    requires: Vec<(IntCmpOp, Term, Term)>,
    term: Term,
    certs: Vec<RangeCert>,
    /// Arguments the contract allows.
    args: Vec<i128>,
    /// What the program computes there.
    wrapped: i128,
    /// The value over the integers.
    exact: i128,
}

impl Body {
    fn spec(&self) -> ContractSpec {
        ContractSpec {
            module: "App".into(),
            name: self.name.into(),
            decl_span: span(),
            contract_span: span(),
            params: (self.params.iter())
                .map(|x| ((*x).into(), Ty::Int))
                .collect(),
            result_ty: Ty::Int,
            requires: (self.requires.iter())
                .map(|(op, a, b)| (tcmp(*op, a.clone(), b.clone()), span()))
                .collect(),
            ensures: Vec::new(),
        }
    }

    /// The answer of the contract checker.
    fn answer(&self) -> Result<(), ContractFailure> {
        let end = PathCert::Leaf(LeafCert::Trivial);
        let root = (self.certs.iter().rev()).fold(end, |next, cert| PathCert::Range {
            cert: cert.clone(),
            next: Box::new(next),
        });
        let cert = ContractCert {
            domain: DOMAIN_V2,
            root,
        };
        check_contract_cert(
            &self.spec(),
            &self.term,
            &cert,
            &Data::new(),
            &FakeProgram::default(),
            &VerifiedContracts::new(),
            &lang(),
        )
    }

    fn prove(&self) -> Result<ContractCert, ContractFailure> {
        prove_contract(
            &self.spec(),
            &self.term,
            &Data::new(),
            &FakeProgram::default(),
            &VerifiedContracts::new(),
            &lang(),
        )
    }

    /// `self` with the certificates the prover finds.
    fn proved(mut self) -> Self {
        let mut next = &self.prove().expect("the body stays in range").root;
        while let PathCert::Range { cert, next: rest } = next {
            self.certs.push(cert.clone());
            next = rest;
        }
        self
    }

    /// The body where its contract assumes nothing, which the prover refuses,
    /// with other certificates.
    fn unguarded(self, name: &'static str, certs: Vec<RangeCert>) -> Self {
        let body = Body {
            name,
            requires: Vec::new(),
            certs,
            ..self
        };
        let refused = body.prove();
        assert!(
            matches!(refused, Err(ContractFailure::Overflow { .. })),
            "{name}: {refused:?}"
        );
        body
    }
}

fn body(
    name: &'static str,
    params: &'static [&'static str],
    requires: Vec<(IntCmpOp, Term, Term)>,
    term: Term,
    args: &[i128],
    [wrapped, exact]: [i128; 2],
) -> Body {
    Body {
        name,
        params,
        requires,
        term,
        certs: Vec::new(),
        args: args.to_vec(),
        wrapped,
        exact,
    }
}

fn bodies() -> Vec<Body> {
    let x = || tvar("x");
    let below_max = || vec![(IntCmpOp::Lt, x(), tint(INT_MAX))];
    let above_min = || vec![(IntCmpOp::Gt, x(), tint(INT_MIN))];
    let next = || tadd(x(), tint(1), span());
    let trivial = || RangeCert {
        lower: LeafCert::Trivial,
        upper: LeafCert::Trivial,
    };
    let consume = body(
        "consume",
        &["available", "used"],
        vec![
            (IntCmpOp::Le, tint(0), tvar("used")),
            (IntCmpOp::Le, tvar("used"), tvar("available")),
        ],
        tsub(tvar("available"), tvar("used"), span()),
        &[10, 3],
        [7, 7],
    );
    let successor =
        |args: i128, values| body("successor", &["x"], below_max(), next(), &[args], values);
    let negation = |args: i128, values| {
        body(
            "negation",
            &["x"],
            above_min(),
            tneg(x(), span()),
            &[args],
            values,
        )
    };
    let and_back = |args: i128, values| {
        let body_ = tsub(next(), tint(1), span());
        body(
            "there_and_back",
            &["x"],
            below_max(),
            body_,
            &[args],
            values,
        )
    };
    let successor_certs = successor(0, [1, 1]).proved().certs;
    let negation_certs = negation(0, [0, 0]).proved().certs;
    let back_certs = and_back(0, [0, 0]).proved().certs;
    let one_side = RangeCert {
        lower: successor_certs[0].lower.clone(),
        upper: successor_certs[0].lower.clone(),
    };
    vec![
        consume.proved(),
        successor(2_147_483_646, [2_147_483_647; 2]).proved(),
        body(
            "predecessor",
            &["x"],
            above_min(),
            tadd(x(), tint(-1), span()),
            &[-2_147_483_647],
            [-2_147_483_648; 2],
        )
        .proved(),
        negation(-2_147_483_647, [2_147_483_647; 2]).proved(),
        body(
            "literals",
            &[],
            Vec::new(),
            tadd(tint(2_147_483_646), tint(1), span()),
            &[],
            [2_147_483_647; 2],
        )
        .proved(),
        and_back(2_147_483_646, [2_147_483_646; 2]).proved(),
        // the last result is right at every `x`, the one before it is not
        and_back(2_147_483_647, [2_147_483_647; 2])
            .unguarded("missing_range_check", vec![back_certs[1].clone()]),
        and_back(2_147_483_647, [2_147_483_647; 2]).unguarded("guard_left_out", back_certs),
        successor(2_147_483_647, [-2_147_483_648, 2_147_483_648])
            .unguarded("no_range_check", Vec::new()),
        successor(2_147_483_647, [-2_147_483_648, 2_147_483_648])
            .unguarded("lower_bound_twice", vec![one_side]),
        negation(-2_147_483_648, [-2_147_483_648, 2_147_483_648])
            .unguarded("smallest_negated", negation_certs),
        body(
            "literals_past_the_largest",
            &[],
            Vec::new(),
            tadd(tint(INT_MAX), tint(1), span()),
            &[],
            [-2_147_483_648, 2_147_483_648],
        )
        .unguarded("literals_past_the_largest", vec![trivial()]),
        body(
            "literal_outside",
            &[],
            Vec::new(),
            tint(2_147_483_648),
            &[],
            [2_147_483_648; 2],
        ),
    ]
}

#[test]
fn the_arithmetic_certificates_replay_in_lean() {
    let mut out = lean::header();
    out.push_str(&lean::operations());
    for (expected, examples) in [(true, refuted()), (false, forgeries())] {
        for e in examples {
            assert_eq!(check(&e.facts, e.vars, &e.proof), expected, "{}", e.name);
            out.push_str(&lean::refutation(&e, expected));
        }
    }
    for e in limits() {
        let accepted = check(&e.facts, e.vars, &e.proof);
        assert_eq!(accepted, e.name.ends_with("_inside"), "{}", e.name);
        out.push_str(&lean::refutation(&e, accepted));
    }
    for b in bodies() {
        out.push_str(&lean::body(&b));
    }
    out.push_str("\nend Flick.Omega.Gen\n");

    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../formal/FormalCert/Gen/Omega.lean");
    if env::var_os("FLICK_FORMAL_PROOFS").is_some() {
        fs::write(&path, &out).expect("write the replay");
        return;
    }
    let kept = fs::read_to_string(&path).unwrap_or_default();
    assert!(
        kept == out,
        "{} is stale: run `just formal-proofs`",
        path.display()
    );
}
