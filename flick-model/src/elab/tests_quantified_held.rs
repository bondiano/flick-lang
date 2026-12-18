//! Quantified constraints a constructor holds and rank-2 premises in the
//! reference model, mirroring `flick-core`: held evidence is never merged
//! with other evidence, a rank-2 premise is solved by a dictionary lambda and
//! assumed as a quantified given, and both obey the structural checks.

use std::rc::Rc;

use super::tests::{add_instance, base_decls, data, dict, p, var};
use super::*;
use crate::check::Checker;
use crate::types::{Kind, Scheme, Stage, Type};

fn k_f() -> Kind {
    Kind::Arrow(Rc::new(Kind::Type), Rc::new(Kind::Type))
}

fn eq(t: Type) -> Constraint {
    Constraint::new(p("Eq"), vec![t])
}

/// `forall vars. premises => head` as a context constraint.
fn quant(vars: &[(&str, Kind)], premises: Vec<Constraint>, head: Constraint) -> QuantConstraint {
    let vars = vars
        .iter()
        .map(|(v, k)| (Name::from(*v), k.clone()))
        .collect();
    QuantConstraint::new(vars, premises, head)
}

/// `forall b. Eq b => Eq (f b)`.
fn lifts(f: &str) -> QuantConstraint {
    quant(
        &[("b", Kind::Type)],
        vec![eq(var("b"))],
        eq(Type::app(var(f), var("b"))),
    )
}

/// `forall f a. (forall b. Eq b => Eq (f b), Eq a) => Eq (t f a)`.
fn rank_two() -> QuantConstraint {
    quant(
        &[("f", k_f()), ("a", Kind::Type)],
        vec![Constraint::quantified_premise(&lifts("f")), eq(var("a"))],
        eq(Type::app(Type::app(var("t"), var("f")), var("a"))),
    )
}

/// Equality on `Int` and on `Box a`, and `Wrap f a` whose equality asks for
/// equality on `f`.
fn eq_decls() -> Decls {
    let mut d = base_decls();
    d.params.insert(p("Int"), vec![]);
    add_instance(&mut d, "inst_eq_int", &[], vec![], eq(data("Int", vec![])));
    add_instance(
        &mut d,
        "inst_eq_box",
        &[("a", Kind::Type)],
        vec![eq(var("a"))],
        eq(data("Box", vec![var("a")])),
    );
    d.params.insert(p("Wrap"), vec![k_f(), Kind::Type]);
    let wrap = data("Wrap", vec![var("f"), var("a")]);
    let body = Type::fun(
        lifts("f").to_dict_type(),
        Stage::Pure,
        Type::fun(
            eq(var("a")).to_dict_type(),
            Stage::Pure,
            eq(wrap).to_dict_type(),
        ),
    );
    let scheme = Scheme::new(
        vec![(Name::from("f"), k_f()), (Name::from("a"), Kind::Type)],
        body,
    );
    d.instances.insert(p("inst_eq_wrap"), scheme.clone());
    d.values.insert(p("inst_eq_wrap"), scheme);
    d
}

#[test]
fn a_rank_two_assumption_applies_to_a_premise_lambda() {
    let d = eq_decls();
    let given = ContextConstraint::Quant(rank_two());
    let query = eq(Type::app(
        Type::app(var("t"), data("Box", vec![])),
        data("Int", vec![]),
    ));
    let term = entail_context(
        &d,
        &[(Name::from("d"), given.clone())],
        &ContextConstraint::Atomic(query.clone()),
    )
    .expect("the assumption serves `Eq (t Box Int)`");
    // `d (λq. inst_eq_box q) inst_eq_int`: the premise is a dictionary lambda
    let Term::App(inner, int) = &term else {
        panic!("{term:?}")
    };
    assert!(
        matches!(&**int, Term::Global(g) if *g == p("inst_eq_int")),
        "{term:?}"
    );
    assert!(
        matches!(&**inner, Term::App(d, lam) if matches!(&**d, Term::Var(_)) && matches!(&**lam, Term::Lam(..))),
        "{term:?}"
    );
    let k_t = Kind::Arrow(Rc::new(k_f()), Rc::new(k_f()));
    let scheme = Scheme::new(
        vec![(Name::from("t"), k_t)],
        Type::fun(given.to_dict_type(), Stage::Pure, query.to_dict_type()),
    );
    Checker::new(&d)
        .check_top(&Term::lam("d", term), &scheme)
        .expect("the rank-2 evidence type-checks");
}

#[test]
fn a_rank_two_wanted_is_built_from_an_instance_with_a_quantified_context() {
    let d = eq_decls();
    let wanted = quant(
        &[("f", k_f()), ("a", Kind::Type)],
        vec![Constraint::quantified_premise(&lifts("f")), eq(var("a"))],
        eq(data("Wrap", vec![var("f"), var("a")])),
    );
    let term = entail_context(&d, &[], &ContextConstraint::Quant(wanted.clone()))
        .expect("the instance for `Wrap` builds the evidence");
    let scheme = Scheme::new(vec![], wanted.to_dict_type());
    Checker::new(&d)
        .check_top(&term, &scheme)
        .expect("the lambda over a quantified premise type-checks");
}

/// Equality on `f Int` from the matched value (held) and from `other`.
fn held_and(
    other: Option<(ContextConstraint, EvidenceTrust)>,
    query: Constraint,
) -> Result<Term, ElabError> {
    let d = eq_decls();
    let lift = |f: &str| {
        ContextConstraint::Quant(quant(
            &[("a", Kind::Type)],
            vec![eq(var("a"))],
            eq(Type::app(var(f), var("a"))),
        ))
    };
    let mut givens = vec![(Name::from("held"), lift("f"), EvidenceTrust::Explicit)];
    if let Some((c, trust)) = other {
        givens.push((Name::from("other"), c, trust));
    }
    entail_context_with_trust(&d, &givens, &ContextConstraint::Atomic(query))
}

#[test]
fn held_evidence_alone_serves_and_is_never_merged() {
    let at_int = eq(Type::app(var("f"), data("Int", vec![])));
    held_and(None, at_int.clone()).expect("held evidence alone serves");
    let same = ContextConstraint::Quant(quant(
        &[("a", Kind::Type)],
        vec![eq(var("a"))],
        eq(Type::app(var("f"), var("a"))),
    ));
    assert!(matches!(
        held_and(Some((same, EvidenceTrust::Coherent)), at_int),
        Err(ElabError::Ambiguous(..))
    ));
}

#[test]
fn held_evidence_overlapping_an_instance_is_ambiguous() {
    let d = eq_decls();
    let held = ContextConstraint::Quant(quant(
        &[("a", Kind::Type)],
        vec![eq(var("a"))],
        eq(data("Box", vec![var("a")])),
    ));
    let query = ContextConstraint::Atomic(eq(data("Box", vec![data("Int", vec![])])));
    assert!(matches!(
        entail_context_with_trust(
            &d,
            &[(Name::from("held"), held, EvidenceTrust::Explicit)],
            &query
        ),
        Err(ElabError::Ambiguous(..))
    ));
}

fn errors(d: &Decls) -> Vec<QuantCoherenceError> {
    check_quant_coherence(d).err().unwrap_or_default()
}

/// A constructor `K : held -> T f` of a type `T (f : Type -> Type)`.
fn holding(held: Type) -> Decls {
    let mut d = eq_decls();
    d.params.insert(p("T"), vec![k_f()]);
    let body = Type::fun(held, Stage::Pure, data("T", vec![var("f")]));
    d.constructors
        .insert(p("K"), Scheme::new(vec![(Name::from("f"), k_f())], body));
    d
}

#[test]
fn held_quantified_constraints_obey_the_superclass_checks() {
    let held = |premises, head| quant(&[("a", Kind::Type)], premises, head).to_dict_type();
    assert_eq!(
        errors(&holding(held(
            vec![eq(var("a"))],
            eq(Type::app(var("f"), var("a")))
        ))),
        []
    );
    let larger = held(
        vec![eq(data("Box", vec![var("a")]))],
        eq(Type::app(var("f"), var("a"))),
    );
    assert!(matches!(
        &errors(&holding(larger))[..],
        [QuantCoherenceError::HeldPatersonViolation { slot: 0, .. }]
    ));
    let nested = Type::Forall(Rc::new(Scheme::new(
        vec![(Name::from("a"), Kind::Type)],
        Type::fun(
            dict("Eq", vec![var("a")]),
            Stage::Pure,
            lifts("f").to_dict_type(),
        ),
    )));
    assert!(matches!(
        &errors(&holding(nested))[..],
        [QuantCoherenceError::NestedQuantifiedHeld { slot: 0, .. }]
    ));
}

#[test]
fn premises_stop_at_rank_two() {
    assert_eq!(errors(&holding(rank_two().to_dict_type())), []);
    let rank_three = quant(
        &[("f", k_f()), ("a", Kind::Type)],
        vec![Constraint::quantified_premise(&quant(
            &[("b", Kind::Type)],
            vec![Constraint::quantified_premise(&lifts("f"))],
            eq(Type::app(var("f"), var("b"))),
        ))],
        eq(Type::app(Type::app(var("t"), var("f")), var("a"))),
    );
    let mut d = eq_decls();
    let body = Type::fun(rank_three.to_dict_type(), Stage::Pure, data("Int", vec![]));
    d.values.insert(p("too_deep"), Scheme::new(vec![], body));
    assert!(matches!(
        &errors(&d)[..],
        [QuantCoherenceError::PremiseBeyondRankTwo { slot: 0, .. }]
    ));
}

#[test]
fn a_rank_two_premise_counts_repeated_variables_in_its_head_only() {
    // `forall a. (forall b. Eq (f b) => Eq (g (f b))) => Eq (t g f a)`:
    // `f` occurs twice in the premise, once in its assumed premise
    let f_b = || Type::app(var("f"), var("b"));
    let rule = quant(
        &[("a", Kind::Type)],
        vec![Constraint::quantified_premise(&quant(
            &[("b", Kind::Type)],
            vec![eq(f_b())],
            eq(Type::app(var("g"), f_b())),
        ))],
        eq(Type::app(
            Type::app(Type::app(var("t"), var("g")), var("f")),
            var("a"),
        )),
    );
    assert_eq!(errors(&holding(rule.to_dict_type())), []);
}
