//! The rules are theorems, and the registry and the checker know the same ones.

use std::rc::Rc;

use flick_ir::Lit;

use super::{module, span};
use crate::logic::rewrite::Rules;
use crate::logic::rewrite::registry::{Mode, REGISTRY};
use crate::logic::{Cert, Data, DataDecl, Goal, Literal, Pat, Rule, Statement, Term, Ty, prove};

/// `t` with `f` for the definitions in it.
fn open(t: &Term) -> Term {
    match t {
        Term::Def(_) => Term::Var("of".into()),
        Term::App(f, a) => Term::App(Rc::new(open(f)), Rc::new(open(a))),
        t => t.clone(),
    }
}

/// A rule about a function of the standard library holds for every function that
/// is defined like it, so the proof needs no library.
fn opened(statement: &Statement) -> Statement {
    let mut statement = statement.clone();
    let Goal::Equal(goal) = &mut statement.goal else {
        panic!("{}: no equation", statement.name);
    };
    goal.left = open(&goal.left);
    for (_, fact) in &mut statement.premises {
        if let Term::Def(_) = fact.left {
            fact.left = open(&fact.left);
            statement.params.push(("of".into(), fact.ty.clone()));
        }
    }
    statement
}

#[test]
fn the_kernel_proves_every_rule() {
    let rules = Rules::new(span());
    let by = |kind| Cert { kind, span: span() };
    let option = DataDecl {
        params: vec!["a".into()],
        constructors: vec![
            ("None".into(), Vec::new()),
            ("Some".into(), vec![Ty::Rigid("a".into())]),
        ],
        recursive: false,
    };
    let mut data = Data::new();
    data.insert(("Prelude".into(), "Option".into()), option);
    for variant in rules.variants() {
        let name = variant.name;
        let permit = REGISTRY.permit(name, variant.version, Mode::Local);
        let theorem = rules.theorem(&permit.expect("admitted"));
        let statement = opened(&theorem.expect("a theorem").lemma.statement);
        let Goal::Equal(goal) = &statement.goal else {
            panic!("{name}: no equation");
        };
        // both sides compute to the same, once a function is what it is defined
        // as, and a condition that is not known is one of two
        let of_bool = statement.params.iter().any(|(x, _)| &**x == "p");
        let proof = match &statement.premises[..] {
            [] if of_bool => {
                let case = |p| (Pat::Lit(Literal(Lit::Bool(p))), by(Rule::Refl));
                by(Rule::Case("p".into(), vec![case(true), case(false)]))
            }
            [] => by(Rule::Refl),
            [(body, fact)] => {
                let Term::Var(function) = &fact.left else {
                    panic!("{name}: the premise is about no function");
                };
                by(Rule::Cong(
                    function.clone(),
                    goal.left.clone(),
                    Box::new(by(Rule::Fact(body.clone()))),
                ))
            }
            _ => panic!("{name}: more than one premise"),
        };
        let found = prove(&statement, &proof, &data, &module(), &[]);
        assert_eq!(found, Ok(()), "{name}");
    }
    let admitted = usize::try_from(REGISTRY.version()).expect("a length");
    // the kernel has no arithmetic, so the one rule about it has no theorem
    assert_eq!(rules.variants().count() + 1, admitted);
}
