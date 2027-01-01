//! What is refused although each step alone looks right, and the limits.

use std::rc::Rc;

use flick_ir::Lit;

use super::{WORK, asked, chained, graph, itself, lam, node, replayed, replayed_within};
use crate::logic::rewrite::PURE_VALUE;
use crate::logic::rewrite::proof::{
    Graph, MAX_DEPTH, MAX_LOCALS, MAX_NODES, Malformed, Node, PROOF_LIMITS, Proof, Rejected, Scope,
    Step,
};
use crate::logic::rewrite::tests::{app, choice, data, def, equation, truth, var};
use crate::logic::{Ctor, DataDecl, Equation, Goal, Literal, Pat, Statement, Term, Ty};

fn fun(a: Ty, b: Ty) -> Ty {
    Ty::Fun(Box::new(a), Box::new(b))
}

fn int(n: i32) -> Term {
    Term::Lit(Literal(Lit::Int(n)))
}

/// The kernel takes the type of an equation as it is given: it accepts both.
#[test]
fn a_type_that_is_not_that_of_the_terms_proves_nothing() {
    let constant = || lam("z", truth());
    let functions = Equation {
        ty: fun(Ty::Bool, Ty::Int),
        left: constant(),
        right: constant(),
    };
    let graph = graph(Vec::new(), vec![node(0, functions, Step::Compute)]);
    let found = replayed(&graph, &asked(&graph));
    assert!(
        matches!(found, Err(Rejected::Step { node: 0, .. })),
        "{found:?}"
    );

    let mut open = chained();
    open.nodes[1].equation.ty = Ty::Rigid("?7".into());
    assert!(open.encode().is_err());
    open.nodes[1].equation.ty = Ty::Int;
    assert!(matches!(
        replayed(&open, &asked(&open)),
        Err(Rejected::Step { node: 1, .. })
    ));
}

/// `match c with | Red -> 1 | Dyed n -> n` is itself by the cases of `c`, when
/// these are the constructors that `Color` has.
#[test]
fn a_case_opens_the_fields_its_constructor_has() {
    let color = || Ty::Data {
        module: "M".into(),
        name: "Color".into(),
        args: Vec::new(),
    };
    let form = |name: &str, fields: &[&str]| {
        let constructor = Ctor {
            module: "M".into(),
            ty: "Color".into(),
            name: name.into(),
            arity: fields.len(),
        };
        let fields = fields.iter().map(|x| Pat::Bind((*x).into())).collect();
        Pat::Con(Rc::new(constructor), fields)
    };
    let mut data = data();
    data.insert(
        ("M".into(), "Color".into()),
        DataDecl {
            params: Vec::new(),
            constructors: vec![("Red".into(), vec![]), ("Dyed".into(), vec![Ty::Int])],
            recursive: false,
        },
    );
    let built = |forms: [Pat; 2]| {
        let case = |case: &Pat| Scope::Case {
            outer: 0,
            local: "c".into(),
            case: case.clone(),
        };
        let shade = || {
            let arms = vec![(form("Red", &[]), int(1)), (form("Dyed", &["n"]), var("n"))];
            choice(var("c"), arms)
        };
        let about = |left, right| Equation {
            ty: Ty::Int,
            left,
            right,
        };
        let again = |scope, step| {
            let right = app(lam("m", var("m")), shade());
            node(scope, about(shade(), right), step)
        };
        let mut graph = graph(
            forms.iter().map(case).collect(),
            vec![
                again(1, Step::Compute),
                again(2, Step::Compute),
                again(0, Step::Cases(vec![0, 1])),
            ],
        );
        graph.scopes[0] = Scope::Given {
            locals: vec![("c".into(), color())],
            facts: Vec::new(),
        };
        graph
    };
    let found = |graph: &Graph| {
        let bytes = graph.encode().expect("well formed");
        let proof = Proof::decode(&bytes).expect("its one form");
        replayed_within(&proof, &asked(graph), &data, WORK)
    };
    let own = [form("Red", &[]), form("Dyed", &["n"])];
    assert_eq!(found(&built(own)), Ok(()));
    // a field that the constructor does not have, and a form of another name
    let more = [form("Red", &["n"]), form("Dyed", &["n"])];
    assert_eq!(found(&built(more)), Err(Rejected::Scope(1)));
    let other = [form("Red", &[]), form("Blue", &["n"])];
    assert_eq!(found(&built(other)), Err(Rejected::Scope(2)));
}

#[test]
fn a_proof_past_a_limit_is_refused_before_it_is_built() {
    let flips = |n: usize| {
        let step = |at| match at {
            0 => Step::Compute,
            _ => Step::Flip(at - 1),
        };
        let nodes = (0..n).map(|at| node(0, equation(truth(), truth()), step(at)));
        graph(Vec::new(), nodes.collect()).encode().err()
    };
    assert_eq!(flips(2), None);
    let deep = Some(Malformed::Limit("steps that follow from each other"));
    assert_eq!(flips(MAX_DEPTH + 1), deep);
    assert_eq!(flips(MAX_NODES + 1), Some(Malformed::Limit("steps")));

    let mut wide = chained();
    wide.scopes[0] = Scope::Given {
        locals: vec![("v".into(), Ty::Bool); MAX_LOCALS + 1],
        facts: Vec::new(),
    };
    assert_eq!(wide.encode().err(), Some(Malformed::Limit("locals")));

    // two terms of the table in each of many steps
    let large = || (0..100).fold(var("v"), |t, _| app(def("same"), t));
    let mut many: Vec<_> = (1..1000)
        .map(|version| Node {
            profile: (PURE_VALUE.name.into(), version),
            ..node(0, equation(large(), large()), Step::Compute)
        })
        .collect();
    let mut all = itself(var("v"));
    if let Step::Apply(rule) = &mut all {
        rule.premises = (0..many.len()).collect();
    }
    many.push(node(0, equation(large(), large()), all));
    assert_eq!(
        graph(Vec::new(), many).encode().err(),
        Some(Malformed::Limit("copies of its terms"))
    );

    let nested = (0..PROOF_LIMITS.max_depth).fold(var("v"), |t, _| app(def("same"), t));
    let nested = graph(
        Vec::new(),
        vec![node(0, equation(nested.clone(), nested), Step::Compute)],
    );
    assert!(matches!(nested.encode(), Err(Malformed::Frame(_))));
}

/// Work that ran out says nothing about the proof.
#[test]
fn a_proof_that_takes_too_long_is_neither_right_nor_wrong() {
    let graph = chained();
    let proof = Proof::decode(&graph.encode().expect("well formed")).expect("its one form");
    let within = |steps| replayed_within(&proof, &asked(&graph), &data(), steps);
    let enough = (0..WORK).find(|steps| within(*steps).is_ok());
    let enough = enough.expect("it ends");
    for steps in 0..enough {
        assert_eq!(within(steps), Err(Rejected::Exhausted), "{steps}");
    }
}

#[test]
fn a_proof_of_another_question_is_no_answer() {
    let graph = chained();
    let asked = asked(&graph);
    let differs = |statement: &Statement| replayed(&graph, statement).err();
    assert_eq!(differs(&asked), None);
    let question = |what| Some(Rejected::Question(what));
    let mut other = asked.clone();
    other.goal = Goal::Equal(equation(app(def("same"), var("v")), var("v")));
    assert_eq!(differs(&other), question("the equation"));
    let mut other = asked.clone();
    other.premises.clear();
    assert_eq!(differs(&other), question("the facts"));
    let mut other = asked.clone();
    other.params.push(("w".into(), Ty::Bool));
    assert_eq!(differs(&other), question("the locals"));
    // a local has the name it has in the program
    let mut other = asked;
    other.params[0].0 = "w".into();
    other.premises[0].1.left = var("w");
    other.goal = Goal::Equal(equation(
        app(def("same"), app(def("twin"), var("w"))),
        var("w"),
    ));
    assert_eq!(differs(&other), None);
}
