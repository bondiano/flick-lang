//! Proofs written by hand about the functions of `rewrite::tests`, and every
//! small damage to them.

use std::rc::Rc;

use flick_ir::Lit;

use super::{
    Application, Graph, Malformed, Node, PROOF_DOMAIN, PROOF_LIMITS, PROOF_SCHEMA, Proof, Question,
    Rejected, Scope, Step,
};
use crate::ir::identity::{ActionKey, CborValue, decode_frame, encode_frame};
use crate::logic::contract::tests::lang;
use crate::logic::rewrite::tests::{
    app, bool_pat, choice, data, def, equation, law, module, span, truth, var,
};
use crate::logic::rewrite::{PURE_VALUE, Runs};
use crate::logic::term::tuple;
use crate::logic::{Data, Equation, Goal, Lemma, Literal, Pat, Statement, TUPLES, Term, Ty};

mod refused;

const WORK: u64 = 1_000_000;

fn claim() -> ActionKey {
    ActionKey::from_payload(b"may this stand there")
}

fn fun(a: Ty, b: Ty) -> Ty {
    Ty::Fun(Box::new(a), Box::new(b))
}

fn lam(x: &str, body: Term) -> Term {
    Term::Lam(x.into(), Rc::new(body))
}

/// `match t with | true -> false | false -> true`
fn not(t: Term) -> Term {
    let lie = Term::Lit(Literal(Lit::Bool(false)));
    choice(t, vec![(bool_pat(true), lie), (bool_pat(false), truth())])
}

fn node(scope: usize, equation: Equation, step: Step) -> Node {
    Node {
        scope,
        profile: (PURE_VALUE.name.into(), PURE_VALUE.version),
        equation,
        step,
    }
}

/// `v : Bool` and the fact that it is `true`.
fn given() -> Scope {
    Scope::Given {
        locals: vec![("v".into(), Ty::Bool)],
        facts: vec![("v_is_true".into(), equation(var("v"), truth()))],
    }
}

fn graph(scopes: Vec<Scope>, nodes: Vec<Node>) -> Graph {
    Graph {
        claim: claim(),
        registry: 3,
        scopes: [given()].into_iter().chain(scopes).collect(),
        nodes,
    }
}

/// `law` applied to `value`: `same value = value`.
fn itself(value: Term) -> Step {
    Step::Apply(Application {
        rule: "RW-T01".into(),
        version: 1,
        types: Vec::new(),
        values: vec![("x".into(), value)],
        premises: Vec::new(),
    })
}

/// `same a = b`, for `a : t` and `b : t` with `h : a = b`.
fn moved() -> Lemma {
    let t = || Ty::Rigid("t".into());
    let about = |left, right| Equation {
        ty: t(),
        left,
        right,
    };
    Lemma {
        statement: Statement {
            name: "same_moves".into(),
            span: span(),
            params: vec![("a".into(), t()), ("b".into(), t())],
            premises: vec![("h".into(), about(var("a"), var("b")))],
            goal: Goal::Equal(about(app(def("same"), var("a")), var("b"))),
        },
        order: vec![("a".into(), false), ("b".into(), false), ("h".into(), true)],
        own: false,
    }
}

/// `same (twin v) = v`: a rule, a computation, and both in a row.
fn chained() -> Graph {
    let (same, twin) = (|t| app(def("same"), t), || app(def("twin"), var("v")));
    graph(
        Vec::new(),
        vec![
            node(0, equation(same(twin()), twin()), itself(twin())),
            node(0, equation(twin(), var("v")), Step::Compute),
            node(0, equation(same(twin()), var("v")), Step::Chain([0, 1])),
        ],
    )
}

/// `same (not v) = not true`: the fact, in a context, as a premise of a rule.
fn assumed() -> Graph {
    let rule = Application {
        rule: "RW-T02".into(),
        version: 1,
        types: vec![("t".into(), Ty::Bool)],
        values: vec![("a".into(), not(var("v"))), ("b".into(), not(truth()))],
        premises: vec![1],
    };
    let under = Step::Under("x".into(), not(var("x")), 0);
    graph(
        Vec::new(),
        vec![
            node(
                0,
                equation(var("v"), truth()),
                Step::Given("v_is_true".into()),
            ),
            node(0, equation(not(var("v")), not(truth())), under),
            node(
                0,
                equation(app(def("same"), not(var("v"))), not(truth())),
                Step::Apply(rule),
            ),
        ],
    )
}

/// `v = not (not v)`, by the cases of `v`.
fn split() -> Graph {
    let case = |value| Scope::Case {
        outer: 0,
        local: "v".into(),
        case: bool_pat(value),
    };
    let twice = || equation(not(not(var("v"))), var("v"));
    graph(
        vec![case(true), case(false)],
        vec![
            node(1, twice(), Step::Compute),
            node(2, twice(), Step::Compute),
            node(0, twice(), Step::Cases(vec![0, 1])),
            node(0, equation(var("v"), not(not(var("v")))), Step::Flip(2)),
        ],
    )
}

/// `same = (fun y -> y)`, at each argument.
fn pointwise() -> Graph {
    let scope = Scope::Local {
        outer: 0,
        name: "y".into(),
        ty: Ty::Bool,
    };
    let functions = Equation {
        ty: fun(Ty::Bool, Ty::Bool),
        left: def("same"),
        right: lam("z", var("z")),
    };
    graph(
        vec![scope],
        vec![
            node(
                1,
                equation(app(def("same"), var("y")), var("y")),
                itself(var("y")),
            ),
            node(0, functions, Step::Pointwise(0)),
        ],
    )
}

fn samples() -> [Graph; 4] {
    [chained(), assumed(), split(), pointwise()]
}

/// What the last step of `graph` says, asked about the same place.
fn asked(graph: &Graph) -> Statement {
    let Scope::Given { locals, facts } = &graph.scopes[0] else {
        panic!("the first scope is given");
    };
    Statement {
        name: "asked".into(),
        span: span(),
        params: locals.clone(),
        premises: facts.clone(),
        goal: Goal::Equal(graph.nodes.last().expect("a step").equation.clone()),
    }
}

fn replayed_within(
    proof: &Proof,
    statement: &Statement,
    data: &Data,
    steps: u64,
) -> Result<(), Rejected> {
    let (itself, moved) = (law(Runs::Every).lemma, moved());
    let rules = |name: &str, version: u32| match (name, version) {
        ("RW-T01", 1) => Some(&itself),
        ("RW-T02", 1) => Some(&moved),
        _ => None,
    };
    let question = Question {
        claim: claim(),
        registry: 3,
        profile: &PURE_VALUE,
        statement,
        data,
    };
    (proof.replay(&question, (&module(), &lang()), &rules, steps)).map(|_| ())
}

fn replayed(graph: &Graph, statement: &Statement) -> Result<(), Rejected> {
    let bytes = graph.encode().expect("well formed");
    let proof = Proof::decode(&bytes).expect("its one form");
    replayed_within(&proof, statement, &data(), WORK)
}

#[test]
fn a_proof_reads_back_in_its_one_form_and_is_checked_again() {
    for graph in samples() {
        let bytes = graph.encode().expect("well formed");
        let proof = Proof::decode(&bytes).expect("its one form");
        assert_eq!(proof.graph().encode().as_ref(), Ok(&bytes));
        let found = replayed_within(&proof, &asked(&graph), &data(), WORK);
        assert_eq!(found, Ok(()), "{graph:?}");
    }
}

/// What a proposer is free to choose leaves no trace.
#[test]
fn names_order_copies_and_unused_steps_do_not_change_the_address() {
    let hash = |graph: &Graph| {
        let bytes = graph.encode().expect("well formed");
        Proof::decode(&bytes).expect("its one form").hash()
    };
    let first = chained();
    let mut other = first.clone();
    other.nodes.swap(0, 1);
    other.nodes[2].step = Step::Chain([1, 0]);
    assert_eq!(hash(&other), hash(&first));

    let twin = || app(def("twin"), var("v"));
    other = first.clone();
    other.nodes.insert(2, first.nodes[0].clone());
    other
        .nodes
        .insert(3, node(0, equation(twin(), twin()), Step::Compute));
    other.nodes[4].step = Step::Chain([2, 1]);
    assert_eq!(hash(&other), hash(&first));

    let renamed = |name: &str| {
        let mut graph = pointwise();
        graph.scopes[1] = Scope::Local {
            outer: 0,
            name: name.into(),
            ty: Ty::Bool,
        };
        graph.nodes[0] = node(
            1,
            equation(app(def("same"), var(name)), var(name)),
            itself(var(name)),
        );
        graph.nodes[1].equation.right = lam(name, var(name));
        graph
    };
    assert_eq!(hash(&renamed("other")), hash(&pointwise()));
    // the inner `v` is the one in force, as it is in a program
    assert_eq!(hash(&renamed("v")), hash(&pointwise()));

    let mut turned = split();
    turned.scopes.swap(1, 2);
    assert_eq!(hash(&turned), hash(&split()));
    turned.nodes[2].step = Step::Cases(vec![1, 0]);
    assert_eq!(hash(&turned), hash(&split()));
    assert_ne!(hash(&split()), hash(&pointwise()));
}

/// Every value that differs from `value` in one place.
fn damaged(value: &CborValue) -> Vec<CborValue> {
    match value {
        CborValue::Unsigned(n) => [n.checked_add(1), n.checked_sub(1)]
            .into_iter()
            .flatten()
            .map(CborValue::Unsigned)
            .collect(),
        CborValue::Bool(b) => vec![CborValue::Bool(!b)],
        CborValue::Text(text) => vec![format!("{text}x").into(), CborValue::Text(String::new())],
        CborValue::Bytes(bytes) => (0..bytes.len())
            .map(|at| {
                let mut bytes = bytes.clone();
                bytes[at] ^= 1;
                CborValue::Bytes(bytes)
            })
            .collect(),
        CborValue::Array(rows) => {
            let mut out = Vec::new();
            for (at, row) in rows.iter().enumerate() {
                let with = |row| {
                    let mut rows = rows.clone();
                    rows[at] = row;
                    CborValue::Array(rows)
                };
                out.extend(damaged(row).into_iter().map(with));
                let mut rows = rows.clone();
                let row = rows.remove(at);
                out.push(CborValue::Array(rows.clone()));
                rows.insert(at, row.clone());
                rows.insert(at, row);
                out.push(CborValue::Array(rows.clone()));
                rows.remove(at);
                if at + 1 < rows.len() && rows[at] != rows[at + 1] {
                    rows.swap(at, at + 1);
                    out.push(CborValue::Array(rows));
                }
            }
            out
        }
        _ => Vec::new(),
    }
}

#[test]
fn a_proof_with_any_one_part_changed_is_refused() {
    let (mut unread, mut wrong) = (0, 0);
    for graph in samples() {
        let (bytes, statement) = (graph.encode().expect("well formed"), asked(&graph));
        let frame = decode_frame(&bytes, PROOF_DOMAIN, PROOF_SCHEMA, PROOF_LIMITS);
        for payload in damaged(&frame.expect("a frame").payload) {
            let bytes = encode_frame(PROOF_DOMAIN, PROOF_SCHEMA, &payload).expect("a frame");
            match Proof::decode(&bytes) {
                Err(_) => unread += 1,
                Ok(proof) => {
                    let found = replayed_within(&proof, &statement, &data(), WORK);
                    assert!(found.is_err(), "{:?}", proof.graph());
                    wrong += 1;
                }
            }
        }
    }
    assert!(unread > 100 && wrong > 100, "{unread} {wrong}");
}

#[test]
fn a_step_that_follows_from_itself_or_from_nothing_is_no_proof() {
    let follows = |step: Step| {
        let mut graph = chained();
        graph.nodes[1].step = step;
        graph.encode().err()
    };
    let before = Some(Malformed::Invalid("a step uses one that is not before it"));
    assert_eq!(follows(Step::Flip(1)), before);
    assert_eq!(follows(Step::Flip(2)), before);
    assert_eq!(follows(Step::Flip(9)), before);
    assert_eq!(follows(Step::Compute), None);

    let mut graph = split();
    graph.scopes[1] = Scope::Local {
        outer: 1,
        name: "y".into(),
        ty: Ty::Bool,
    };
    assert!(graph.encode().is_err());
    graph.nodes.clear();
    assert!(graph.encode().is_err());

    let bytes = chained().encode().expect("well formed");
    let frame = decode_frame(&bytes, PROOF_DOMAIN, PROOF_SCHEMA, PROOF_LIMITS).expect("a frame");
    let later = encode_frame(PROOF_DOMAIN, PROOF_SCHEMA + 1, &frame.payload).expect("a frame");
    assert!(matches!(Proof::decode(&later), Err(Malformed::Frame(_))));
    let other = encode_frame("flick:rewrite-claim:v1", PROOF_SCHEMA, &frame.payload);
    assert!(matches!(
        Proof::decode(&other.expect("a frame")),
        Err(Malformed::Frame(_))
    ));
    assert!(Proof::decode(&bytes[..bytes.len() - 1]).is_err());
}

/// What holds for one form of a local is not known outside.
#[test]
fn a_step_is_used_only_where_it_holds() {
    let outside = Some(Malformed::Invalid(
        "a step uses one outside the scope where it holds",
    ));
    let mut graph = split();
    graph.nodes[2].step = Step::Flip(0);
    assert_eq!(graph.encode().err(), outside);

    // `v = true` where `v` is `true`, and then everywhere
    let mut graph = split();
    graph.nodes[0].equation = equation(var("v"), truth());
    graph.nodes.truncate(1);
    graph
        .nodes
        .push(node(0, equation(var("v"), truth()), Step::Cases(vec![0])));
    let found = replayed(&graph, &asked(&graph));
    let Err(Rejected::Step { node: 1, why }) = found else {
        panic!("{found:?}");
    };
    assert!(format!("{why:?}").contains("misses"), "{why:?}");

    let mut graph = split();
    graph.scopes.push(Scope::Case {
        outer: 1,
        local: "v".into(),
        case: bool_pat(false),
    });
    assert_eq!(
        graph.encode().err(),
        Some(Malformed::Invalid("a local has two forms in one scope"))
    );
}

/// `match p with (x, y) -> (x, y)` is `p`, by the only case that a pair has.
#[test]
fn a_split_of_a_pair_has_one_case_with_all_its_elements() {
    let pair = Ty::Data {
        module: TUPLES.into(),
        name: "Tuple".into(),
        args: vec![Ty::Bool, Ty::Bool],
    };
    let of = |names: &[&str]| {
        let fields = names.iter().map(|&name| Pat::Bind(name.into()));
        Pat::Con(tuple(names.len()), fields.collect())
    };
    let built = [var("x"), var("y")]
        .into_iter()
        .fold(Term::Con(tuple(2)), app);
    let same = Equation {
        ty: pair.clone(),
        left: choice(var("p"), vec![(of(&["x", "y"]), built)]),
        right: var("p"),
    };
    let by_case = |case: Pat| Graph {
        claim: claim(),
        registry: 3,
        scopes: vec![
            Scope::Given {
                locals: vec![("p".into(), pair.clone())],
                facts: Vec::new(),
            },
            Scope::Case {
                outer: 0,
                local: "p".into(),
                case,
            },
        ],
        nodes: vec![
            node(1, same.clone(), Step::Compute),
            node(0, same.clone(), Step::Cases(vec![0])),
        ],
    };
    let split = by_case(of(&["a", "b"]));
    assert_eq!(replayed(&split, &asked(&split)), Ok(()));
    for elements in [&["a"][..], &["a", "b", "c"]] {
        let wrong = by_case(of(elements));
        let found = replayed(&wrong, &asked(&wrong));
        assert_eq!(found, Err(Rejected::Scope(1)));
    }
}
