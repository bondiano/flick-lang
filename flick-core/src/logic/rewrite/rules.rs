//! The rules of the catalog that this compiler has a theorem for.
//!
//! [`REGISTRY`](super::registry::REGISTRY) says which of them a proof may apply,
//! and `docs/formal/rewrite-catalog.md` what each one is for.

use std::rc::Rc;

pub use data::DATA;

use super::PURE_VALUE;
use super::premise::{Premise, Theorem};
use super::registry::{Permit, Variant};
use crate::logic::{Equation, Goal, Lemma, Statement, Term, Ty};
use crate::source::Span;

mod data;

/// A rule in version 1 that keeps the value.
const fn value(name: &'static str) -> Variant {
    Variant {
        name,
        version: 1,
        profile: &PURE_VALUE,
    }
}

pub const CALL_OF_VALUE: Variant = value("RW-B01/value");
pub const CALL_AS_LET: Variant = value("RW-B02/let");
pub const LET_OF_VALUE: Variant = value("RW-B03/value");
pub const LET_OF_LOCAL: Variant = value("RW-B04/local");
pub const LET_UNUSED: Variant = value("RW-B05/unused");
pub const LET_IN_LET: Variant = value("RW-B06/nested");
/// The call of a definition with one argument, with two and with three.
pub const DEFINITION: [Variant; 3] = [
    value("RW-B07/one"),
    value("RW-B07/two"),
    value("RW-B07/three"),
];

/// The theorems of the rules, each as a statement of the kernel.
#[derive(Debug, Clone)]
pub struct Rules(Vec<Rule>);

#[derive(Debug, Clone)]
struct Rule {
    variant: Variant,
    lemma: Lemma,
    premises: Vec<Premise>,
}

impl Rules {
    /// `span` is where a message about a theorem points.
    pub fn new(span: Span) -> Self {
        let bindings = [
            // (fun x -> f x) v = f v
            (
                CALL_OF_VALUE,
                vec![Premise::Value("v")],
                [app(lam("x", call("f", "x")), var("v")), call("f", "v")],
            ),
            // (fun x -> f x) v = let x = v in f x
            (
                CALL_AS_LET,
                Vec::new(),
                [
                    app(lam("x", call("f", "x")), var("v")),
                    bind("x", var("v"), call("f", "x")),
                ],
            ),
            // let x = v in f x = f v
            (
                LET_OF_VALUE,
                vec![Premise::Value("v")],
                [bind("x", var("v"), call("f", "x")), call("f", "v")],
            ),
            (
                LET_OF_LOCAL,
                vec![Premise::Local("v")],
                [bind("x", var("v"), call("f", "x")), call("f", "v")],
            ),
        ];
        let f = || function(&["a"], "b");
        let mut rules: Vec<_> = (bindings.into_iter())
            .map(|(variant, premises, sides)| {
                let params = vec![("f", f()), ("v", rigid("a"))];
                rule(
                    (variant, span),
                    params,
                    Vec::new(),
                    premises,
                    (rigid("b"), sides),
                )
            })
            .collect();
        // let x = v in e = e
        rules.push(rule(
            (LET_UNUSED, span),
            vec![("e", rigid("b")), ("v", rigid("a"))],
            Vec::new(),
            vec![Premise::Total("v")],
            (rigid("b"), [bind("x", var("v"), var("e")), var("e")]),
        ));
        // let x = (let y = v in g y) in f x = let y = v in let x = g y in f x
        rules.push(rule(
            (LET_IN_LET, span),
            vec![("f", f()), ("g", function(&["c"], "a")), ("v", rigid("c"))],
            Vec::new(),
            Vec::new(),
            (
                rigid("b"),
                [
                    bind("x", bind("y", var("v"), call("g", "y")), call("f", "x")),
                    bind("y", var("v"), bind("x", call("g", "y"), call("f", "x"))),
                ],
            ),
        ));
        rules.extend(
            (1..)
                .zip(DEFINITION)
                .map(|(n, variant)| definition((variant, span), n)),
        );
        rules.extend(data::rules(span));
        Self(rules)
    }

    /// One rule that a test needs.
    #[cfg(all(test, feature = "native-project"))]
    pub(crate) fn of(variant: Variant, lemma: Lemma, premises: &[Premise]) -> Self {
        Self(vec![Rule {
            variant,
            lemma,
            premises: premises.to_vec(),
        }])
    }

    /// The rules as a writer has them that does not know their premises.
    #[cfg(all(test, feature = "native-project"))]
    pub(crate) fn careless(mut self) -> Self {
        self.0.iter_mut().for_each(|rule| rule.premises.clear());
        self
    }

    pub fn variants(&self) -> impl Iterator<Item = Variant> + '_ {
        self.0.iter().map(|rule| rule.variant)
    }

    pub fn theorem(&self, permit: &Permit) -> Option<Theorem<'_>> {
        let found = (self.0.iter()).find(|rule| rule.variant == permit.variant())?;
        Some(Theorem {
            lemma: &found.lemma,
            premises: &found.premises,
        })
    }
}

/// `f v1 .. vn` is `let x1 = v1 in .. let xn = vn in g x1 .. xn`, where `g` is
/// what `f` is defined as.
fn definition(rule_of: (Variant, Span), arity: usize) -> Rule {
    const TYPES: [&str; 3] = ["a", "c", "d"];
    const VALUES: [&str; 3] = ["v1", "v2", "v3"];
    const LOCALS: [&str; 3] = ["x1", "x2", "x3"];
    let ty = || function(&TYPES[..arity], "b");
    let calls = |f: &str, of: &[&str]| of.iter().fold(var(f), |f, x| app(f, var(x)));
    let bound = (LOCALS[..arity].iter().zip(VALUES))
        .rfold(calls("g", &LOCALS[..arity]), |body, (x, v)| {
            bind(x, var(v), body)
        });
    let values = VALUES.into_iter().zip(TYPES).take(arity);
    let params = [("f", ty()), ("g", ty())].into_iter();
    let body = Equation {
        ty: ty(),
        left: var("f"),
        right: var("g"),
    };
    rule(
        rule_of,
        params.chain(values.map(|(v, ty)| (v, rigid(ty)))).collect(),
        vec![("body".into(), body)],
        vec![Premise::Exact("f")],
        (rigid("b"), [calls("f", &VALUES[..arity]), bound]),
    )
}

fn rule(
    (variant, span): (Variant, Span),
    params: Vec<(&str, Ty)>,
    facts: Vec<(Rc<str>, Equation)>,
    premises: Vec<Premise>,
    (ty, [left, right]): (Ty, [Term; 2]),
) -> Rule {
    let params: Vec<_> = (params.into_iter())
        .map(|(x, ty)| (Rc::from(x), ty))
        .collect();
    let order = (params.iter().map(|(x, _)| (x, false)))
        .chain(facts.iter().map(|(name, _)| (name, true)))
        .map(|(name, premise)| (Rc::clone(name), premise))
        .collect();
    let statement = Statement {
        name: variant.name.to_owned(),
        span,
        params,
        premises: facts,
        goal: Goal::Equal(Equation { ty, left, right }),
    };
    Rule {
        variant,
        lemma: Lemma {
            statement,
            order,
            own: false,
        },
        premises,
    }
}

fn rigid(name: &str) -> Ty {
    Ty::Rigid(name.to_owned())
}

fn function(from: &[&str], to: &str) -> Ty {
    (from.iter()).rfold(rigid(to), |to, from| {
        Ty::Fun(Box::new(rigid(from)), Box::new(to))
    })
}

fn var(x: &str) -> Term {
    Term::Var(x.into())
}

fn app(f: Term, a: Term) -> Term {
    Term::App(Rc::new(f), Rc::new(a))
}

fn call(f: &str, x: &str) -> Term {
    app(var(f), var(x))
}

fn lam(x: &str, body: Term) -> Term {
    Term::Lam(x.into(), Rc::new(body))
}

fn bind(x: &str, value: Term, body: Term) -> Term {
    Term::Let(x.into(), Rc::new(value), Rc::new(body))
}
