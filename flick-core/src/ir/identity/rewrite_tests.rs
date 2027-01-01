//! Rewrite tasks and claims: what changes their key, and which bytes a reader
//! refuses.

use std::collections::BTreeMap;
use std::path::Path;

use flick_ir::{Expr, ExprKind, ItemKind, Module, Pat, Program, TypeRef};

use super::closed_tests::materialize_fixture;
use super::{
    ActionKey, ArtifactHash, CborValue, FactHash, ManifestError, Obligation, REWRITE_CLAIM_DOMAIN,
    REWRITE_LIMITS, REWRITE_SCHEMA, REWRITE_TASK_DOMAIN, RewriteClaim, RewriteMode, RewritePlace,
    RewritePolicy, RewriteScope, RewriteTarget, RewriteTask, RewriteTerm, SemanticProfile,
    SemanticSidecar, close_modules, decode_frame, encode_frame, interfaces_hash,
};

const LIB: &str = "\
module Lib exposing (twice, same, Wrap(..), Light(..), outside)

type Wrap = | Wrap Int

type Light = | Red | Green

instance Eq Wrap =
  let eq (Wrap a) (Wrap b) = a == b

step : Int -> Int
let step n = n + n + 1

other : Int -> Int
let other n = n * n

twice : Int -> Int
let twice n = step (other n) + n

same : Wrap -> Wrap -> Bool
let same a b = a == b && b == a

outside : Float -> Float
foreign pure outside from global \"Math.sin\"
";

const APP: &str = "\
module App exposing (main, equal, host)

import Lib exposing (twice, Wrap(..), outside)

main : Int -> Int
let main n = twice n + twice n

equal : Wrap -> Wrap -> Bool
let equal a b = a == b && b == a

host : Float -> Float
let host x = outside x + 1.0
";

struct Built {
    program: Program,
    sidecar: SemanticSidecar,
}

fn build(lib: &str) -> Built {
    let files = [("src/Lib.fl", lib), ("src/App.fl", APP)];
    let (_, _, program, sidecar) =
        materialize_fixture(Path::new("/rewrite"), "ex/app", &files, &["src/App.fl"]);
    Built { program, sidecar }
}

fn edited(from: &str, to: &str) -> Built {
    assert!(LIB.contains(from), "{from}");
    build(&LIB.replace(from, to))
}

/// The names and the types of the parameters of `name`, and its body.
fn function<'a>(modules: &'a [Module], name: &str) -> (Vec<(String, Option<TypeRef>)>, &'a Expr) {
    let mut items = modules.iter().flat_map(|module| &module.items);
    let body = items
        .find_map(|item| match &item.kind {
            ItemKind::Value { name: n, body, .. } if n == name => Some(body),
            _ => None,
        })
        .expect("a definition");
    let ExprKind::Lambda { params, body } = &body.kind else {
        panic!("a function: {body:?}");
    };
    let locals = params.iter().map(|param| match &param.pat {
        Pat::Bind(name) => (name.clone(), param.ty.clone()),
        pat => panic!("a name: {pat:?}"),
    });
    (locals.collect(), body)
}

impl Built {
    fn term(&self, name: &str) -> Option<RewriteTerm> {
        self.term_in(name, &self.program.modules)
    }

    /// The body of `name`, over code closed from `modules` in their order.
    fn term_in(&self, name: &str, modules: &[Module]) -> Option<RewriteTerm> {
        let (locals, body) = function(modules, name);
        let scope = RewriteScope {
            locals: &locals,
            ..RewriteScope::default()
        };
        let closed = close_modules(modules, &self.sidecar.provenance);
        RewriteTerm::new(scope, body, &self.sidecar.provenance, &closed)
    }

    fn task(&self, name: &str) -> RewriteTask {
        let region = self.term(name).expect("a canonical region");
        RewriteTask {
            semantics: SemanticProfile::current(),
            mode: RewriteMode::Optimize,
            profile: ("pure-value".into(), 1),
            obligation: Obligation::Equal,
            place: RewritePlace {
                owner: region.uses[0],
                path: vec![0, 2],
            },
            region,
            interfaces: interfaces_hash(&self.sidecar.contracts.modules).expect("a digest"),
            registry: 3,
            rules: BTreeMap::from([("beta".into(), 1), ("case-of-known".into(), 2)]),
            grammar: policy("terms"),
            feasibility: policy("smaller"),
            budget: BTreeMap::from([("steps".into(), 1000)]),
            target: RewriteTarget {
                backend: "flick/js".into(),
                component: ArtifactHash::from_payload(b"component"),
                environment: "js/node".into(),
                profile: "release".into(),
                options: BTreeMap::from([("source-maps".into(), "false".into())]),
            },
        }
    }
}

fn policy(name: &str) -> RewritePolicy {
    RewritePolicy {
        name: name.into(),
        version: 1,
        bounds: BTreeMap::from([("size".into(), 32)]),
    }
}

type Change = fn(&mut RewriteTask);

fn key(task: &RewriteTask) -> ActionKey {
    let claim = RewriteClaim {
        task: task.hash().expect("a task"),
        candidate: task.region.clone(),
    };
    claim.key().expect("a key")
}

#[test]
fn the_order_of_modules_and_the_names_of_locals_change_nothing() {
    let built = build(LIB);
    let mut reversed = built.program.modules.clone();
    reversed.reverse();
    for name in ["main", "twice", "equal"] {
        let term = built.term(name).expect("a term");
        assert_eq!(built.term_in(name, &reversed), Some(term), "{name}");
    }
    let contracts = &built.sidecar.contracts.modules;
    assert_eq!(
        interfaces_hash(contracts).expect("a digest"),
        interfaces_hash(contracts.iter().rev()).expect("a digest")
    );

    let renamed = edited(
        "twice n = step (other n) + n",
        "twice k = step (other k) + k",
    );
    assert_eq!(key(&renamed.task("main")), key(&built.task("main")));
    assert_eq!(key(&renamed.task("twice")), key(&built.task("twice")));
}

#[test]
fn an_edit_behind_any_number_of_calls_changes_the_key_and_not_the_body() {
    let (built, edit) = (build(LIB), edited("n + 1", "n + 3"));
    let (old, new) = (built.task("main"), edit.task("main"));
    assert_eq!(old.region.body, new.region.body);
    assert_eq!(old.interfaces, new.interfaces);
    assert_ne!(old.region.uses, new.region.uses);
    assert_ne!(key(&old), key(&new));
}

#[test]
fn an_edit_of_an_instance_changes_the_key() {
    let (built, edit) = (build(LIB), edited("(Wrap b) = a == b", "(Wrap b) = b == a"));
    let (old, new) = (built.task("equal"), edit.task("equal"));
    assert_eq!(old.region.body, new.region.body);
    assert_ne!(old.region.uses, new.region.uses);
}

#[test]
fn two_definitions_that_trade_bodies_change_the_key() {
    let built = build(LIB);
    let traded = build(
        &LIB.replace("n + n + 1", "?")
            .replace("n * n", "n + n + 1")
            .replace('?', "n * n"),
    );
    let (old, new) = (built.term("twice"), traded.term("twice"));
    let (old, new) = (old.expect("a term"), new.expect("a term"));
    assert_eq!(old.body, new.body);
    assert_ne!(old.uses, new.uses);
}

#[test]
fn a_constructor_that_no_body_names_changes_the_key() {
    let (built, edit) = (build(LIB), edited("| Green", "| Green | Blue"));
    let (old, new) = (built.task("main"), edit.task("main"));
    assert_eq!(old.region, new.region);
    assert_ne!(key(&old), key(&new));
}

#[test]
fn everything_fixed_before_the_search_is_in_the_key() {
    let task = build(LIB).task("main");
    let changes: [(&str, Change); 14] = [
        ("semantics", |t| t.semantics.interface += 1),
        ("mode", |t| t.mode = RewriteMode::Synthesize),
        ("profile", |t| t.profile.1 += 1),
        ("obligation", |t| {
            t.obligation = Obligation::Meets(FactHash::from_payload(b"contract"));
        }),
        ("place", |t| t.place.path.push(1)),
        ("registry", |t| t.registry += 1),
        ("rule", |t| *t.rules.get_mut("beta").expect("a rule") += 1),
        ("grammar", |t| t.grammar.name.push('2')),
        ("bounds", |t| {
            t.grammar.bounds.insert("size".into(), 33);
        }),
        ("feasibility", |t| t.feasibility.version += 1),
        ("budget", |t| {
            t.budget.insert("steps".into(), 1001);
        }),
        ("component", |t| {
            t.target.component = ArtifactHash::from_payload(b"another");
        }),
        ("environment", |t| {
            t.target.environment = "js/browser".into();
        }),
        ("option", |t| {
            t.target.options.insert("source-maps".into(), "true".into());
        }),
    ];
    for (what, change) in changes {
        let mut other = task.clone();
        change(&mut other);
        assert_ne!(key(&other), key(&task), "{what}");
        let bytes = other.encode().expect("a frame");
        assert_eq!(RewriteTask::decode(&bytes).expect("a task"), other);
    }
}

#[test]
fn code_that_reaches_the_host_has_no_identity() {
    assert_eq!(build(LIB).term("host"), None);
}

#[test]
fn a_reader_refuses_every_other_encoding() {
    let task = build(LIB).task("main");
    let claim = RewriteClaim {
        task: task.hash().expect("a task"),
        candidate: task.region.clone(),
    };
    let bytes = task.encode().expect("a frame");
    let claim_bytes = claim.encode().expect("a frame");
    assert_eq!(RewriteClaim::decode(&claim_bytes).expect("a claim"), claim);

    // another kind of frame, and another version of this one
    assert!(RewriteTask::decode(&claim_bytes).is_err());
    assert!(RewriteClaim::decode(&bytes).is_err());
    let frame = decode_frame(&bytes, REWRITE_TASK_DOMAIN, REWRITE_SCHEMA, REWRITE_LIMITS);
    let CborValue::Array(fields) = frame.expect("a frame").payload else {
        panic!("a list of fields");
    };
    let with = |fields: &[CborValue], schema| {
        let payload = CborValue::Array(fields.to_vec());
        encode_frame(REWRITE_TASK_DOMAIN, schema, &payload).expect("a frame")
    };
    assert_eq!(with(&fields, REWRITE_SCHEMA), bytes);
    assert!(RewriteTask::decode(&with(&fields, REWRITE_SCHEMA + 1)).is_err());
    assert!(RewriteTask::decode(&with(&fields[1..], REWRITE_SCHEMA)).is_err());
    assert!(RewriteTask::decode(&bytes[..bytes.len() - 1]).is_err());

    // the rules in another order
    let mut shuffled = fields.clone();
    let CborValue::Array(rows) = &mut shuffled[8] else {
        panic!("a table");
    };
    rows.reverse();
    let refused = RewriteTask::decode(&with(&shuffled, REWRITE_SCHEMA));
    assert!(
        matches!(refused, Err(ManifestError::NonCanonicalOrder(_))),
        "{refused:?}"
    );

    // more than a reader accepts is not written either
    let mut long = task.clone();
    long.place.path = vec![0; REWRITE_LIMITS.max_items + 1];
    assert!(matches!(long.encode(), Err(ManifestError::Frame(_))));
    let mut wide = task.clone();
    wide.grammar.name = "x".repeat(REWRITE_LIMITS.max_bytes);
    assert!(matches!(wide.encode(), Err(ManifestError::Frame(_))));
    let mut unnamed = task;
    unnamed.target.backend.clear();
    assert!(unnamed.encode().is_err());

    let other = encode_frame(REWRITE_CLAIM_DOMAIN, REWRITE_SCHEMA, &CborValue::Null);
    assert!(RewriteClaim::decode(&other.expect("a frame")).is_err());
}
