//! The derivation of storage capabilities against flick-core's: for each
//! type, flick-core checks a program that asks for the answer, and the model
//! derives it from the declarations flick-core exports. Both must agree on
//! each class, on what a closure that captures such a value keeps, and on
//! what an `Owned` record may hold.

use std::fmt::Write as _;

use flick_core::diagnostics::Severity;
use flick_core::source::SourceMap;

use super::super::capabilities::Class;
use super::super::exclusive::owned;
use super::*;
use crate::run;

const MODULE: &str = "App.Matrix";

const DECLS: &str = r"module App.Matrix exposing (..)

import AtomicRef exposing (AtomicRef)
import Deferred exposing (Deferred)
import HashMap exposing (HashMap)
import OrderedMap exposing (OrderedMap)
import OwnedArray exposing (OwnedArray)
import Queue exposing (Queue)
import ScopedRef exposing (ScopedRef)
import Bytes exposing (Bytes)
import EqHash
import Fiber exposing (Fiber)
import SynchronizedRef exposing (SynchronizedRef)

need_send : forall (linear a). Send a => a -> a
let need_send x = x
need_share : forall (linear a). Share a => a -> a
let need_share x = x
need_frozen : forall (linear a). DeepImmutable a => a -> a
let need_frozen x = x

type Tree a = Leaf | Node (Tree a) a (Tree a)
type Box a = Box a
type Rose a = Rose a (List (Rose a)) (Tree (Rose Int))
type alias Point = { x : Int; y : Int }
type alias Counter = { id : Int; mut count : Int }
type alias Hits = { atomic hits : Int; name : String }
type alias Slot a = { atomic at : a }
type alias Holder = { tag : String; inner : Owned Counter }
type alias Job = { id : Int; cell : Ref Int }
type alias Callback = { name : String; run : Int -> Int }
type alias Closed = { name : String; run : (Int -> Int)^{} }
type Celled = Celled (Ref Int)
type Kept = Kept (Int -> Int)
type Clean = Clean ((Int -> Int)^{})
type Switch a = Flip { atomic at : a } | Nested (Switch (Owned Counter))
type Nest a = Done | More a (Nest (List a))
type Some =
  | Some a : Some
type Sent =
  | Send a => Sent a : Sent
type Which a =
  | IsInt Int : Which Int
  | IsCell (Ref Int) : Which (Ref Int)
type error Oops = Oops String
type Raised (e : ErrorRow) = Raised (Result (Errors e) Int)
affine type Token = Token Int
linear type Ticket = Ticket Int
affine type Pass a = Pass a
";

/// Each type, with the constraints its variables are given.
const TYPES: &[(&str, &str)] = &[
    ("", "Int"),
    ("", "(Int, String)"),
    ("", "Ref Int"),
    ("", "List (Ref Int)"),
    ("", "Option (List String)"),
    ("", "Tree Point"),
    ("", "Tree (Ref Int)"),
    ("", "Rose String"),
    ("", "Rose (Ref Int)"),
    ("", "Box Counter"),
    ("", "Counter"),
    ("", "Hits"),
    ("", "Slot (Owned Counter)"),
    ("", "Holder"),
    ("", "Job"),
    ("", "Callback"),
    ("", "Callback^{}"),
    ("", "Closed"),
    ("", "Celled"),
    ("", "Kept"),
    ("", "Kept^{}"),
    ("", "Clean"),
    ("", "Clean^{}"),
    ("", "Owned Counter"),
    ("", "Box (Owned Counter)"),
    ("", "Switch Int"),
    ("", "Nest String"),
    ("", "Some"),
    ("", "Sent"),
    ("", "Which Int"),
    ("", "Which (Ref Int)"),
    ("", "Oops"),
    ("", "Raised {Oops}"),
    ("", "Failure {Oops}"),
    ("", "Exit {Oops} Int"),
    ("", "Exit {Oops} (Ref Int)"),
    ("", "Token"),
    ("", "Ticket"),
    ("", "Pass Int"),
    ("", "Pass (Ref Int)"),
    ("", "Int -> Int"),
    ("", "(Int -> Int)^{}"),
    ("", "(Ref Int -> Int)^{}"),
    ("", "((Int -> Int)^{}, Ref Int)"),
    ("", "(Int -> Int, Int)^{}"),
    ("", "(Ref Int, Int)^{}"),
    ("", "Once (Int -> Int)"),
    ("", "Once (Int -> Int)^{}"),
    ("", "Eff {State} none Int"),
    ("", "(Eff {State} none Int)^{}"),
    ("", "(Eff {State} none (Ref Int))^{}"),
    ("", "Lazy {State} none Int"),
    ("", "(Lazy {State} none Int)^{}"),
    ("", "Fiber none Int"),
    ("", "Fiber none (Ref Int)"),
    ("", "HashMap EqHash.Canonical String Int"),
    ("", "HashMap EqHash.Canonical String (Ref Int)"),
    ("", "OrderedMap String Int"),
    ("", "OrderedMap String (Ref Int)"),
    ("", "Queue none Int"),
    ("", "Queue none (Owned Counter)"),
    ("", "Queue none (Ref Int)"),
    ("", "Deferred none Int"),
    ("", "SynchronizedRef Int"),
    ("", "SynchronizedRef (Ref Int)"),
    ("forall (s : Region).", "ScopedRef s Int"),
    ("", "AtomicRef Int"),
    ("", "AtomicRef (Ref Int)"),
    ("", "OwnedArray Int"),
    ("", "Codec none none Int Int"),
    ("", "(Codec none none Int Int)^{}"),
    ("", "Schema Int"),
    ("", "Bytes"),
    ("", "Layer none none none"),
    ("forall a.", "a"),
    ("forall (affine a).", "a"),
    ("forall a. Send a =>", "a"),
    ("forall a. Send a =>", "Tree a"),
    ("forall a. Share a =>", "a"),
    ("forall a. Share a =>", "Slot a"),
    ("forall a. Send a =>", "Slot a"),
    ("forall a. DeepImmutable a =>", "a"),
    ("forall (affine a). DeepImmutable a =>", "a"),
    ("forall (affine a). DeepImmutable a =>", "Box a"),
    ("forall a.", "Tree a"),
    ("forall (e : ErrorRow).", "Failure e"),
    ("forall (e : ErrorRow). Send e =>", "Failure e"),
    ("forall (e : ErrorRow). Share e =>", "Raised e"),
    ("forall (c : CaptureRow).", "(Int -> Int)^c"),
    ("forall (c : CaptureRow). Send c =>", "(Int -> Int)^c"),
    ("forall (c : CaptureRow). Share c =>", "(Int -> Int)^c"),
    ("forall (s : Region).", "(Int -> Int)^{s}"),
    ("forall (s : Region).", "Fiber.Owner s"),
    ("forall a (s : Region).", "a^{s}"),
    ("forall a.", "a^{}"),
    ("forall a.", "Owned { mut f : a }"),
    ("forall a. Send a =>", "Owned { mut f : a }"),
    ("forall (f : Type -> Type) a. Send a =>", "f a"),
];

/// flick-core's errors on the declarations with `item` after them.
fn core(item: &str) -> Vec<String> {
    let mut sources = SourceMap::default();
    let file = sources.add("Matrix.fl", format!("{DECLS}\n{item}\n"));
    (flick_core::check(&sources, file).into_iter())
        .filter(|d| d.severity == Severity::Error)
        .map(|d| format!("{}: {}", d.code, d.message))
        .collect()
}

/// Whether flick-core has no error `code` on `item`; it may add a use of an
/// affine value (`FLICK-T108`).
fn accepts(item: &str, code: &str) -> bool {
    let errors = core(item);
    let expected = |e: &String| e.starts_with(code) || e.starts_with("FLICK-T108");
    assert!(errors.iter().all(expected), "{item}\n{errors:#?}");
    !errors.iter().any(|e| e.starts_with(code))
}

#[test]
fn storage_capabilities_agree_with_flick_core() {
    let mut text = DECLS.to_owned();
    for (i, (given, t)) in TYPES.iter().enumerate() {
        let _ = write!(text, "\nv{i} : {given} ({t}) -> {t}\nlet v{i} x = x\n");
    }
    let modules = run::compile_source(&text).unwrap_or_else(|e| panic!("{e}"));
    let decls = run::decls(&modules);
    let mut wrong = Vec::new();
    for (i, (given, t)) in TYPES.iter().enumerate() {
        let scheme = &decls.values[&Path::new(MODULE, &format!("v{i}"))];
        let Type::Fun(own, _, _) = &scheme.body else {
            panic!("`{t}`: {}", scheme.body);
        };
        let mut checker = Checker::new(&decls);
        checker.module = MODULE.into();
        let (body, _) = checker.skolemize(scheme, true);
        let Type::Fun(param, _, _) = checker.resolve(&body) else {
            panic!("`{t}`: {body}");
        };
        let mut compare = |what: &str, core: bool, model: bool| {
            if core != model {
                wrong.push(format!(
                    "{what} of `{given} {t}`: flick-core {core}, model {model}"
                ));
            }
        };
        for (class, need, code) in [
            (Class::Send, "need_send", "FLICK-T120"),
            (Class::Share, "need_share", "FLICK-T121"),
            (Class::Frozen, "need_frozen", "FLICK-T122"),
        ] {
            let item = format!("probe : {given} ({t}) -> {t}\nlet probe x = {need} x");
            compare(
                need,
                accepts(&item, code),
                checker.has(class, &param, &checker.premise_givens),
            );
        }
        let once = [
            "Token", "Ticket", "Pass", "Owned", "Holder", "Once", "affine", "Switch",
        ];
        if !once.iter().any(|w| given.contains(w) || t.contains(w)) {
            // `fun x -> fun _ -> let _ = x in ()`, whose result `code` is
            let probe = |result: Type, wrap: &dyn Fn(Term) -> Term| {
                let captures = Term::lam("_", let_("_", var("x"), Term::unit()));
                let scheme = Scheme {
                    body: Type::Fun(own.clone(), Stage::Pure, Rc::new(result)),
                    ..scheme.clone()
                };
                let mut checker = Checker::new(&decls);
                checker.module = MODULE.into();
                (checker.check_top(&Term::lam("x", wrap(captures)), &scheme)).is_ok()
            };
            let code = "keep : a -> Unit\nlet keep _ = ()\n";
            let item = format!(
                "{code}probe : {given} ({t}) -> (Unit -> Unit)^{{}}\nlet probe x = fun () -> keep x"
            );
            let closed = Type::fun(ty("Unit"), Stage::Pure, ty("Unit"));
            let closed = Type::Captured(Rc::new(closed), Caps::default());
            compare(
                "a capture",
                accepts(&item, "FLICK-G001"),
                probe(closed, &|e| e),
            );
            let item = format!(
                "{code}probe : {given} ({t}) -> Unit\nlet probe x =\n  let _ = need_send (fun () -> keep x)\n  ()"
            );
            let send = |e| {
                let sent = Term::app(Term::Global(Path::new(MODULE, "need_send")), e);
                let_("_", sent, Term::unit())
            };
            compare(
                "a sent capture",
                accepts(&item, "FLICK-T120"),
                probe(ty("Unit"), &send),
            );
        }
        let item =
            format!("probe : {given} Owned {{ f : {t} }} -> Owned {{ f : {t} }}\nlet probe x = x");
        let payload = Type::Record(Fields {
            fields: [("f".into(), (**own).clone())].into(),
            tail: None,
            excluded: BTreeSet::new(),
        });
        let owner = Scheme {
            body: Type::app(Type::Con(owned()), payload),
            ..scheme.clone()
        };
        let owner = checker.skolemize(&owner, true).0;
        compare(
            "an `Owned` field",
            accepts(&item, "FLICK-T117"),
            checker.exclusive_written(&owner).is_ok(),
        );
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
