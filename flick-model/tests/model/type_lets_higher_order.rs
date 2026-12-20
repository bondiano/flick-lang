//! Higher-order `type let` reduction, lazy unselected domain obligations,
//! closure region-escape prevention, and literal/symbol primitives in the model.

use std::path::{Path as FsPath, PathBuf};
use std::rc::Rc;

use flick_core::types as fc;
use flick_model::check::Checker;
use flick_model::run;
use flick_model::syntax::{Path, Term};
use flick_model::type_let::{Fun, Stop, reduce, substitute, try_reduce};
use flick_model::types::{Kind, Scheme, Stage, Type, Var};

fn fixture(name: &str) -> PathBuf {
    FsPath::new(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/check/pass/types")
        .join(name)
}

fn call(module: &str, fun: &str, args: &[Type]) -> Type {
    Type::Stuck(Fun::Named(Path::new(module, fun)), Rc::from(args))
}

fn var(name: &str) -> Type {
    Type::Var(Var::Named(name.into()))
}

#[test]
fn higher_order_map_reduces_closed_lists_and_blocks_on_abstract_lists() {
    let modules =
        run::compile(&fixture("vec_replicate.fl")).expect("flick-core accepts vec_replicate.fl");
    let decls = run::decls(&modules);
    let module = "App.VecReplicate";
    let cons = |h: Type, t: Type| Type::app(Type::app(Type::con("$index", "Cons"), h), t);
    let nil = Type::con("$index", "Nil");
    let yes = Type::con(module, "Yes");
    let no = Type::con(module, "No");

    // `Map Not [Yes, No] -> [No, Yes]`
    let not_fn = call(module, "Not", &[]);
    let input = cons(yes.clone(), cons(no.clone(), nil.clone()));
    let expected = cons(no.clone(), cons(yes.clone(), nil.clone()));
    assert_eq!(
        try_reduce(&decls, &call(module, "Map", &[not_fn, input.clone()])),
        Ok(expected)
    );

    // `Map Id xs` stays blocked while `xs` is abstract, and reduces once `xs` is instantiated.
    let id_fn = call(module, "Id", &[]);
    let abstract_map = call(module, "Map", &[id_fn, var("xs")]);
    assert_eq!(try_reduce(&decls, &abstract_map), Ok(abstract_map.clone()));

    let verdicts = |arg: Type| Type::app(Type::con(module, "Verdicts"), arg);
    let identity = Term::lam("v", Term::Var("v".into()));
    let mismatch_scheme = Scheme::new(
        vec![("xs".into(), Kind::Type)],
        Type::fun(
            verdicts(abstract_map.clone()),
            Stage::Pure,
            verdicts(var("xs")),
        ),
    );
    let err = Checker::new(&decls)
        .check_top(&identity, &mismatch_scheme)
        .expect_err("`Map Id xs` must stay blocked in the checker");
    assert_eq!(err.rule, "≡-Call", "{err}");

    for concrete in [nil, input] {
        let inst = substitute(&abstract_map, &[("xs".into(), concrete.clone())]);
        assert_eq!(try_reduce(&decls, &inst), Ok(concrete));
    }
}

#[test]
fn unselected_domain_obligations_wait_while_selected_or_reflexive_stops_fail() {
    let source = r"module App.LazyDomain exposing (Truth(..), If, Patch)
kind Truth = Yes | No

type If : forall k. Truth -> k -> k -> k
type let If b yes no = if b then yes else no

type Patch : Type -> Type
type let Patch = Row.MapTypes Option
";
    let modules = run::compile_source(source).expect("flick-core accepts definitions");
    let decls = run::decls(&modules);
    let module = "App.LazyDomain";
    let int = Type::con("Prelude", "Int");
    let patch_int = Type::app(call(module, "Patch", &[]), int.clone());
    let yes = Type::con(module, "Yes");
    let no = Type::con(module, "No");

    // Unselected branch: `If Yes Int (Patch Int)` reduces to `Int` without forcing `Patch Int`.
    let unselected = call(module, "If", &[yes, int.clone(), patch_int.clone()]);
    assert_eq!(try_reduce(&decls, &unselected), Ok(int.clone()));

    // Selected branch: `If No Int (Patch Int)` hits `Stop::Domain`.
    let selected = call(module, "If", &[no, int.clone(), patch_int.clone()]);
    assert!(matches!(
        try_reduce(&decls, &selected),
        Err(Stop::Domain(_))
    ));

    // Reflexive use `Patch Int -> Patch Int` must fail rather than pass by reflexivity.
    let identity = Term::lam("x", Term::Var("x".into()));
    let reflexive_bad = Scheme::new(
        Vec::new(),
        Type::fun(patch_int.clone(), Stage::Pure, patch_int),
    );
    let err = Checker::new(&decls)
        .check_top(&identity, &reflexive_bad)
        .expect_err("`Patch Int ~ Patch Int` must fail on domain stop");
    assert_eq!(err.rule, "≡-Call", "{err}");

    // Unequal waiting `Row.Labels a ~ Row.Labels b` fails immediately.
    let row_labels = |t: Type| {
        Type::Stuck(
            Fun::Builtin(fc::Builtin::Row(fc::lang::Lang::RowLabels)),
            Rc::from([t]),
        )
    };
    let keys = |t: Type| Type::app(Type::con("Test", "Keys"), t);
    let unequal_rows = Scheme::new(
        vec![("a".into(), Kind::Type), ("b".into(), Kind::Type)],
        Type::fun(
            keys(row_labels(var("a"))),
            Stage::Pure,
            keys(row_labels(var("b"))),
        ),
    );
    let err = Checker::new(&decls)
        .check_top(&identity, &unequal_rows)
        .expect_err("`Row.Labels a ~ Row.Labels b` must fail at once");
    assert_eq!(err.rule, "≡", "{err}");
}

#[test]
fn closure_environments_prevent_region_escape_before_and_after_reduction() {
    let source = r#"module App.ClosureRegion exposing (Truth(..), Verdict(..), File, Pick, open_file, hold)
kind Truth = Yes | No
type Verdict (v : Truth) = Verdict
type File (s : Region)

type Pick : Truth -> (Truth -> Type) -> Type
type let Pick b f = if b then f b else Unit

open_file : Fiber.Owner s ->{Scope s} File s
foreign effect open_file from "./test.js" "open"
  retention call

hold : File s -> Verdict b ->{IO} Pick b (fun _ -> File s)
foreign effect hold from "./test.js" "hold"
  retention call
"#;
    let modules = run::compile_source(source).expect("flick-core accepts signatures");
    let decls = run::decls(&modules);
    let module = "App.ClosureRegion";
    let global = |m: &str, n: &str| Term::Global(Path::new(m, n));
    let v = |x: &str| Term::Var(x.into());

    // Escaping while `Pick b (fun _ -> File s)` still waits on `b`: `s` is in
    // the closure's captured environment, so `(Scope)` rejects it with `FLICK-G002`.
    let kept_waiting = Term::lam(
        "v",
        Term::Scope(
            "s".into(),
            Rc::new(Term::Let(
                "file".into(),
                None,
                Rc::new(Term::app(global(module, "open_file"), v("s"))),
                Rc::new(Term::apps(global(module, "hold"), [v("file"), v("v")])),
            )),
        ),
    );
    let err = Checker::new(&decls)
        .infer_top(&kept_waiting)
        .expect_err("region captured inside type-level closure must not escape scope");
    assert_eq!(err.rule, "Scope", "{err}");
    assert!(err.message.contains("FLICK-G002"), "{err}");
}

/// Calls of numbers and symbols, which flick-core reduces where they are
/// written and the model reduces on its own.
const LITERALS: &str = r#"module App.Literals exposing (Nats(..), Ints(..), Text(..), Split(..), Verdict(..), Truth(..), digit, split, rebuilt, turned, wide, previous)

import Row exposing (Some, None)

kind Truth = Yes | No

type Nats (n : Nat) = Nats

type Ints (n : Int) = Ints

type Text (s : Symbol) = Text

type Split (o : Option (Char, Symbol)) = Split

type Verdict (v : Truth) = Verdict

type Digit : Nat -> Nat -> Nat
type let Digit acc d = 10 * acc + d

type Head : Symbol -> Option (Char, Symbol)
type let Head s = Symbol.Uncons s

type Rebuild : Symbol -> Symbol
type let Rebuild s =
  match Symbol.Uncons s with
  | None -> ""
  | Some (c, rest) -> Symbol.Cons c rest

type Turn : Int -> Int
type let Turn n = (n + 1) % 4

type Same : Char -> Char -> Truth
type let Same a b = a == b

type Pred : Nat -> Nat
type let Pred n =
  match n with
  | 0 -> 0
  | Succ m -> m

type Down : Nat -> Nat
type let Down n = n - 1

digit : Nats (Digit 1844674407370955161 6) -> Unit
let digit _ = ()

split : Split (Head "🙂ё") -> Unit
let split _ = ()

rebuilt : Text (Rebuild "e\u{301}\n") -> Unit
let rebuilt _ = ()

turned : Ints (Turn (-6)) -> Unit
let turned _ = ()

wide : Verdict (Same '１' '1') -> Unit
let wide _ = ()

previous : Nats (Pred 18446744073709551616) -> Unit
let previous _ = ()
"#;

#[test]
fn the_model_computes_numbers_and_symbols_as_flick_core_does() {
    let number = |n: i128| Type::con("$index", &n.to_string());
    let module = "App.Literals";
    let modules = run::compile_source(LITERALS).expect("flick-core accepts the source");
    let decls = run::decls(&modules);
    let arg = |name: &str| match &decls.values[&Path::new(module, name)].body {
        Type::Fun(p, _, _) => match &**p {
            Type::App(_, index) => (**index).clone(),
            other => panic!("`{name}` takes no index: {other}"),
        },
        other => panic!("`{name}` is no function: {other}"),
    };
    let symbol = |s: &str| Type::con("$index", &format!("{s:?}"));
    let char = |c: char| Type::con("$index", &format!("{c:?}"));
    let cases = [
        (
            "digit",
            "Digit",
            vec![number(1_844_674_407_370_955_161), number(6)],
        ),
        ("split", "Head", vec![symbol("🙂ё")]),
        ("rebuilt", "Rebuild", vec![symbol("e\u{301}\n")]),
        ("turned", "Turn", vec![number(-6)]),
        ("wide", "Same", vec![char('１'), char('1')]),
        ("previous", "Pred", vec![number(18_446_744_073_709_551_616)]),
    ];
    for (computed, fun, args) in cases {
        let reduced = reduce(&decls, &call(module, fun, &args));
        assert_eq!(reduced, arg(computed), "`{fun}` in the model");
    }
    assert_eq!(arg("digit"), number(18_446_744_073_709_551_616));
    assert_eq!(arg("turned"), number(3));
    // outside the domain, or past 128 bits, the call gives nothing and waits
    let max = number(i128::MAX);
    for (fun, args) in [
        ("Down", vec![number(0)]),
        ("Digit", vec![max.clone(), number(0)]),
    ] {
        let waits = call(module, fun, &args);
        assert_eq!(reduce(&decls, &waits), waits, "`{fun}` waits");
    }
}
