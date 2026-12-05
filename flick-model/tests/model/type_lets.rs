//! Calls of `type let`s in the model: the type-level fixtures check with
//! the bodies the model reduces, a call substituted into gives what
//! flick-core computes for the closed call, a call is never taken apart,
//! and a type-level form the model lacks is a translation gap.

use std::path::{Path as FsPath, PathBuf};
use std::rc::Rc;
use std::slice;
use std::sync::Arc;

use flick_core::types as fc;
use flick_model::check::Checker;
use flick_model::decls::Decls;
use flick_model::run;
use flick_model::syntax::{Name, Path, Term};
use flick_model::translate;
use flick_model::type_let::{reduce, substitute};
use flick_model::types::{Kind, Scheme, Stage, Type, Var};

fn fixture(name: &str) -> PathBuf {
    FsPath::new(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/check/pass/types")
        .join(name)
}

/// The `type let`s of the conversion fixtures, on their own.
const TYPES: &str = r"module App.TypeConversion exposing (Truth(..), Verdict(..), ElemOrSelf, F, Always, Not)

kind Truth = Yes | No

type Verdict (v : Truth) = Verdict

type ElemOrSelf : Type -> Type
type let ElemOrSelf t =
  match t with
  | List a -> a
  | other -> other

type F : Truth -> Type
type let F b = if b then List Int else String

type Always : Truth -> Truth
type let Always x = Yes

type Not : Truth -> Truth
type let Not x = if x then No else Yes
";

fn types_decls() -> Decls {
    run::decls(&run::compile_source(TYPES).expect("flick-core accepts the source"))
}

#[test]
fn the_type_level_fixtures_check_in_the_model() {
    for name in [
        "type_eval.fl",
        "type_conversion.fl",
        "type_literals.fl",
        "type_services.fl",
        "type_rec.fl",
    ] {
        let modules = run::compile(&fixture(name)).expect("flick-core accepts the fixture");
        let errors = run::check(&modules, &run::program(&modules));
        assert!(errors.is_empty(), "{name}: {errors:#?}");
    }
    let decls = types_decls();
    for name in ["ElemOrSelf", "F", "Always", "Not"] {
        let path = Path::new("App.TypeConversion", name);
        assert!(
            decls.type_lets.contains_key(&path),
            "no model body of `{name}`"
        );
    }
}

const CONVERSION: &str = r"module App.Conversion exposing (Truth(..), listed, plain, ints, yes, no)

kind Truth = Yes | No

type ElemOrSelf : Type -> Type
type let ElemOrSelf t =
  match t with
  | List a -> a
  | other -> other

type F : Truth -> Type
type let F b = if b then List Int else String

listed : ElemOrSelf (List Int) -> Unit
let listed _ = ()

plain : ElemOrSelf String -> Unit
let plain _ = ()

ints : List Int -> Unit
let ints _ = ()

yes : ElemOrSelf (F Yes) -> Unit
let yes _ = ()

no : ElemOrSelf (F No) -> Unit
let no _ = ()
";

const MODULE: &str = "App.Conversion";

/// The parameter of the function `name`, as flick-core computed it.
fn param(decls: &Decls, name: &str) -> Type {
    match &decls.values[&Path::new(MODULE, name)].body {
        Type::Fun(p, _, _) => (**p).clone(),
        other => panic!("`{name}` is no function: {other}"),
    }
}

fn call(module: &str, fun: &str, args: &[Type]) -> Type {
    Type::Stuck(Path::new(module, fun), Rc::from(args))
}

fn var(name: &str) -> Type {
    Type::Var(Var::Named(name.into()))
}

#[test]
fn each_substitution_into_an_open_call_gives_what_flick_core_computes() {
    let modules = run::compile_source(CONVERSION).expect("flick-core accepts the source");
    let decls = run::decls(&modules);
    // the open term of `pick : ElemOrSelf t -> t -> ElemOrSelf t`
    let open = call(MODULE, "ElemOrSelf", &[var("t")]);
    assert_eq!(reduce(&decls, &open), open, "a call on a variable waits");
    let scheme = Type::fun(
        open.clone(),
        Stage::Pure,
        Type::fun(var("t"), Stage::Pure, open.clone()),
    );
    let t = Name::from("t");
    let list_int = param(&decls, "ints");
    let string = param(&decls, "plain");
    assert_eq!(string, Type::con("Prelude", "String"));
    for (arg, computed) in [(&list_int, "listed"), (&string, "plain")] {
        let at = [(t.clone(), arg.clone())];
        let reduced = reduce(&decls, &substitute(&open, &at));
        assert_eq!(reduced, param(&decls, computed), "`ElemOrSelf {arg}`");
        // the whole scheme, which holds the call twice
        let expected = Type::fun(
            reduced.clone(),
            Stage::Pure,
            Type::fun(arg.clone(), Stage::Pure, reduced.clone()),
        );
        assert_eq!(reduce(&decls, &substitute(&scheme, &at)), expected);
    }
    // a call that reduces before the substitution gives the same after it
    let nested = call(
        MODULE,
        "ElemOrSelf",
        &[Type::app(Type::con("Prelude", "List"), var("t"))],
    );
    let early = reduce(&decls, &nested);
    assert_eq!(early, var("t"));
    for arg in [&list_int, &string] {
        let at = [(t.clone(), arg.clone())];
        assert_eq!(
            reduce(&decls, &substitute(&nested, &at)),
            substitute(&early, &at)
        );
    }
    // a call on a call: `ElemOrSelf (F b)` at `b := Yes` and `b := No`
    let open = call(MODULE, "ElemOrSelf", &[call(MODULE, "F", &[var("b")])]);
    for (member, computed) in [("Yes", "yes"), ("No", "no")] {
        let at = [(Name::from("b"), Type::con(MODULE, member))];
        let reduced = reduce(&decls, &substitute(&open, &at));
        assert_eq!(
            reduced,
            param(&decls, computed),
            "`ElemOrSelf (F {member})`"
        );
    }
}

const TYPE_CONVERSION: &str = "App.TypeConversion";

/// Infers `f k`, with `f : ∀a. call(a) → a` and `k : call(Int)`.
fn apply_to_int(decls: &mut Decls, fun: &str) -> Result<Type, String> {
    let int = Type::con("Prelude", "Int");
    let (f, k) = (Path::new("Test", "f"), Path::new("Test", "k"));
    let a = Type::Var(Var::Named("a".into()));
    let body = Type::fun(
        call(TYPE_CONVERSION, fun, slice::from_ref(&a)),
        Stage::Pure,
        a,
    );
    let scheme = Scheme::new(vec![("a".into(), Kind::Type)], body);
    decls.values.insert(f.clone(), scheme);
    decls.values.insert(
        k.clone(),
        Scheme::new(Vec::new(), call(TYPE_CONVERSION, fun, &[int])),
    );
    let term = Term::app(Term::Global(f), Term::Global(k));
    Checker::new(decls)
        .infer_top(&term)
        .map(|(t, _)| t)
        .map_err(|e| e.to_string())
}

#[test]
fn a_call_is_never_taken_apart() {
    let mut decls = types_decls();
    // `G ?a ≡ G Int` of a call that waits binds nothing: `?a` stays open
    let undecided = apply_to_int(&mut decls, "NoBody").expect_err("the call waits");
    assert!(undecided.starts_with("(≡-Call)"), "{undecided}");
    // `Always ?a ≡ Always Int`: both reduce to `Yes`, which says nothing of `?a`
    let open = apply_to_int(&mut decls, "Always").expect("both sides are `Yes`");
    assert!(
        matches!(open, Type::Var(Var::Meta(_))),
        "`?a` was bound to `{open}`"
    );
    // `Verdict (Always Yes) → Verdict (Always No)` holds by reduction, not by `Yes ≡ No`
    let verdict = |f: &str, member: &str| {
        let member = Type::con(TYPE_CONVERSION, member);
        Type::app(
            Type::con(TYPE_CONVERSION, "Verdict"),
            call(TYPE_CONVERSION, f, &[member]),
        )
    };
    let identity = Term::lam("v", Term::Var("v".into()));
    let same = |f: &str| {
        let scheme = Scheme::new(
            Vec::new(),
            Type::fun(verdict(f, "Yes"), Stage::Pure, verdict(f, "No")),
        );
        Checker::new(&decls).check_top(&identity, &scheme)
    };
    same("Always").expect("`Always Yes` and `Always No` are both `Yes`");
    let error = same("Not").expect_err("`Not Yes` is `No` and `Not No` is `Yes`");
    assert_eq!(error.rule, "≡", "{error}");
}

#[test]
fn a_type_level_form_the_model_lacks_is_a_translation_gap() {
    let thunk = fc::Type::Index(Box::new(fc::Index::Apply {
        fun: fc::Fun::Thunk {
            term: Arc::new(fc::Term::Var(0)),
            env: Vec::new().into(),
        },
        args: Vec::new(),
    }));
    let t = translate::types::scheme(&thunk).body;
    let scheme = Scheme::new(Vec::new(), Type::fun(t.clone(), Stage::Pure, t));
    let identity = Term::lam("x", Term::Var("x".into()));
    let decls = Decls::default();
    let error = Checker::new(&decls)
        .check_top(&identity, &scheme)
        .expect_err("a thunk has no form in the model");
    assert_eq!(error.rule, "Translation", "{error}");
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

/// Service rows computed by `type let`s: a union and a mask, reduced by
/// the model from the closed row as flick-core reduced it where written.
const SERVICES: &str = r"module App.Services exposing (Needs(..), given, production, absent, opened)

service Log =
  line : String ->{} Unit

service Clock =
  now : Unit ->{} Int

service Config =
  get : String ->{} String

type JoinServices : ServiceRow -> ServiceRow -> ServiceRow
type let JoinServices left right = left + right

type WithoutLog : ServiceRow -> ServiceRow
type let WithoutLog r = {-Log | r}

type ProductionNeeds : ServiceRow -> ServiceRow
type let ProductionNeeds body = JoinServices {Config} (WithoutLog body)

type Needs (r : ServiceRow) = Needs

given : Needs {Log, Clock, Config} -> Unit
let given _ = ()

production : Needs (ProductionNeeds {Log, Clock, Config}) -> Unit
let production _ = ()

absent : Needs (WithoutLog {Clock}) -> Unit
let absent _ = ()

opened : Needs (WithoutLog r) -> Unit
let opened _ = ()
";

#[test]
fn the_model_computes_service_rows_as_flick_core_does() {
    let module = "App.Services";
    let modules = run::compile_source(SERVICES).expect("flick-core accepts the source");
    let decls = run::decls(&modules);
    let arg = |name: &str| match &decls.values[&Path::new(module, name)].body {
        Type::Fun(p, _, _) => match &**p {
            Type::App(_, row) => (**row).clone(),
            other => panic!("`{name}` takes no row: {other}"),
        },
        other => panic!("`{name}` is no function: {other}"),
    };
    let given = arg("given");
    let production = reduce(
        &decls,
        &call(module, "ProductionNeeds", slice::from_ref(&given)),
    );
    assert_eq!(production, arg("production"), "{production}");
    assert_ne!(production, given, "`Log` is taken away");
    // a mask over an open row stays a mask, which substitution closes
    let opened = arg("opened");
    let clock = arg("absent");
    let r = Name::from("r");
    let closed = substitute(&opened, &[(r, clock.clone())]);
    assert_eq!(
        reduce(&decls, &closed),
        clock,
        "`{opened}` at `r := {clock}`"
    );
}

/// A recovery policy built by partial application: `AfterMissing` is
/// `AfterCatch WithoutMissing`, which the model applies to the rows.
const ERRORS: &str = r"module App.Errors exposing (Fails(..), handler, body, recovered, restored)

type error Missing = Missing String

type error Offline = Offline

type error BadBackup = BadBackup

type WithoutMissing : ErrorRow -> ErrorRow
type let WithoutMissing e = {; -Missing | e}

type AfterCatch : (ErrorRow -> ErrorRow) -> ErrorRow -> ErrorRow -> ErrorRow
type let AfterCatch transform handler body = transform body + handler

type AfterMissing : ErrorRow -> ErrorRow -> ErrorRow
type let AfterMissing = AfterCatch WithoutMissing

type Fails (e : ErrorRow) = Fails

handler : Fails {; BadBackup} -> Fails {; Missing} -> Unit
let handler _ _ = ()

body : Fails {; Missing, Offline} -> Unit
let body _ = ()

recovered : Fails (AfterMissing {; BadBackup} {; Missing, Offline}) -> Unit
let recovered _ = ()

restored : Fails (AfterMissing {; Missing} {; Missing, Offline}) -> Unit
let restored _ = ()
";

#[test]
fn the_model_applies_a_partially_applied_policy_as_flick_core_does() {
    let module = "App.Errors";
    let modules = run::compile_source(ERRORS).expect("flick-core accepts the source");
    let decls = run::decls(&modules);
    let rows = |name: &str| {
        let mut rows = Vec::new();
        let mut t = decls.values[&Path::new(module, name)].body.clone();
        while let Type::Fun(p, _, r) = t {
            let Type::App(_, row) = &*p else {
                panic!("`{name}` takes no row: {p}")
            };
            rows.push((**row).clone());
            t = (*r).clone();
        }
        rows
    };
    let (handlers, body) = (rows("handler"), rows("body")[0].clone());
    for (handler, computed) in [(&handlers[0], "recovered"), (&handlers[1], "restored")] {
        let reduced = reduce(
            &decls,
            &call(module, "AfterMissing", &[handler.clone(), body.clone()]),
        );
        assert_eq!(
            reduced,
            rows(computed)[0],
            "`AfterMissing {handler} {body}`"
        );
    }
}

/// A policy that asks for an error by name, and one that changes the errors
/// of a task: the model computes both on its own.
const DOMAINS: &str = r"module App.Domains exposing (Needs(..), Task(..), Fails(..), errors, masked, opened, audited, quiet, eff, arrow, changed)

import Row exposing (Truth(..))

service Log =
  line : String ->{} Unit

service Clock =
  now : Unit ->{} Int

type error Missing = Missing String

type error Timeout = Timeout

type NeedsAudit : ErrorRow -> ServiceRow
type let NeedsAudit errors =
  if Errors.HasName {; Timeout} errors then {Log} else none

type WithoutMissing : ErrorRow -> ErrorRow
type let WithoutMissing e = {; -Missing | e}

type OnTaskErrors : (ErrorRow -> ErrorRow) -> Type -> Type
type let OnTaskErrors change t =
  match t with
  | Eff r e a -> Eff r (change e) a
  | other -> other

type Needs (r : ServiceRow) = Needs

type Task a = Task

type Fails (e : ErrorRow) = Fails

errors : Needs none -> Fails {; Missing, Timeout} -> Fails {; Missing} -> Unit
let errors _ _ _ = ()

masked : Fails {; -Timeout | e} -> Fails {; Missing | e} -> Unit
let masked _ _ = ()

audited : Needs (NeedsAudit {; Missing, Timeout}) -> Unit
let audited _ = ()

quiet : Needs (NeedsAudit {; Missing}) -> Unit
let quiet _ = ()

opened : Needs (NeedsAudit {; -Timeout | e}) -> Unit
let opened _ = ()

eff : Task (Eff {Clock} {; Missing, Timeout} Int) -> Task (Unit ->{Clock; Missing} Int) -> Unit
let eff _ _ = ()

changed : Task (OnTaskErrors WithoutMissing (Eff {Clock} {; Missing, Timeout} Int)) -> Unit
let changed _ = ()

arrow : Task (OnTaskErrors WithoutMissing (Unit ->{Clock; Missing} Int)) -> Unit
let arrow _ = ()
";

#[test]
fn the_model_asks_rows_for_names_and_changes_tasks_as_flick_core_does() {
    let module = "App.Domains";
    let modules = run::compile_source(DOMAINS).expect("flick-core accepts the source");
    let decls = run::decls(&modules);
    let params = |name: &str| {
        let mut params = Vec::new();
        let mut t = decls.values[&Path::new(module, name)].body.clone();
        while let Type::Fun(p, _, r) = t {
            let Type::App(_, arg) = &*p else {
                panic!("`{name}` takes no argument of a carrier: {p}")
            };
            params.push((**arg).clone());
            t = (*r).clone();
        }
        params
    };
    let audit = |row: &Type| reduce(&decls, &call(module, "NeedsAudit", slice::from_ref(row)));
    let [none, both, missing] = &params("errors")[..] else {
        panic!("three rows")
    };
    let [masked, open] = &params("masked")[..] else {
        panic!("two rows")
    };
    assert_eq!(audit(both), params("audited")[0], "`NeedsAudit {both}`");
    assert_eq!(audit(missing), params("quiet")[0], "`NeedsAudit {missing}`");
    assert_eq!(audit(masked), params("opened")[0], "`NeedsAudit {masked}`");
    assert_eq!(audit(missing), *none);
    // the unknown rest may hold `Timeout`: the call waits
    let waits = call(module, "NeedsAudit", slice::from_ref(open));
    assert_eq!(reduce(&decls, &waits), waits, "`NeedsAudit {open}` waits");
    let without = call(module, "WithoutMissing", &[]);
    let on = |t: &Type| {
        reduce(
            &decls,
            &call(module, "OnTaskErrors", &[without.clone(), t.clone()]),
        )
    };
    let [task, arrow] = &params("eff")[..] else {
        panic!("two types")
    };
    assert_eq!(
        on(task),
        params("changed")[0],
        "`OnTaskErrors WithoutMissing {task}`"
    );
    assert_eq!(on(arrow), params("arrow")[0], "an arrow is no `Eff`");
    assert_eq!(on(arrow), *arrow);
    let t = var("t");
    let waits = call(module, "OnTaskErrors", &[without.clone(), t]);
    assert_eq!(
        reduce(&decls, &waits),
        waits,
        "an unknown type may be an `Eff`"
    );
}
