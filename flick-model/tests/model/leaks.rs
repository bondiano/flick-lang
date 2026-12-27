//! The model refuses, by its own rules, what the checker refuses for the
//! hidden row of data (`docs/formal/regions.md`, "The hidden row of data is
//! not what its arguments show" and "A capture row a declaration names is
//! invariant"). flick-core lowers no module with errors, so each leak is the
//! body of a signature flick-core accepted with a body that leaks nothing,
//! written here as the model's term.

use std::path::Path as FsPath;
use std::rc::Rc;

use flick_model::check::Checker;
use flick_model::decls::Decls;
use flick_model::run;
use flick_model::syntax::{Con, Head, Path, Term};
use flick_model::types::Scheme;

const SOURCE: &str = r#"module Main exposing (..)

import File exposing (File, Path, FileSystem, OpenError, ReadError)

type G s a = G (s ->{Async, FileSystem; ReadError} a)

run : G s a -> s ->{Async, FileSystem; ReadError} a
let run (G f) x = f x

compose : G a b -> G s a ->{Async, FileSystem; ReadError} G s b
let compose inner outer = G (fun x -> run inner (run outer x))

leaked : Path ->{Async, FileSystem; OpenError, ReadError} G Unit String
let leaked _ = G (fun _ -> "")

reads : Path ->{Async, FileSystem; OpenError, ReadError} String
let reads _ = ""

type K (c : CaptureRow) = K ((Unit ->{} Unit)^c ->{} Unit)

widen : K {} -> K c
let widen _ = K (fun _ -> ())
"#;

fn decls() -> Decls {
    let modules = run::compile_source(SOURCE).expect("flick-core accepts the signatures");
    run::decls(&modules)
}

fn scheme<'d>(d: &'d Decls, name: &str) -> &'d Scheme {
    &d.values[&Path::new("Main", name)]
}

fn global(module: &str, name: &str) -> Term {
    Term::Global(Path::new(module, name))
}

fn v(x: &str) -> Term {
    Term::Var(x.into())
}

/// `G f`.
fn g(f: Term) -> Term {
    let con = Con {
        ty: Path::new("Main", "G"),
        name: "G".into(),
        arity: 1,
        dicts: 0,
    };
    Term::Apply(Head::Con(Rc::new(con)), Rc::from([f]))
}

/// `fun path -> scope s { let file = File.open_scoped path; body }`.
fn in_scope(body: Term) -> Term {
    let open = Term::app(global("File", "open_scoped"), v("path"));
    let scoped = Term::Let("file".into(), None, Rc::new(open), Rc::new(body));
    Term::lam("path", Term::Scope("s".into(), Rc::new(scoped)))
}

/// `compose (G (fun f -> File.read_all f)) (G (fun _ -> file))`.
fn composition() -> Term {
    let read = g(Term::lam(
        "f",
        Term::app(global("File", "read_all"), v("f")),
    ));
    let file = g(Term::lam("u", v("file")));
    Term::apps(global("Main", "compose"), [read, file])
}

/// leak6: the composition holds the file in its hidden row, which widening
/// never drops, so it does not leave the `scope` as a bare `G Unit String`
/// (`FLICK-G001`, `through_run` of `hidden_through_helper.fl`). Run inside
/// the `scope`, the same composition checks.
#[test]
fn the_model_refuses_leak6() {
    let d = decls();
    let inside = in_scope(Term::apps(
        global("Main", "run"),
        [composition(), Term::unit()],
    ));
    let ran = Checker::new(&d).check_top(&inside, scheme(&d, "reads"));
    assert!(ran.is_ok(), "{ran:?}");
    let leaked = Checker::new(&d).check_top(&in_scope(composition()), scheme(&d, "leaked"));
    let error = leaked.expect_err("the model accepts leak6");
    assert_eq!(error.rule, "≤-Cap", "{error}");
}

/// A capture row a declaration names does not widen: `K {}` is no `K c`
/// (`widen` of `tests/check/fail/regions/hidden_rows.fl`).
#[test]
fn the_model_refuses_widening_a_named_row() {
    let d = decls();
    let widened = Checker::new(&d).check_top(&Term::lam("k", v("k")), scheme(&d, "widen"));
    let error = widened.expect_err("the model widens `K {}` to `K c`");
    // the row is compared by `≡`, as flick-core's `FLICK-T008`
    assert_eq!(error.rule, "≡", "{error}");
}

/// Higher-kinded class substitution and waiting `type let` heads (#449): the
/// model accepts the safe pass fixture and rejects dropping a capture row or
/// region across a waiting `type let` head.
#[test]
fn the_model_enforces_hkt_and_computed_head_hidden_rows() {
    let pass_path = FsPath::new(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/check/pass/regions/hkt_hidden_rows.fl");
    let modules = run::compile(&pass_path).expect("flick-core accepts hkt_hidden_rows.fl");
    let errors = run::check(&modules, &run::program(&modules));
    assert!(errors.is_empty(), "{errors:#?}");

    let computed_source = r#"module App.ComputedLeaks exposing (..)
import File exposing (File, Path, FileSystem, OpenError, ReadError)
type Thunk a = Thunk (Unit ->{Async, FileSystem; ReadError} a)
type Identity a = Identity a
kind Truth = Yes | No
type Verdict (b : Truth) = Verdict
type Choose : Truth -> Type -> Type
type let Choose b a = if b then Thunk a else Identity a
yes : Verdict Yes
let yes = Verdict
id_choose : Verdict b -> (Choose b a)^c -> (Choose b a)^c
let id_choose _ x = x
drop_cap : Verdict b -> (Choose b a)^c ->{IO} (Choose b a)^{}
foreign effect drop_cap from "./stub.js" "dropCap"
  retention call
leaked_choose : Path ->{Async, FileSystem; OpenError, ReadError} Choose Yes String
let leaked_choose _ = Thunk (fun () -> "")
"#;
    let mods = run::compile_source(computed_source).expect("flick-core accepts signatures");
    let d = run::decls(&mods);
    let drop_body = Term::lam("_", Term::lam("x", v("x")));
    let drop_err = Checker::new(&d)
        .check_top(
            &drop_body,
            &d.values[&Path::new("App.ComputedLeaks", "drop_cap")],
        )
        .expect_err("the model must reject drop_cap");
    assert_eq!(drop_err.rule, "≤-Cap", "drop_cap: {drop_err}");

    let thunk_con = Con {
        ty: Path::new("App.ComputedLeaks", "Thunk"),
        name: "Thunk".into(),
        arity: 1,
        dicts: 0,
    };
    let read_file = Term::Apply(
        Head::Con(Rc::new(thunk_con)),
        Rc::from([Term::lam(
            "_u",
            Term::app(global("File", "read_all"), v("file")),
        )]),
    );
    let escaped = in_scope(Term::apps(
        global("App.ComputedLeaks", "id_choose"),
        [global("App.ComputedLeaks", "yes"), read_file],
    ));
    let escape_err = Checker::new(&d)
        .check_top(
            &escaped,
            &d.values[&Path::new("App.ComputedLeaks", "leaked_choose")],
        )
        .expect_err("the model must reject escaping Choose Yes String");
    assert_eq!(escape_err.rule, "≤-Cap", "leaked_choose: {escape_err}");
}
