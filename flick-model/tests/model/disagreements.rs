//! Programs flick-core accepts that the model rejected by a rule of its
//! own while both targets ran them: each is checked by the model and run
//! against what the program prints by the language's rules.

use flick_model::eval::Outcome;
use flick_model::run;

/// Checks `text` in the model without an error and runs its `main`.
#[track_caller]
fn prints(text: &str, expected: &str) {
    let modules = run::compile_source(text).expect("flick-core accepts it");
    let program = run::program(&modules);
    assert_eq!(run::check(&modules, &program), Vec::<String>::new());
    let main = run::main_of(&modules).expect("main");
    let ran = run::run_main(&program, &main, 1_000_000);
    assert!(
        matches!(ran.outcome, Outcome::Value(_)),
        "{:?}",
        ran.outcome
    );
    assert_eq!(ran.stdout, expected);
}

/// Both functions raise into one row, `{Oops}`: the `Errors` of each
/// result is `Oops`, which `describe` matches.
#[test]
fn a_shared_error_row_projects_to_its_one_error() {
    prints(
        r#"module App.Main exposing (main)

import Host
import Platform
type error Oops = Oops String

attempt : (Unit ->{; e} a) ->{} Result (Errors e) a
let attempt f =
  try Ok (f ()) with
  | err -> Err err

both : (Unit ->{; e} a) -> (Unit ->{; e} a) ->{} List (Result (Errors e) a)
let both f g = [attempt f, attempt g]

one : Unit ->{} Int
let one () = 1

failing : Unit ->{; Oops} Int
let failing () = from_result (Err (Oops "two"))

describe : Result Oops Int -> String
let describe result =
  match result with
  | Ok n -> show n
  | Err (Oops text) -> "oops " ++ text

main : Unit ->{Host.Console} Unit
let main () =
  match both one failing with
  | [a, b] -> Platform.stdout_line (describe a ++ ", " ++ describe b)
  | _ -> ()
"#,
        "1, oops two\n",
    );
}

/// A tuple read from a cell is shown as a tuple, whatever its type's bounds.
#[test]
fn a_tuple_from_a_cell_is_shown() {
    prints(
        "module App.Main exposing (main)

import Ref
import Host
import Platform
main : Unit ->{Host.Console, State} Unit
let main () =
  let cell = Ref.make (100, 0)
  Platform.stdout_line (show (Ref.get cell))
",
        "(100, 0)\n",
    );
}

/// `rest` of `omit` is only known by the row it is taken from: the
/// binding keeps it unknown until then rather than generalizing it.
#[test]
fn a_row_still_constrained_is_not_generalized() {
    prints(
        "module App.Main exposing (main)

import Host
import Platform
service Config =
  prefix : Unit ->{} String

type Ctx (r : ServiceRow) = Ctx Int

make : ServiceTag r -> Int -> Ctx r
let make _ n = Ctx n

omit : ServiceTag r -> Ctx (r + rest) -> Ctx rest
let omit _ c =
  match c with
  | Ctx n -> Ctx (n - 1)

size : Ctx r -> Int
let size c =
  match c with
  | Ctx n -> n

main : Unit ->{Host.Console} Unit
let main () =
  let c : Ctx {Config} = make Config 2
  let without = omit Config c
  Platform.stdout_line (show (size without))
",
        "1\n",
    );
}

/// Work kept until `s` closes may wait: `Async` is the root's, so no
/// provider has to outlive `s`.
#[test]
fn kept_work_may_wait() {
    prints(
        "module App.Main exposing (main)

import Host
import Platform
nap : Unit ->{Async} Unit
let nap () = ()

keep : Fiber.Provided r s => Fiber.Owner s -> (Unit ->{r} Unit) ->{r} Unit
let keep _ f = f ()

group : Fiber.Owner s ->{Async} Unit
let group = keep _ nap

main : Unit ->{Host.Console, Async} Unit
let main () =
  scope s { group s }
  Platform.stdout_line \"kept\"
",
        "kept\n",
    );
}

#[test]
fn scope_ignores_vacuous_value_bound_from_rcmap_get() {
    let modules = run::compile_source(
        r#"module App.Main exposing (main)

import RcMap
import Host

acquire : String ->{Scope s} String
let acquire = identity

main : Unit ->{IO, Async; RcMap.ExceededCapacity} Unit
let main () =
  let full = scope s {
    let map : RcMap.RcMap s String none String =
      RcMap.make { lookup = fun (key : String) -> acquire key; idleTimeToLive = None; capacity = None }
    RcMap.get "b" map
  }
  Host.raw_stdout_line ("rc map: " ++ full)
"#,
    )
    .expect("flick-core accepts repro 1");
    let program = run::program(&modules);
    let errors = run::check(&modules, &program);
    assert_eq!(errors, Vec::<String>::new());
}

#[test]
fn scope_does_not_leak_anonymous_region_through_partition_effect() {
    let modules = run::compile_source(
        r#"module App.Main exposing (main)

import Host
import Stream
import Platform

main : Unit ->{Host.Console, Async; AppError} Unit
let main () =
  let checked = scope {
    let (passed, refused) =
      Stream.partition_effect (if _1 > 2 then Ok _1 else Err _1) (Stream.range 1 4)
    (Stream.run_collect passed, Stream.run_collect refused)
  }
  Platform.stdout_line ("partition_effect: " ++ show checked)
"#,
    )
    .expect("flick-core accepts repro 2");
    let program = run::program(&modules);
    let errors = run::check(&modules, &program);
    assert_eq!(errors, Vec::<String>::new());
}

/// A scope whose result directly returns a scoped capability (`File.open_scoped path`),
/// an opaque acquired resource (`Resource.acquire_release`), or a closure using the
/// region is still rejected by (Scope) with `FLICK-G002`.
#[test]
fn scope_still_rejects_escaping_resource_or_closure() {
    use std::rc::Rc;

    use flick_model::check::Checker;
    use flick_model::syntax::{Path, Term};

    let modules = run::compile_source(
        r#"module App.Escape exposing (..)

import File exposing (File, Path, FileSystem, OpenError, ReadError)
import Resource

type Raw

make_conn : String ->{IO} Raw
foreign effect make_conn from "./conn.js" "make"

close_conn : forall c. Raw^c ->{IO} Unit
foreign effect close_conn from "./conn.js" "close"
  retention call

anchor : Path ->{IO, Async, FileSystem; OpenError, ReadError} String
let anchor path =
  scope {
    let file = File.open_scoped path
    let _ = Resource.acquire_release (task { make_conn "db" }) close_conn
    File.read_all file
  }
"#,
    )
    .expect("signatures compile");
    let decls = run::decls(&modules);
    let global = |m: &str, n: &str| Term::Global(Path::new(m, n));
    let v = |x: &str| Term::Var(x.into());

    // `fun path -> scope s { File.open_scoped path }`
    let open_escape = Term::lam(
        "path",
        Term::Scope(
            "s".into(),
            Rc::new(Term::app(global("File", "open_scoped"), v("path"))),
        ),
    );
    let err = Checker::new(&decls)
        .infer_top(&open_escape)
        .expect_err("File.open_scoped must not escape its scope");
    assert_eq!(err.rule, "Scope", "{err}");
    assert!(err.message.contains("FLICK-G002"), "{err}");

    // `fun path -> scope s { let file = File.open_scoped path; fun () -> File.read_all file }`
    let closure_escape = Term::lam(
        "path",
        Term::Scope(
            "s".into(),
            Rc::new(Term::Let(
                "file".into(),
                None,
                Rc::new(Term::app(global("File", "open_scoped"), v("path"))),
                Rc::new(Term::lam(
                    "_",
                    Term::app(global("File", "read_all"), v("file")),
                )),
            )),
        ),
    );
    let err = Checker::new(&decls)
        .infer_top(&closure_escape)
        .expect_err("closure using scoped File must not escape its scope");
    assert_eq!(err.rule, "Scope", "{err}");
    assert!(err.message.contains("FLICK-G002"), "{err}");

    // `scope s { Resource.acquire_release (task { make_conn "db" }) close_conn }`
    let raw_escape = Term::Scope(
        "s".into(),
        Rc::new(Term::apps(
            global("Resource", "acquire_release"),
            [
                Term::Task(Rc::new(Term::app(
                    global("App.Escape", "make_conn"),
                    Term::string("db"),
                ))),
                global("App.Escape", "close_conn"),
            ],
        )),
    );
    let err = Checker::new(&decls)
        .infer_top(&raw_escape)
        .expect_err("acquired opaque Raw must not escape its scope");
    assert_eq!(err.rule, "Scope", "{err}");
    assert!(err.message.contains("FLICK-G002"), "{err}");
}

/// Derived `Show` of types declared in an inline module (and nested inline
/// modules) prints the source constructor name, not the relocated internal name.
#[test]
fn derived_show_in_inline_modules_prints_source_constructor_names() {
    prints(
        r#"module App.Main exposing (main)

import Host
import Platform

module Points exposing (Spot(..), Kind(..), Tree(..)) =
  type Spot = Spot Int Int
    deriving Eq, Ord, Hash, Show

  type Kind = Empty | Named String | Wrapped Spot
    deriving Eq, Ord, Hash, Show

  type Tree a = Leaf | Node (Tree a) a (Tree a)
    deriving Eq, Ord, Hash, Show

module Outer exposing (deep_spot, deep_summary) =
  module Inner exposing (Spot(..), Method(..), Oops(..), Expr(..), Label, label) =
    type Spot = Spot Int Int
      deriving Eq, Ord, Hash, Show

    untagged type Method = Get = "GET" | Post = "POST"
      deriving Eq, Ord, Hash, Show

    type error Oops = Oops String
      deriving Eq, Ord, Hash, Show

    type Expr a =
      | IntLit Int : Expr Int
      | Lit a
      deriving Eq, Show

    opaque type alias Label = String
      deriving Eq, Ord, Hash, Show

    label : String -> Label
    let label s = s

  deep_spot : Inner.Spot
  let deep_spot = Inner.Spot 3 4

  deep_summary : Unit -> String
  let deep_summary () =
    show deep_spot
      ++ " | "
      ++ show Inner.Get
      ++ " | "
      ++ show (Inner.Oops "bad")
      ++ "\n"
      ++ show (Inner.IntLit 5)
      ++ " | "
      ++ show (Inner.Lit deep_spot)
      ++ " | "
      ++ show (Inner.label "ok")

main : Unit ->{Host.Console} Unit
let main () =
  let spot = Points.Spot 1 2
  let wrapped = Points.Wrapped spot
  let tree = Points.Node (Points.Node Points.Leaf spot Points.Leaf) (Points.Spot 3 4) Points.Leaf
  Platform.stdout_line (show spot ++ " | " ++ show Points.Empty ++ " | " ++ show wrapped)
  Platform.stdout_line (show tree)
  Platform.stdout_line (show (spot == Points.Spot 1 2, compare Points.Empty wrapped, hash spot == hash (Points.Spot 1 2)))
  Platform.stdout_line (show Outer.deep_spot)
  Platform.stdout_line (Outer.deep_summary ())
"#,
        "Spot 1 2 | Empty | Wrapped (Spot 1 2)\nNode (Node Leaf (Spot 1 2) Leaf) (Spot 3 4) Leaf\n(true, LT, true)\nSpot 3 4\nSpot 3 4 | Get | Oops \"bad\"\nIntLit 5 | Lit (Spot 3 4) | \"ok\"\n",
    );
}

/// A resumption forwarded through a top-level alias of `identity` inside a
/// `loop` keeps the loop completion protocol (#1710).
#[test]
fn resumption_through_top_level_identity_alias_in_loop() {
    prints(
        r"module App.Main exposing (main)

import Host
import Platform

effect Select =
  control select : Unit ->{} Int

keep : a -> a
let keep = identity

forwarded_exit : Unit ->{} Int
let forwarded_exit () =
  loop {
    try
      let n = Select.select ()
      break n
    with
    | Select.select () ->
      let again = keep resume
      again 19
  }

main : Unit ->{Host.Console} Unit
let main () =
  Platform.stdout_line (show (forwarded_exit ()))
",
        "19\n",
    );
}

/// Resumptions forwarded through chained top-level aliases, T097 partial
/// applications, pipes, and instance methods inside a `loop` keep left-to-right
/// evaluation and the loop completion protocol.
#[test]
fn resumption_through_chained_aliases_and_partial_application_in_loop() {
    prints(
        r#"module App.Main exposing (main)

import Host
import Platform

effect Select =
  control select : Unit ->{Host.Console} Int

keep : a -> a
let keep = identity

keep2 : a -> a
let keep2 = keep

keep_runtime : a ->{} a
let keep_runtime = keep2

keep_after : a -> b -> c -> b
let keep_after first continuation last =
  ignore (first, last)
  continuation

keep_first : b -> c -> b
let keep_first = keep_after (-1)

keep_tagged : b -> c -> b
let keep_tagged = keep_after (Some (1, { label = "ok" }))

class Runner a =
  run_select : a ->{Host.Console} Int

instance Runner Unit =
  let run_select () =
    let a =
      loop {
        try
          let n = Select.select ()
          break n
        with
        | Select.select () ->
          let again = keep_runtime resume
          again 19
      }
    let b =
      loop {
        try
          let n = Select.select ()
          break n
        with
        | Select.select () -> keep resume 20
      }
    let c =
      loop {
        try
          let n = Select.select ()
          break n
        with
        | Select.select () ->
          let partial = keep_tagged resume
          let again = partial 2
          again 21
      }
    let d =
      loop {
        try
          let n = Select.select ()
          break n
        with
        | Select.select () -> keep_first resume 2 22
      }
    let e =
      loop {
        try
          let n = Select.select ()
          break n
        with
        | Select.select () ->
          (scope {
            Platform.stdout_line "arg"
            23
          })
          |> (keep_first resume (scope {
            Platform.stdout_line "last"
            2
          }))
      }
    a + b + c + d + e

main : Unit ->{Host.Console} Unit
let main () =
  Platform.stdout_line (show (run_select ()))
"#,
        "arg\nlast\n105\n",
    );
}

/// `map2`'s callback bounds its input by a row of its own (#658), which an
/// inline callback keeps out of `fold_right`'s still open types: the
/// handbook's `sequence_m` types as its named, signed `step` does (#2354).
#[test]
fn an_inline_map2_callback_types_as_its_named_form() {
    prints(
        r#"module App.Main exposing (main)

import Host
import Platform

step : Applicative m => m a -> m (List a) -> m (List a)
let step action acc = map2 (fun x xs -> List.append [x] xs) action acc

named_step : Applicative m => List (m a) -> m (List a)
let named_step = List.fold_right step (pure []) _

sequence_m : Applicative m => List (m a) -> m (List a)
let sequence_m =
  List.fold_right (fun action acc -> map2 (fun x xs -> List.append [x] xs) action acc) (pure []) _

main : Unit ->{Host.Console} Unit
let main () =
  let named = show (named_step [Some 1, Some 2])
  let inline = show (sequence_m [Some 1, Some 2])
  let missing = show (sequence_m [Some 1, None])
  Platform.stdout_line (named ++ " " ++ inline ++ " " ++ missing)
"#,
        "Some [1, 2] Some [1, 2] None\n",
    );
}

/// A task over a parameter's capture row registered with the owner of a
/// `scope` of the body (`Vm.Graphics.read_buffer`): the caller keeps the
/// captures of the signature live for the whole call, so they outlive any
/// `scope` opened inside its body (regions §2.4), in both top-level and
/// outer local signatures. A local signature written inside `scope s` gets
/// no such rule: `start` could be called inside a `scope` nested in `s`
/// with a buffer of that `scope`, so both `flick-core` and the model reject
/// it with `FLICK-G003`.
#[test]
fn a_signature_capture_outlives_a_scope_of_its_body() {
    let prelude = r#"module App.Repro exposing (..)

import Resource

type Buffer
type Readback

raw_one : Buffer^b -> Int ->{IO} Readback
foreign effect raw_one from "./g.js" "one"
  retention call

cancel : Readback ->{IO} Unit
foreign effect cancel from "./g.js" "cancel"

poll : Readback^c ->{IO} Int
foreign effect poll from "./g.js" "poll"
  retention call

open_buffer : Int ->{IO} Buffer
foreign effect open_buffer from "./g.js" "open"

close_buffer : Buffer^b ->{IO} Unit
foreign effect close_buffer from "./g.js" "close"
  retention call
"#;
    let modules = run::compile_source(&format!(
        r"{prelude}
read : Buffer^b -> Int ->{{IO, Async}} Int
let read buffer n = scope {{
  let req = Resource.make (task {{ raw_one buffer n }}) (fun r _ -> cancel r)
  poll req
}}

local : Buffer -> Int ->{{IO, Async}} Int
let local buffer n =
  helper : Buffer^d ->{{IO, Async}} Int
  let helper b = scope {{
    let req = Resource.make (task {{ raw_one b n }}) (fun r _ -> cancel r)
    poll req
  }}
  helper buffer
"
    ))
    .expect("flick-core accepts top-level and outer local signatures");
    let program = run::program(&modules);
    let errors: Vec<String> = run::check(&modules, &program)
        .into_iter()
        .filter(|e| !e.contains("(Translation)"))
        .collect();
    assert!(errors.is_empty(), "{errors:?}");

    let err = run::compile_source(&format!(
        r"{prelude}
read_local : Int ->{{IO, Async}} Int
let read_local n = scope s {{
  start : Buffer^c ->{{IO, Async, Scope s}} Readback^{{s}}
  let start b = Resource.make (task {{ raw_one b n }}) (fun _ _ -> close_buffer b)
  poll (start (open_buffer n))
}}
"
    ))
    .err()
    .expect("flick-core rejects local signature inside scope s");
    assert!(err.contains("FLICK-G003"), "{err}");
}

/// The argument of `Twice` doubles on each level, so a derivation of a
/// capability has to stop before the types fill the memory.
#[test]
fn a_type_that_grows_on_each_level_is_checked() {
    prints(
        r"module App.Main exposing (main)

import Host
import Platform

type Twice a = Last a | Next (Twice (a, a))

is_last : Twice a -> Bool
let is_last twice =
  match twice with
  | Last _ -> true
  | Next _ -> false

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line (show (is_last (Next (Last (1, 2)))))
",
        "false\n",
    );
}

/// A step in a block of a callback on the region of the callback's argument,
/// which the call gives later: the step is not one of the inner block, and
/// the argument lives as long as the outer one.
#[test]
fn a_step_waits_for_the_region_of_its_handle() {
    prints(
        r"module App.Main exposing (main)

import Host
import Platform

type alias Counter = { mut value : Int }

counter : Int ->{mut s} Local s Counter
let counter n = { value = n }

add : Local s Counter -> Int ->{mut s} Unit
let add c n = c.value = c.value + n

given : (a ->{r} Unit) -> a ->{r} Unit
let given f x = f x

inside : Unit -> Int
let inside () = mut {
  let c = counter 1
  given
    (fun e ->
      let sum = mut {
        let d = counter 2
        List.each (add d) [1]
        List.each (add e) [4]
        d.value
      }
      add e sum
    )
    c
  c.value
}

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line (show (inside ()))
",
        "8\n",
    );
}
