//! Contracts of functions whose helpers use data types that the functions
//! themselves do not name.

use std::collections::BTreeMap;
use std::rc::Rc;

use super::definitions::{contracted, defined_of, main_with};
use super::{host, roots};
use crate::ir::lang_types;
use crate::logic::contract::{ContractFailure, Term, TermKind, admit_term_ctors};
use crate::logic::{Ctor, Data, Ty};
use crate::source::{FileId, Span};

const LOW: &str = "/p/src/App/Low.fl";

/// What became of the contract of `f` in `App.Main`, beside `App.Low`.
fn verdict(main: &str, low: &str) -> Result<(), ContractFailure> {
    let host = host(main);
    host.write(LOW, low);
    let found = defined_of(&host, &[&roots()[..], &[LOW.into()]].concat());
    let contract = found.contract("App.Main", "f").expect("a contract");
    let verdict = contract.verdict.clone().expect("a verdict");
    verdict.map(|warning| assert_eq!(warning, None))
}

fn main_of(helpers: &str, promise: &str, body: &str) -> String {
    let f = contracted("f", &[&format!("ensure (fun r -> {promise})")], body);
    let import = |module: &str| {
        let called = [helpers, body].concat().contains(&format!("{module}."));
        if called {
            format!("import {module}\n")
        } else {
            String::new()
        }
    };
    let imports = [import("App.Low"), import("Option")].concat();
    main_with("f", &format!("{imports}\n{helpers}\n{f}"))
}

const UNUSED: &str = "module App.Low exposing (one)\n\none : Int\nlet one = 1\n";

#[test]
fn a_helper_may_use_a_type_that_the_function_does_not_name() {
    let state = "\
type State = Low | Fine

state : Int -> State
let state n = if n < 0 then Low else Fine

raised : Int -> Int
let raised n =
  match state n with
  | Low -> 0
  | Fine -> n
";
    // with parameters, a tuple, `Unit` and a type of the library in the fields
    let nested = "\
type Pair a = Pair a (Option a, Bool)

type Held = Nothing | Held (Pair Int) Unit

held : Int -> Held
let held n = if n < 0 then Nothing else Held (Pair n (Some n, true)) ()

raised : Int -> Int
let raised n =
  match held n with
  | Held (Pair m (Some _, true)) () -> m
  | _ -> 0
";
    let library = "\
positive : Int -> Option Int
let positive n = if n < 0 then None else Some n

raised : Int -> Int
let raised n = Option.with_default 0 (positive n)
";
    for helpers in [state, nested, library] {
        let main = |promise| main_of(helpers, promise, "raised n");
        let proved = verdict(&main("0 <= r && n <= r"), UNUSED);
        assert_eq!(proved, Ok(()), "{helpers}");
        let wrong = verdict(&main("r == n"), UNUSED);
        assert!(
            matches!(wrong, Err(ContractFailure::Postcondition { .. })),
            "{helpers}{wrong:?}"
        );
    }
}

#[test]
fn a_type_of_another_module_is_not_the_one_of_the_same_name_here() {
    let low = "\
module App.Low exposing (raised)

type State = Fine Int | Low | Lost

state : Int -> State
let state n = if n < 0 then Low else Fine n

raised : Int -> Int
let raised n =
  match state n with
  | Fine m -> m
  | _ -> 0
";
    let own = "\
type State = Low | Fine

state : Int -> State
let state n = if n < 10 then Low else Fine
";
    // the function names its own type, and only a helper of each module both
    let named = "match state n with\n  | Low -> App.Low.raised n\n  | Fine -> n";
    let helper =
        "size : Int -> Int\nlet size n =\n  match state n with\n  | Low -> 0\n  | Fine -> 10\n";
    let through = "if size n == 0 then App.Low.raised n else n";
    for (helpers, body) in [
        (own.to_owned(), named),
        (format!("{own}\n{helper}"), through),
    ] {
        let of = |promise| verdict(&main_of(&helpers, promise, body), low);
        assert_eq!(of("0 <= r && n <= r"), Ok(()), "{body}");
        let wrong = of("r == n");
        assert!(
            matches!(wrong, Err(ContractFailure::Postcondition { .. })),
            "{body}: {wrong:?}"
        );
    }
}

#[test]
fn a_type_that_the_domain_does_not_have_is_refused_in_a_helper_too() {
    let uses = |what: &str| {
        format!("a helper uses `Kept`, which has a constructor {what}: outside the domain")
    };
    for (declared, made, why) in [
        (
            "type Kept = End | Link Int Kept",
            "Link n End",
            "`Kept` is recursive; recursion is outside the domain".to_owned(),
        ),
        (
            "type Kept = Kept Float",
            "Kept 1.5",
            "`Float` is outside the domain".to_owned(),
        ),
        (
            "type Kept = Kept (Int -> Int)",
            "Kept (fun x -> x)",
            "function-typed values are outside the domain".to_owned(),
        ),
        (
            "type Kept a =\n  | Of Int : Kept Int\n  | Other : Kept Bool",
            "Of n",
            uses("with a result type of its own"),
        ),
        (
            "type Kept =\n  | Of a : Kept",
            "Of n",
            uses("that hides a type"),
        ),
    ] {
        let helpers = format!(
            "{declared}\n\nraised : Int -> Int\nlet raised n =\n  let _ = ({made}, n)\n  0\n"
        );
        match verdict(&main_of(&helpers, "0 <= r", "raised n"), UNUSED) {
            Err(ContractFailure::Refused(refused)) => assert_eq!(refused.why, why, "{declared}"),
            other => panic!("{declared}: {other:?}"),
        }
    }
}

#[test]
fn the_ir_declares_a_type_as_the_checker_does() {
    let types = "\
type Light = Red | Green | Blue

type Swapped a b = Swapped b a | Same a

type alias Point = (Int, Bool)

type Held = Held (Swapped Int Light) Point (Option Unit) | Bare

type Chain = End | Link Int Chain

type Even = Zero | After Odd

type Odd = Next Even Light

type Tree a = Leaf | Node a (List (Tree a))

type Refused = Refused Float (Int -> Bool) String { size : Int }
";
    let names = [
        "Light",
        "Swapped a b",
        "Held",
        "Chain",
        "Even",
        "Odd",
        "Tree a",
        "Refused",
        "Result a b",
    ];
    let functions: Vec<String> = (names.iter().enumerate())
        .map(|(at, name)| format!("f{at} : {name} -> Int\nlet f{at} _ = 0\n"))
        .collect();
    let main = format!(
        "module App.Main exposing (..)\n\n{types}\n{}",
        functions.join("\n")
    );
    let found = defined_of(&host(&main), &roots());
    let lang = lang_types();
    let unit = &lang.unit;
    for (at, name) in names.iter().enumerate() {
        let function = found.function("App.Main", &format!("f{at}"));
        let info = &function.expect("a function").info;
        let Ty::Data {
            module, name: ty, ..
        } = &info.params[0]
        else {
            panic!("{name}: {:?}", info.params);
        };
        let of_checker = info.data.get(&(module.clone(), ty.clone())).expect(name);
        let made = Term::new(
            TermKind::Con(Rc::new(Ctor {
                module: module.clone(),
                ty: ty.clone(),
                name: of_checker.constructors[0].0.clone(),
                arity: 0,
            })),
            Span::new(FileId::default(), 0, 0),
        );
        let mut of_ir = Data::new();
        // it is filled also where the domain refuses the type
        let _ = admit_term_ctors(&made, &mut of_ir, &found, &lang);
        let all = |data: &Data| -> BTreeMap<_, _> {
            let all = data.iter().filter(|(key, _)| *key != unit);
            all.map(|(key, declared)| (key.clone(), declared.clone()))
                .collect()
        };
        assert_eq!(all(&of_ir), all(&info.data), "{name}");
    }
}
