//! Calls of services and errors in code that is read, not run: each handler
//! answers as it does in the program.

use flick_core::diagnostics::Severity;
use flick_core::project::{self, Descriptions};
use flick_core::source::{FileId, SourceMap};
use flick_ir::{Lit, Span};
use flick_spec::{Reader, Term};

use crate::machines::{compiled, project_of};
use crate::specs::line;
use crate::systems::client;

fn read<T>(module: &str, ask: impl FnOnce(&mut Reader<'_>, &SourceMap) -> T) -> T {
    let mut sources = SourceMap::default();
    let compilation = compiled(&[("Calls", module)], &mut sources);
    let code = Descriptions::new(&compilation.modules);
    ask(&mut code.reader(), &sources)
}

fn nowhere() -> Span {
    Span {
        file: FileId::new(0),
        start: 0,
        end: 0,
    }
}

#[test]
fn code_that_is_read_gives_what_the_program_prints() {
    gives(
        include_str!("../../../tests/run/effect/handled_pure.fl"),
        include_str!("../../../tests/run/effect/handled_pure.stdout"),
    );
}

#[test]
fn local_state_is_read_as_the_program_writes_it() {
    gives(
        include_str!("../../../tests/run/effect/handled_state.fl"),
        include_str!("../../../tests/run/effect/handled_state.stdout"),
    );
}

/// `shown` of a program is a list of lines, or of names with numbers, which it
/// prints.
pub fn gives(module: &str, printed: &str) {
    let module = module.replace("module Main", "module App.Calls");
    let shown = read(&module, |reader, _| {
        reader.global("App.Calls", "shown", nowhere())
    });
    let Term::List(shown) = shown else {
        panic!("a list: {shown}");
    };
    let line = |of: &Term| match of {
        Term::Tuple(parts) => match &parts[..] {
            [Term::Lit(Lit::String(name)), Term::Lit(Lit::Int(n))] => format!("{name} {n}\n"),
            _ => panic!("a name with a number: {of}"),
        },
        Term::Lit(Lit::String(line)) => format!("{line}\n"),
        _ => panic!("a line: {of}"),
    };
    assert_eq!(shown.iter().map(line).collect::<String>(), printed);
}

const UNKNOWN: &str = "module App.Calls exposing (..)

import Clock

type error Lost = Lost Int

service Wire =
  receive : Unit -> Int

effect Ask =
  control ask : Unit -> Int

resumed : Int
let resumed =
  try Ask.ask () + 1 with
  | Ask.ask () -> resume 1

// the caller knows whether it fails
either : Bool -> Int
let either fails =
  try if fails then Fail.fail (Lost 1) else 2 with
  | Lost n -> n

guarded : Bool -> Bool
let guarded fails =
  try fails && Fail.fail (Lost 1) with
  | Lost _ -> true

received : Unit ->{Wire} Int
let received () = Wire.receive () + 1

host : Int -> Int
foreign pure host from \"node:os\" \"totalmem\"

// the host may never come back, so nobody knows that the error comes
late : Int
let late =
  try
    ignore (host 1)
    Fail.fail (Lost 1)
  with
  | Lost n -> n

inside : Int
let inside =
  try Fail.fail (Lost (try Wire.receive () with | Wire.receive () -> host 2)) with
  | Lost _ -> 3

type alias Held = { mut n : Int }

written : Bool -> Int
let written once = mut {
  let held : Local s Held = { n = 1 }
  if once then held.n = 2
  let of_its_own = mut {
    let other : Local t Held = { n = 1 }
    if once then other.n = 2 else other.n = 3
    other.n
  }
  held.n + of_its_own
}

picked : Bool -> Int
let picked first = mut {
  let left : Local s Held = { n = 1 }
  let right : Local s Held = { n = 2 }
  let held = if first then left else right
  held.n
}
";

#[test]
fn what_no_handler_settles_stays_unknown_at_its_place() {
    let said = read(UNKNOWN, |reader, sources| {
        let mut said = |name: &str, given: Option<Term>| {
            let of = reader.global("App.Calls", name, nowhere());
            let term = given.map_or_else(
                || of.clone(),
                |given| reader.value(&of, vec![given], nowhere()),
            );
            let why = term.unknown().expect("unknown code");
            let at = why.at.0.filter(|at| at.file != nowhere().file);
            let line = at.map_or_else(String::new, |_| line(sources, &why.at));
            format!("{name}: {} | {line}", why.what)
        };
        let state = || Some(Term::Given(flick_spec::Given::State));
        [
            said("resumed", None),
            said("either", state()),
            said("guarded", state()),
            said("received", Some(Term::Tuple(Vec::new()))),
            said("late", None),
            said("inside", None),
            said("written", state()),
            said("picked", state()),
        ]
    });
    let one_branch = "an error that only one branch raises | ";
    let expected = [
        "resumed: `App.Calls.Ask.ask`, whose arm says how the code goes on | try Ask.ask () + 1 with",
        &format!("either: `App.Calls.either`, which has {one_branch}"),
        &format!("guarded: `App.Calls.guarded`, which has {one_branch}"),
        "received: `App.Calls.received`, which has `App.Calls.Wire.receive`, which nothing here answers | ",
        "late: `App.Calls.host`, code of the host | ignore (host 1)",
        "inside: `App.Calls.host`, code of the host | try Fail.fail (Lost (try Wire.receive () with | Wire.receive () -> host 2)) with",
        "written: `App.Calls.written`, which has a write that only one branch makes | ",
        "picked: `App.Calls.picked`, which has local state that one branch chooses | ",
    ];
    assert_eq!(said, expected);
}

const LISTS: &str = "module App.Calls exposing (..)

import List

known : List Int
let known = [3, 1, 2]

without : Int -> List Int -> List Int
let rec without n items =
  match items with
  | [] -> []
  | [one, ...rest] -> if one == n then rest else [one] ++ without n rest

shown : (List (List Int), List (Option Int), List Bool, List Int)
let shown = (
  [
    List.map (+ 1) known,
    List.filter (> 1) known,
    List.take 2 known,
    List.drop 2 known,
    List.reverse known,
    without 1 known,
  ],
  [List.find (== 2) known, List.find (== 5) known, List.at 1 known, List.at 3 known],
  [List.any (== 2) known, List.all (> 1) known],
  [List.length known, List.fold_left (fun sum n -> sum * 10 + n) 0 known, long 24],
)

// what a list may have for the reader to go through it
long : Int -> Int
let long n = List.fold_left (+) 0 (List.range 0 n)

endless : Int
let endless = List.length (List.range 0 1000000000)

rising : Int -> Int
let rec rising n = rising (n + 1)

risen : Int
let risen = rising 0
";

/// The library goes through a list with functions that call themselves.
#[test]
fn a_known_list_is_gone_through_to_its_end() {
    read(LISTS, |reader, _| {
        let mut shown = |name| reader.global("App.Calls", name, nowhere()).to_string();
        let lists = "[[4, 2, 3], [3, 2], [3, 1], [2], [2, 1, 3], [3, 2]]";
        let items = "[Some 2, None, Some 1, None]";
        assert_eq!(
            shown("shown"),
            format!("({lists}, {items}, [true, false], [3, 312, 276])")
        );
        for name in ["endless", "risen"] {
            let what = shown(name);
            assert!(what.contains("more code than one reading takes"), "{what}");
        }
    });
}

/// What a claim about a system is of: its code with the arms that answer it.
#[test]
fn a_system_that_calls_a_service_has_a_digest_of_its_handlers_too() {
    let [upload, (_, client)] = client();
    let rules = "module App.Rules exposing (..)

import App.Client as Client
import App.Upload as Upload
import Machine.Spec exposing (plugin spec)

spec Rules for Upload {
  adapter Client.volatile
}
";
    let digest = |client: &str| {
        let mut sources = SourceMap::default();
        let modules = [("Upload", &*upload.1), ("Client", client), ("Rules", rules)];
        let compilation = compiled(&modules, &mut sources);
        let found = Descriptions::new(&compilation.modules).specs();
        let system = found[0].system.as_ref().expect("a system");
        system.digest.clone().expect("a digest")
    };
    let changed = |from: &str, to: &str| {
        assert!(client.contains(from), "{from}");
        digest(&client.replace(from, to))
    };
    let first = digest(&client);
    assert_eq!(first, digest(&client));
    let arm = "| Wire.receive () -> packet";
    let other = changed(arm, "| Wire.receive () -> Packet 1 CommitRejected");
    // code of the host that the reader knows has an address too
    let whole = "whole : Packet -> Packet
let whole packet =
  try if List.length [1] > 3 then Fail.fail Torn else packet with
  | Torn -> packet

type error Torn = Torn

input : ";
    let known =
        client
            .replacen("input : ", whole, 1)
            .replacen("import ", "import List\nimport ", 1);
    let known = digest(&known.replace(arm, "| Wire.receive () -> whole packet"));
    assert_ne!(first, other);
    assert_ne!(first, known);
}

/// The code that a check goes through is typed as the rest of the program.
#[test]
fn a_client_says_which_service_it_calls() {
    let [(_, upload), (_, client)] = client();
    let row = "Int ->{Wire} Receipt";
    assert!(client.contains(row));
    let silent = client.replace(row, "Int -> Receipt");
    let mut sources = SourceMap::default();
    let (host, project, roots) =
        project_of(&[("Upload", &upload), ("Client", &silent)], &mut sources);
    let (diagnostics, _) = project::compile(&host, &mut sources, Some(&project), &roots);
    let errors = diagnostics.iter().filter(|d| d.severity == Severity::Error);
    let codes: Vec<_> = errors.map(|d| d.code.to_string()).collect();
    assert_eq!(codes, ["FLICK-E001"]);
}
