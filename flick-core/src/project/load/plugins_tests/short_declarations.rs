//! `[lint] short-functions` on whole declarations (FLICK-T097): a private
//! declaration written in its shorter form leaves the module's interface,
//! with the summaries of its exports, and its TypeScript declarations as
//! they were, and a declaration the rewrite cannot keep is not rewritten.

use std::path::PathBuf;

use super::{check, host, library};
use crate::build;
use crate::codegen::ts::{Projection, declaration_file};
use crate::diagnostics::{Diagnostic, codes};
use crate::iface::{self, Interface};
use crate::ir::tests::check_text_at;
use crate::source::SourceMap;
use crate::types::{self, ShortFunctions, Thresholds};

/// Exports that call private helpers, each with a shorter form: a
/// section, a reference, a partial application and an application hole.
const LONG: &str = "module App.Main exposing (total, measured, lengths, shout)

import String
import List
import Host
import Platform

/// One more.
inc : Int -> Int
let inc x = x + 1

add : Int -> Int -> Int
let add a b = a + b

add_two : Int -> Int
let add_two x = add 2 x

measure : String -> Int
let measure s = String.length s

lengths_of : List String -> List Int
let lengths_of xs = List.map measure xs

say : String ->{Host.Console} Unit
let say line = Platform.stdout_line line

total : Int -> Int
let total n = inc (add_two n)

measured : String -> Int
let measured s = measure s

lengths : List String -> List Int
let lengths xs = lengths_of xs

shout : String ->{Host.Console} Unit
let shout line = say (line ++ \"!\")
";

fn diagnostics(source: &str, level: ShortFunctions) -> Vec<Diagnostic> {
    let mut sources = SourceMap::default();
    let mut project = library(&mut sources);
    project.config.thresholds = Thresholds {
        short_functions: level,
        ..Thresholds::default()
    };
    check(
        &host(source),
        &mut sources,
        Some(&project),
        &[PathBuf::from("/p/src/App/Main.fl")],
    )
}

/// `source` after the safe fixes of its T097 reports, pass after pass, as
/// `flick check --fix` applies them.
fn shortened(source: &str) -> String {
    let mut out = source.to_owned();
    for _ in 0..5 {
        let found = diagnostics(&out, ShortFunctions::Require);
        let mut edits: Vec<_> = (found.iter())
            .filter(|d| d.code == codes::T097)
            .flat_map(|d| d.fixes.iter().filter(|f| f.safe).flat_map(|f| &f.edits))
            .collect();
        if edits.is_empty() {
            return out;
        }
        edits.sort_by_key(|e| e.span.start);
        for edit in edits.iter().rev() {
            let range = edit.span.start as usize..edit.span.end as usize;
            out.replace_range(range, &edit.replacement);
        }
    }
    out
}

/// What importers see of the module: its interface's fingerprint, which
/// leaves out where declarations are written, and its `.d.ts`.
fn published(source: &str) -> (String, String) {
    let thresholds = Thresholds {
        short_functions: ShortFunctions::Warn,
        ..Thresholds::default()
    };
    let (ir, interface) =
        check_text_at("App.Main", source, types::builtins(), thresholds).expect("checks");
    let built = build::interface(&ir, &interface, None, &[], &|_| None).expect("publishable");
    let own = interface.clone();
    let lookup = move |m: &str| -> Option<Interface> {
        if m == own.module {
            return Some(own.clone());
        }
        types::builtins().iter().find(|i| i.module == m).cloned()
    };
    let package = |_: &str| Some("@acme/calc".to_owned());
    let projection = Projection::new("App.Main", &lookup, &package);
    let (dts, refused) = declaration_file(&projection, &interface, &|m: &str| m.to_owned());
    assert!(refused.is_empty(), "{refused:?}");
    (iface::fingerprint(&built).expect("publishable"), dts)
}

#[test]
fn shortened_private_declarations_keep_the_interface_and_its_declarations() {
    let short = shortened(LONG);
    for form in [
        "/// One more.\ninc : Int -> Int\nlet inc = (+ 1)\n",
        "let add = (+)\n",
        "let add_two = add 2\n",
        "let measure = String.length\n",
        "let lengths_of = List.map measure _\n",
        "let say = Platform.stdout_line\n",
        // exposed declarations keep their parameters
        "let measured s = measure s\n",
        "let lengths xs = lengths_of xs\n",
    ] {
        assert!(short.contains(form), "{form} in:\n{short}");
    }
    assert!(
        diagnostics(&short, ShortFunctions::Require)
            .iter()
            .all(|d| d.code != codes::T097),
        "{short}"
    );
    assert_eq!(published(&short), published(LONG));
}

#[test]
fn a_declaration_the_rewrite_cannot_keep_stays_as_written() {
    let module = |body: &str| {
        format!("module App.Main exposing (main)\n\n{body}main : Unit -> Int\nlet main () = 0\n")
    };
    for kept in [
        // a native body, a contract on a named parameter, an inner comment
        "twice : Int -> Int\nlet twice x = x * 2\n  @native \"./twice.mjs\" \"twice\" when js\n\n",
        "inc : Int -> Int\nlet inc x\nwhere\n  require (x > 0)\n=\n  x + 1\n\n",
        "inc : Int -> Int\nlet inc x = x /* one more */ + 1\n\n",
    ] {
        let source = module(kept);
        assert_eq!(shortened(&source), source);
    }
    // without a signature an exported declaration asks for one, in either form
    let unsigned = "module App.Main exposing (main, negate)\n\nnegate_all : List Int -> List Int\nlet negate_all xs = List.map negate xs\n\nlet negate x = 0 - x\n\nmain : Unit -> Int\nlet main () = 0\n";
    let short = shortened(unsigned);
    assert_ne!(short, unsigned);
    let t004 = |s: &str| {
        (diagnostics(s, ShortFunctions::Warn).iter())
            .filter(|d| d.code == codes::T004)
            .count()
    };
    assert_eq!(t004(&short), t004(unsigned));
    assert_eq!(t004(unsigned), 1);
}

/// A class method and a service operation are named alone, since each finds
/// its instance or its service only when called. A function of another
/// module is applied to fewer arguments than its definition names, as the
/// interface records them, and so is one of this module given a function
/// written there. An argument that a call computes keeps the hole, so that
/// it is computed at each call.
#[test]
fn methods_operations_and_imported_functions_take_their_shorter_forms() {
    let module = |body: &str| {
        format!(
            "module App.Main exposing (main)\n\nimport Int\nimport List\nimport Option\n\nservice Greeter =\n  greet : String ->{{}} String\n\n{body}main : Unit -> Int\nlet main () = 0\n"
        )
    };
    for (written, short) in [
        (
            "render : Int -> String\nlet render x = show x\n\n",
            "let render = show\n",
        ),
        (
            "speak : String ->{Greeter} String\nlet speak name = Greeter.greet name\n\n",
            "let speak = Greeter.greet\n",
        ),
        (
            "count : Option Int -> Int\nlet count o = Option.with_default 0 o\n\n",
            "let count = Option.with_default 0\n",
        ),
        (
            "keep : (Int -> Bool) -> List Int -> List Int\nlet keep p xs = if List.any p xs then xs else []\n\nadults : List Int -> List Int\nlet adults xs = keep (>= 18) xs\n\n",
            "let adults = keep (>= 18)\n",
        ),
        (
            "timed : Int -> Int\nlet timed x = Int.max (List.length [1, 2]) x\n\n",
            "let timed = Int.max (List.length [1, 2]) _\n",
        ),
        // an argument keeps the hole: the type expected there may check a
        // method apart from a `fun`, as `Pool.use` does with its region
        (
            "labels : List Int -> List String\nlet labels xs = List.map (fun x -> show x) xs\n\n",
            "List.map (show _)",
        ),
    ] {
        let short_source = shortened(&module(written));
        assert!(short_source.contains(short), "{short} in:\n{short_source}");
    }
    // the interface records the parameters a definition names, and none of
    // a value that is a function
    let source = "module App.Main exposing (two, none)\n\ntwo : Int -> Int -> Int\nlet two a b = a + b\n\nnone : Int -> Int -> Int\nlet none = (+)\n";
    let (_, interface) =
        check_text_at("App.Main", source, types::builtins(), Thresholds::default())
            .expect("checks");
    assert_eq!(interface.params, [("two".to_owned(), 2)]);
}
