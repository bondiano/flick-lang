//! A named function lent a value by a loan or a lease is judged as its eta
//! expansion is (`docs/formal/regions.md`, "A named callback is its eta
//! expansion"): it may give back a copy, and not what it was lent.
//! flick-core lowers no module with errors, so each call is written here as
//! the model's term and checked against a signature flick-core accepted.

use std::fmt::Write as _;

use flick_model::check::Checker;
use flick_model::run;
use flick_model::syntax::{Lit, Path, Term};

const CALLBACKS: &str = r"module Callbacks exposing (..)

import Arena
import Buffer exposing (RangeError)
import Buffer.Local as LocalBuffer
import Buffer.Range as Range exposing (Range)
import BufferPool exposing (Lease, Slot)
import Ref
import Resource exposing (Resource)
import ScopedRef exposing (ScopedRef)

type Box a = Box a

first : Range u a ->{mut u} Option a
let first range = Range.get range 0

pass : Range u a ->{mut u} Range u a
let pass range =
  ignore (Range.get range 0)
  range

wrap : Range u a ->{mut u} Box (Range u a)
let wrap range =
  ignore (Range.get range 0)
  Box range

later : Range u a ->{mut u} (Unit ->{mut u} Option a)
let later range =
  ignore (Range.get range 0)
  fun () -> Range.get range 0

all : Slot u n a ->{mut u} List a
let all slot = BufferPool.copy_out slot

prepared : Once (forall (u : Region). Slot u n a ->{mut u} List a)
let prepared = all

slot_pass : Slot u n a ->{mut u} Slot u n a
let slot_pass slot =
  ignore (BufferPool.copy_out slot)
  slot

read : (Ref Int)^c ->{IO} Int
let read cell = Ref.get cell

read_bare : Ref Int ->{IO} Int
let read_bare cell = Ref.get cell

cell_pass : Ref Int ->{IO} Ref Int
let cell_pass cell =
  ignore (Ref.get cell)
  cell

cell_keep : Ref Int -> Ref Int
let cell_keep cell = cell
";

/// A callback, what it gives back, and whether that may leave the loan.
type Callback = (&'static str, &'static str, bool);

const RANGES: &[Callback] = &[
    ("first", "Option a", true),
    ("pass", "Range r a", false),
    ("wrap", "Box (Range r a)", false),
    ("later", "Unit ->{mut r} Option a", false),
];
const SLOTS: &[Callback] = &[
    ("all", "List a", true),
    ("prepared", "List a", true),
    ("slot_pass", "Slot r n a", false),
];
const CELLS: &[Callback] = &[
    ("read", "Int", true),
    ("read_bare", "Int", false),
    ("cell_pass", "Ref Int", false),
    ("cell_keep", "Ref Int", false),
];

/// Each function that lends, the owner it takes, its row and its callbacks.
/// A `lend` also takes the two ends of a range, and may fail on them.
const LENDERS: [(&str, &str, &str, &str, &[Callback]); 6] = [
    (
        "Buffer.Local",
        "lend",
        "LocalBuffer.Mutable s m n a",
        "mut s",
        RANGES,
    ),
    (
        "Arena",
        "lend",
        "Arena.Buffer s m n a",
        "State, Scope s",
        RANGES,
    ),
    ("BufferPool", "lend", "Slot s n a", "mut s", RANGES),
    ("BufferPool", "borrow", "Lease s m n a", "State", SLOTS),
    ("ScopedRef", "use", "ScopedRef s (Ref Int)", "IO", CELLS),
    (
        "Resource",
        "use",
        "Resource s e (Ref Int)",
        "IO, State; e",
        CELLS,
    ),
];

fn global(module: &str, name: &str) -> Term {
    Term::Global(Path::new(module, name))
}

#[test]
fn the_model_judges_a_named_callback_as_its_eta_expansion() {
    let mut source = CALLBACKS.to_owned();
    for (at, (_, lend, owner, row, callbacks)) in LENDERS.iter().enumerate() {
        for (name, given, _) in *callbacks {
            let result = match *lend {
                "lend" => format!("Result RangeError ({given})"),
                _ => (*given).to_owned(),
            };
            // a lease is linear: it must be given back
            let owned = if *lend == "borrow" {
                "BufferPool.release owner"
            } else {
                "ignore owner"
            };
            write!(
                source,
                "\nlent{at}_{name} : {owner} -> ({result}) ->{{{row}}} {result}\n\
                 let lent{at}_{name} owner x =\n  {owned}\n  x\n"
            )
            .expect("a `String` takes the text");
        }
    }
    let modules = run::compile_source(&source).expect("flick-core accepts the signatures");
    let decls = run::decls(&modules);
    for (at, (module, lend, _, _, callbacks)) in LENDERS.iter().enumerate() {
        for (name, _, leaves) in *callbacks {
            let named = global("Callbacks", name);
            let eta = Term::lam("r", Term::app(named.clone(), Term::Var("r".into())));
            for (form, callback) in [("named", named), ("eta", eta)] {
                let mut args = vec![Term::Var("owner".into())];
                if *lend == "lend" {
                    args.extend([0, 1].map(|n| Term::Lit(Lit::Int(n))));
                }
                args.push(callback);
                let call = Term::apps(global(module, lend), args);
                let body = Term::lam("owner", Term::lam("_", call));
                let scheme = &decls.values[&Path::new("Callbacks", &format!("lent{at}_{name}"))];
                let checked = Checker::new(&decls).check_top(&body, scheme);
                assert_eq!(
                    checked.is_ok(),
                    *leaves,
                    "{module}.{lend} of the {form} `{name}`: {checked:?}"
                );
            }
        }
    }
}
