//! One API of an owned record, provided three ways: by code in the module of its
//! caller, by a module read from its published interface, and by a foreign
//! host. A caller may do the same with each, and is refused the same.

use flick_core::diagnostics::Severity;
use flick_core::iface;

use super::check;

const TYPES: &str = "type alias Counter = { id : Int; mut count : Int }\n\n";

const SOURCE: &str = "\
open_counter : Int ->{IO, Alloc, State} Owned Counter
let open_counter id = { id; count = 0 }

close_counter : Owned Counter ->{IO, Alloc, State} Int
let close_counter c =
  c.count = c.count + 1
  c.count

";

/// What a caller reads through a loan of its owner.
const READER: &str = "\
total : forall (s : Region). Local s Counter ->{mut s} Int
let total view = view.count + view.id

";

const FOREIGN: &str = "\
open_counter : Int ->{IO, Alloc, State} Owned Counter
foreign effect open_counter from \"counters\" \"open\"
  reviewed \"counters@1.0.0\"

close_counter : Owned Counter ->{IO, Alloc, State} Int
foreign effect close_counter from \"counters\" \"close\"
  owned 0
  reviewed \"counters@1.0.0\"

";

/// The codes `client` gets with the API in its own module, imported from Flick
/// code, and imported from a foreign host.
fn codes(client: &str) -> [Vec<String>; 3] {
    let imports = "import Fiber\n";
    let errors = |text: &str, imported: &[iface::Interface]| {
        let (_, diagnostics) = check(text, imported);
        (diagnostics.iter())
            .filter(|d| d.severity == Severity::Error)
            .map(|d| d.code.to_string())
            .collect::<Vec<_>>()
    };
    let published = |provider: &str| {
        let text = format!("module App.Counters exposing (..)\n\n{TYPES}{provider}");
        let (interface, diagnostics) = check(&text, &[]);
        assert!(diagnostics.is_empty(), "{diagnostics:#?}");
        let written = iface::write(&interface).expect("publishable");
        iface::read(written.as_bytes(), "App.Counters").expect("round trip")
    };
    let importing = format!(
        "module App.Client exposing (..)\n\n{imports}import App.Counters exposing (..)\n\n{READER}{client}"
    );
    [
        errors(
            &format!(
                "module App.Client exposing (..)\n\n{imports}\n{TYPES}{SOURCE}{READER}{client}"
            ),
            &[],
        ),
        errors(&importing, &[published(SOURCE)]),
        errors(&importing, &[published(FOREIGN)]),
    ]
}

fn agree(client: &str, expected: &[&str]) {
    let found = codes(client);
    for (provider, codes) in ["same module", "interface", "foreign"].iter().zip(&found) {
        assert_eq!(codes, expected, "{provider}\n{client}");
    }
}

#[test]
fn an_owner_is_read_then_closed_whoever_provides_it() {
    agree(
        "use_it : Unit ->{IO, Alloc, State} Int\n\
         let use_it () =\n\
         \x20 let c = open_counter 1\n\
         \x20 let before = borrow_owned c total\n\
         \x20 before + borrow_owned c total + close_counter c\n",
        &[],
    );
}

#[test]
fn an_owner_moves_once_into_a_child_whoever_provides_it() {
    let child = |after: &str| {
        format!(
            "hand_off : Unit ->{{IO, Alloc, State, Async}} Int\n\
             let hand_off () =\n\
             \x20 let c = open_counter 1\n\
             \x20 scope s {{\n\
             \x20   let child = Fiber.spawn_once s (fun _ -> ()) (task {{ close_counter c }})\n\
             \x20   Fiber.join child{after}\n\
             \x20 }}\n"
        )
    };
    agree(&child(""), &[]);
    agree(&child(" + borrow_owned c total"), &["FLICK-T106"]);
}

#[test]
fn a_closed_owner_is_gone_whoever_provides_it() {
    for last in ["borrow_owned c total", "close_counter c"] {
        agree(
            &format!(
                "twice : Unit ->{{IO, Alloc, State}} Int\n\
                 let twice () =\n\
                 \x20 let c = open_counter 1\n\
                 \x20 let closed = close_counter c\n\
                 \x20 closed + {last}\n"
            ),
            &["FLICK-T106"],
        );
    }
}

#[test]
fn an_owner_is_not_lent_twice_at_once_whoever_provides_it() {
    agree(
        "overlap : Unit ->{IO, Alloc, State} Int\n\
         let overlap () =\n\
         \x20 let c = open_counter 1\n\
         \x20 borrow_owned c (fun view -> total view + borrow_owned c total)\n",
        &["FLICK-T119"],
    );
}

#[test]
fn no_provider_makes_an_owner_shareable() {
    agree(
        "shared : Share a => a -> Unit\n\
         let shared _ = ()\n\n\
         publish : Owned Counter -> Unit\n\
         let publish c = shared c\n",
        &["FLICK-T121"],
    );
}
