//! Modules whose code another process kept: what is said beside the code is
//! what a walk over it finds, and a build reads the code it works on.

use super::names::Checkout;
use super::*;
use crate::source::Span;

/// What a process finds at `roots`, with the modules it took from `saved`.
fn process(host: &dyn Host, roots: &[&str], saved: &Saved) -> (Said, usize) {
    let mut cache = ModuleCache::of_process("one", saved);
    let roots: Vec<PathBuf> = roots.iter().map(PathBuf::from).collect();
    let said = said_for(
        host,
        &roots,
        Mode::Compile,
        Some(&mut cache),
        1,
        |project| {
            let at = Span::new(project.config_file, 0, 0);
            project.config.dependencies = (["std", "stream", "http"].into_iter())
                .map(|name| Dependency {
                    name: name.into(),
                    source: Source::Path(format!("../repository/packages/{name}")),
                    span: at,
                })
                .collect();
        },
    );
    (said, cache.taken())
}

/// Modules of most kinds of declarations. `A.Parent` holds another module,
/// so no process takes it, and `A.Reader` names that one.
const FILES: [(&str, &str); 4] = [
    (
        "/p/src/A/Child.fl",
        r"module A.Child exposing (Counter, Boxed(..), count)

service Counter =
  next : Int -> Int

class Boxed a =
  boxed : a -> Int

instance Boxed Int =
  let boxed n = n

count : Unit ->{Counter} Int
let count () = Counter.next 1
",
    ),
    (
        "/p/src/A/Use.fl",
        r"module A.Use exposing (..)

import A.Child exposing (Boxed(..), Counter, count)
import HttpApi.Derive
import Stream exposing (Stream)

type Shape = Round Float | Flat
  deriving Eq

type alias UserName = { name : String }
  deriving Schema

instance Boxed Shape =
  let boxed _ = boxed 1

wire : PureCodec Json UserName
let wire = (HttpApi.Derive.wire_codec : PureCodec Json UserName)

none : Stream {} {} Int
let none = Stream.empty

twice : Unit ->{Counter} Int
let twice () = count () + count ()
",
    ),
    (
        "/p/src/A/Parent.fl",
        r"module A.Parent exposing (make, size)

module Inner exposing (Point, at, sum) =
  type Point = At Int Int
  at : Int -> Point
  let at n = At n n
  sum : Point -> Int
  let sum (At x y) = x + y

make : Int -> Inner.Point
let make n = Inner.at n

size : Inner.Point -> Int
let size point = Inner.sum point
",
    ),
    (
        "/p/src/A/Reader.fl",
        r"module A.Reader exposing (both)

import A.Parent exposing (make, size)

both : Int -> Int
let both n =
  let point = make n
  size point + size point
",
    ),
];

#[test]
fn what_is_kept_beside_the_code_is_what_a_walk_finds() {
    let host = Checkout(Memory(
        (FILES.iter())
            .map(|(path, text)| (path.into(), (*text).to_owned()))
            .collect(),
    ));
    let roots = FILES.map(|(path, _)| path);
    let saved = Saved::default();
    let (first, _) = process(&host, &roots, &saved);
    assert!(first.0.is_empty(), "{:?}", first.0);

    let (second, _) = process(&host, &roots, &saved);
    let mut unread = Vec::new();
    for (name, (interface, ir)) in &second.1 {
        let ir = ir.as_ref().expect("lowered");
        if ir.is_read() {
            continue;
        }
        unread.push(name.as_str());
        let kept = (ir.facts(), ir.uses(), ir.inline_types(), ir.abi(&interface));
        let known = (ir.name(), ir.package(), ir.exports(), ir.files(), ir.id());
        assert!(!ir.is_read(), "{name}: read for what is beside its code");

        let anew = ModuleIr::from((**ir).clone());
        let (files, id) = (anew.files(), anew.id());
        let found = (anew.name(), anew.package(), anew.exports(), files, id);
        assert_eq!(known, found, "{name}");
        let walked = (
            anew.facts(),
            anew.uses(),
            anew.inline_types(),
            anew.abi(&interface),
        );
        assert_eq!(kept, walked, "{name}");
        assert_eq!(ir.print(&interface), anew.print(&interface), "{name}");
    }
    // `A.Reader` is read to have the module inside `A.Parent` by its last name
    assert_eq!(unread, ["A.Child", "A.Use", "Std.Prelude"]);
    assert!(second == first, "the code is what was kept");
}

/// A long chain of operators nests as deep as it is long.
#[test]
fn a_module_with_a_long_chain_of_operators_is_taken_from_the_store() {
    let chain = vec!["one"; 200].join(" + ");
    let text = format!("module A.Use exposing (y)\n\ny : Int -> Int\nlet y one = {chain}\n");
    let host = Checkout(Memory(BTreeMap::from([("/p/src/A/Use.fl".into(), text)])));
    let saved = Saved::default();
    let [(first, _), (second, taken)] =
        [(); 2].map(|()| process(&host, &["/p/src/A/Use.fl"], &saved));
    assert!(first.0.is_empty(), "{:?}", first.0);
    assert!(!second.1["A.Use"].1.as_ref().expect("lowered").is_read());
    assert_eq!(taken, second.1.len());
    assert_eq!(second, first);
}

#[test]
fn an_interface_with_a_deep_type_is_taken_from_the_store() {
    let deep = format!("{}Int{}", "Option (".repeat(80), ")".repeat(80));
    let deep = format!(
        "module A.Deep exposing (deep)\n\ndeep : {deep}\nlet deep = inner\n\ninner : {deep}\nlet inner = None\n"
    );
    let run = |saved: &Saved, number: usize| {
        let text = format!(
            "module A.Use exposing (y)\nimport A.Deep exposing (deep)\n\ny : Int\nlet y = if Option.is_none deep then {number} else 0\n"
        );
        let host = Checkout(Memory(BTreeMap::from([
            ("/p/src/A/Deep.fl".into(), deep.clone()),
            ("/p/src/A/Use.fl".into(), text),
        ])));
        process(&host, &["/p/src/A/Use.fl"], saved).0
    };
    let saved = Saved::default();
    let first = run(&saved, 1);
    assert!(first.0.is_empty(), "{:?}", first.0);
    let edited = run(&saved, 2);
    assert!(edited == run(&Saved::default(), 2), "other than anew");
}
