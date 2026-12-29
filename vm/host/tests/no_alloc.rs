//! What the Engine refuses under `@no_alloc`, and why.

mod support;

use std::{slice, thread};

use flick_core::ir::memory::Name;
use flick_core::opt::perceus::LowerError;
use flick_vm_engine::{PrepareError, prepare};

/// Each program, the message and the place in its source.
const REFUSED: [(&str, &str, &str); 20] = [
    (
        "@no_alloc\nboth : List Int -> List Int -> Int\nlet both xs ys = List.length (List.append xs ys)\n\nprobe : Int -> Int\nlet probe x = both [x] [x]\n",
        "`both` allocates memory",
        "List.append xs ys",
    ),
    (
        "half : Int -> Option Int\nlet half x = if x % 2 == 0 then Some (x / 2) else None\n\n@no_alloc\nprobe : Int -> Int\nlet probe x = Option.with_default 0 (half x)\n",
        "`probe` calls `half`, which allocates memory",
        "half x",
    ),
    (
        "@no_alloc\ngrow : Int -> List Int -> List Int\nlet grow n xs = if n == 0 then xs else grow (n - 1) (List.append [n] xs)\n\nprobe : Int -> Int\nlet probe x = List.length (grow x [])\n",
        "`grow` allocates memory",
        "[n]",
    ),
    (
        "@no_alloc\ntwice : (Int -> Int) -> Int -> Int\nlet twice f x = f (f x)\n\nprobe : Int -> Int\nlet probe x = twice (if x > 0 then (+ x) else (* x)) x\n",
        "`twice` applies a function value, whose code may allocate",
        "f x",
    ),
    (
        "type error Low = Low Int\n\nneed : Int -> Int ->{; Low} Int\nlet need least x = if x > least then x + x else Fail.fail (Low x)\n\n@no_alloc\nboth : Int ->{; Low} Int\nlet both x = need 0 x + need 1 x\n\nprobe : Int -> Int\nlet probe x =\n  try both x with\n  | Low n -> n\n",
        "`both` calls `need`, which allocates memory",
        "need 0 x",
    ),
    (
        "@no_alloc\nprobe : Int -> Int\nlet probe x = match Bytes.at 0 Bytes.empty with | Some n -> n | None -> x\n",
        "`probe` allocates memory",
        "Bytes.at 0 Bytes.empty",
    ),
    (
        "add : Int -> Int -> Int\nlet add x y = x * y + 1\n\n@no_alloc\nprobe : Int -> Int\nlet probe x =\n  let more = add x\n  more 1 + more 2\n",
        "`probe` allocates memory",
        "add x",
    ),
    (
        "@no_alloc\nsum : BigInt -> BigInt -> BigInt\nlet sum a b = a + b\n\nprobe : Int -> BigInt\nlet probe x = sum (into x) 2n\n",
        "`sum` computes with 64-bit or big integers",
        "a + b",
    ),
    (
        "@no_alloc\nwide : Int64 -> Int64\nlet wide a = a * a\n\nprobe : Int -> Int64\nlet probe x = wide (Int64.from_int x)\n",
        "`wide` computes with 64-bit or big integers",
        "a * a",
    ),
    (
        "@no_alloc\nnear : BigInt -> Float\nlet near a = BigInt.to_number a\n\nprobe : Int -> Float\nlet probe x = near (into x)\n",
        "`near` ",
        "BigInt.to_number a",
    ),
    (
        "type alias Point = { x : Int; y : Int }\n\n@no_alloc\nsame : Point -> Point -> Bool\nlet same a b = a == b\n\nprobe : Int -> Bool\nlet probe x = same { x; y = 1 } { x; y = 2 }\n",
        "`same` compares values part by part",
        "a == b",
    ),
    (
        "@no_alloc\nname : Int -> String\nlet name x = if x > 3 then \"many\" else \"few\"\n\nprobe : Int -> String\nlet probe x = name x\n",
        "`name` uses a text or `BigInt` literal",
        "\"many\"",
    ),
    (
        "@no_alloc\nfirst : List Int -> Int\nlet first xs =\n  match xs with\n  | [] -> 0\n  | [x, ..._] -> x\n\nprobe : Int -> Int\nlet probe x = first [x]\n",
        "`first` takes a list or alternatives apart into names",
        "match xs with\n  | [] -> 0\n  | [x, ..._] -> x",
    ),
    (
        "@no_alloc\nprobe : Int -> Int\nlet probe x =\n  let mut total = 0\n  total = total + x\n  total\n",
        "`probe` keeps a mutable variable or runs a loop",
        "0",
    ),
    (
        "@no_alloc\nprobe : Int -> Int\nlet probe n = if n == 0 then 0 else 1 + probe (n - 1)\n",
        "`probe` calls itself before its last step, so its stack has no bound",
        "probe (n - 1)",
    ),
    (
        "sum : Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int -> Int\nlet sum a b c d e f g h i = if a > b then c + d + e else f + g + h + i\n\n@no_alloc\nprobe : Int -> Int\nlet probe x = 1 + sum x x x x x x x x x\n",
        "`probe` passes more than eight arguments",
        "sum x x x x x x x x x",
    ),
    (
        "@no_alloc\nprobe : Int ->{Host.Clock} Int\nlet probe x = if Clock.current_time_millis () > 0.0 then x else 0\n",
        "`probe` calls `current_time_millis`, which performs an effect, whose handler may allocate",
        "Clock.current_time_millis ()",
    ),
    (
        "double : Int -> Int\nlet double x = x + x\n\n@no_alloc\nprobe : Int -> Int\nlet probe = double\n",
        "the function is the value of an expression, not one with parameters",
        "double",
    ),
    // a pool lends the slots it has, but each lease comes in a wrapper
    (
        "@no_alloc\nprobe : BufferPool.BufferPool s Buffer.Managed 2 Int ->{State, Scope s} Result BufferPool.Exhausted (BufferPool.Lease s Buffer.Managed 2 Int)\nlet probe pool = BufferPool.acquire pool\n",
        "`probe` allocates memory",
        "BufferPool.acquire pool",
    ),
    // reading an element may box it, and what an element is stays unknown here
    (
        "@no_alloc\nprobe : Buffer.Fin 2 -> BufferPool.Slot u 2 Int ->{mut u} Int\nlet probe i slot = BufferPool.read i slot\n",
        "`probe` calls `load`, which allocates memory",
        "BufferPool.read i slot",
    ),
];

/// The message of the refusal and the source it points at; `None` when the
/// Engine confirms the program.
fn refusal(declarations: &str, release: bool) -> Option<(String, String)> {
    let text = format!(
        "module Entry exposing (..)\n\nimport Arena\nimport BigInt\nimport Buffer\nimport BufferPool\nimport Bytes\nimport Clock\nimport Fail\nimport Host\nimport Int64\nimport List\nimport Option\n\n{declarations}"
    );
    let entry = Name::new("Entry", "probe");
    let compilation = support::compiled("Entry", &text);
    let (message, start, end) =
        match support::lowered(&compilation, slice::from_ref(&entry), release) {
            Err(err @ LowerError::NoAlloc { span, .. }) => (err.to_string(), span.start, span.end),
            Err(err) => panic!("{declarations}: {err}"),
            Ok(program) => match prepare(&program, &entry) {
                Err(PrepareError::NoAlloc { message, span }) => (message, span.start, span.end),
                Err(err) => panic!("{declarations}: {err}"),
                Ok(_) => return None,
            },
        };
    let place = text.get(start as usize..end as usize);
    Some((
        message,
        place.unwrap_or("a place in another file").to_owned(),
    ))
}

#[test]
fn an_allocation_is_refused_at_its_place_with_the_calls_that_lead_to_it() {
    thread::scope(|scope| {
        for (first, cases) in (0..).step_by(6).zip(REFUSED.chunks(6)) {
            for release in [false, true] {
                scope.spawn(move || {
                    for (number, (declarations, message, place)) in (first..).zip(cases) {
                        let (said, at) = refusal(declarations, release)
                            .unwrap_or_else(|| panic!("{number} was confirmed"));
                        assert!(said.contains(message), "{number}: {said}");
                        assert_eq!(at, *place, "{number}: {said}");
                    }
                });
            }
        }
    });
}

/// Constructors without fields are compared as values, which a record whose
/// field has the name of a tag must not be.
#[test]
fn a_field_called_tag_stays_a_field() {
    let same = "@no_alloc\nsame : { _tag : String } -> { _tag : String } -> Bool\nlet same a b = a._tag == b._tag\n\nprobe : Int -> Bool\nlet probe x = same { _tag = Int.to_string x } { _tag = \"1\" }\n";
    let (_, place) = refusal(same, false).expect("a debug build finds the field by its name");
    assert_eq!(place, "a._tag");
}

/// A release build calls a copy of the function for the tuple.
#[test]
fn a_copy_for_known_instances_keeps_the_demand() {
    let first = "@no_alloc\nfirst : forall a. Ord a => a -> a -> List a\nlet first a b = if compare a b == LT then [a] else [b]\n\nprobe : Int -> Int\nlet probe x = List.length (first (x, 3) (2, x))\n";
    for release in [false, true] {
        let (said, place) = refusal(first, release).expect("the function allocates");
        assert!(said.starts_with("`first` is marked"), "{release}: {said}");
        assert!(place.starts_with("compare"), "{release}: {place}");
    }
}
