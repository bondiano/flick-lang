//! Release: the worker of a function that makes local arrays of a type
//! parameter takes the typed array for it, which callers that know the type
//! give.

use std::collections::HashMap;

use super::release_with;
use crate::build::builtin_modules;
use crate::codegen::{Worker, program_layouts};

/// The type parameter `name` of the standard library makes arrays of.
fn layout(module: &str, name: &str) -> Option<usize> {
    program_layouts(&builtin_modules().iter().collect::<Vec<_>>())
        .get(&(module.to_owned(), name.to_owned()))
        .copied()
}

/// The JS of `text` in release, given the workers of `Local.Array` that make arrays.
fn emitted(text: &str) -> String {
    let worker = |name: &str, arity| {
        (
            ("Local.Array".to_owned(), name.to_owned()),
            Worker {
                dicts: 0,
                arity,
                raw_callbacks: None,
                layout: layout("Local.Array", name),
            },
        )
    };
    release_with(
        text,
        &HashMap::from([
            worker("make", 2),
            worker("from_list", 1),
            worker("get", 2),
            worker("get_option", 2),
            worker("set", 3),
            worker("try_set", 3),
        ]),
    )
}

#[test]
fn a_known_number_type_names_its_typed_array() {
    let js = emitted(
        "module App exposing (..)\n\n\
         type alias Byte = UInt8\n\n\
         type Name = Uint8Array Int | Plain\n\n\
         named : Name\nlet named = Uint8Array 1\n\n\
         bytes : Byte -> List Byte\nlet bytes x = mut { Local.Array.to_list (Local.Array.make 40 x) }\n\n\
         shorts : List Int16 -> List Int16\nlet shorts xs = mut { Local.Array.to_list (Local.Array.from_list xs) }\n\n\
         ints : Int -> List Int\nlet ints x = mut { Local.Array.to_list (Local.Array.make 40 x) }\n\n\
         singles : Float32 -> List Float32\nlet singles x = mut { Local.Array.to_list (Local.Array.make 40 x) }\n\n\
         doubles : Float -> List Float\nlet doubles x = mut { Local.Array.to_list (Local.Array.make 40 x) }\n\n\
         longs : Int64 -> List Int64\nlet longs x = mut { Local.Array.to_list (Local.Array.make 40 x) }\n",
    );
    assert!(
        js.contains("make$2(40, x, globalThis.Uint8Array)"),
        "the constructor of the module hides the global one: {js}"
    );
    assert!(js.contains("from_list$1(xs, Int16Array)"), "{js}");
    assert!(js.contains("make$2(40, x, Int32Array)"), "{js}");
    assert!(js.contains("make$2(40, x, Float32Array)"), "{js}");
    // a `Float` takes 8 bytes either way, and an `Int64` is a `bigint`
    assert_eq!(js.matches("make$2(40, x)").count(), 2, "{js}");
}

#[test]
fn a_function_of_any_type_passes_on_what_its_caller_gives() {
    let js = emitted(
        "module App exposing (..)\n\n\
         @inline never\nfilled : a -> List a\nlet filled x = mut { Local.Array.to_list (Local.Array.make 40 x) }\n\n\
         @inline never\ntwice : a -> (List a, List a)\nlet twice x = (filled x, filled x)\n\n\
         bytes : UInt8 -> (List UInt8, List UInt8)\nlet bytes x = twice x\n\n\
         texts : String -> (List String, List String)\nlet texts x = twice x\n",
    );
    assert!(js.contains("const filled$1 = (x, $layout) =>"), "{js}");
    assert!(js.contains("make$2(40, x, $layout)"), "{js}");
    assert!(
        js.contains("const twice$1 = (x, $layout) => [filled$1(x, $layout), filled$1(x, $layout)]"),
        "{js}"
    );
    assert!(js.contains("twice$1(x, Uint8Array)"), "{js}");
    assert!(js.contains("twice$1(x);"), "{js}");
    // the function as a value takes the arguments of its type alone
    assert!(
        js.contains("export const twice = ($a0) => twice$1($a0);"),
        "{js}"
    );
}

#[test]
fn a_jump_with_another_type_leaves_the_array_ordinary() {
    let js = emitted(
        "module App exposing (..)\n\n\
         @inline never\nretyped : forall a. Int -> a -> Int\n\
         let retyped n x =\n  if n == 0 then mut { Local.Array.length (Local.Array.make 40 x) }\n  else retyped (n - 1) 1000\n\n\
         run : UInt8 -> Int\nlet run x = retyped 1 x\n",
    );
    assert!(js.contains("make$2(40, x)"), "{js}");
    assert!(!js.contains("$layout"), "{js}");
}

#[test]
fn the_buffers_of_the_standard_library_take_a_typed_array() {
    for (module, name) in [
        ("Local.Array", "make"),
        ("Local.Array", "from_list"),
        ("Local.Array", "initialize"),
        ("Buffer.Local", "make"),
        ("Buffer.Local", "build"),
    ] {
        assert!(layout(module, name).is_some(), "{module}.{name}");
    }
    assert_eq!(layout("Local.Array", "to_list"), None);
}

#[test]
fn an_access_is_made_where_it_is_written() {
    let js = emitted(
        "module App exposing (..)\n\n\
         read : Int -> Local.Array.Array s Int ->{mut s} Int\n\
         let read i a =\n  match a[i] with\n  | Some x -> x\n  | None -> 0\n\n\
         held : Int -> Local.Array.Array s Int ->{mut s} Option Int\nlet held i a = a[i]\n\n\
         write : Int -> Int -> Local.Array.Array s Int ->{mut s} Bool\nlet write i x a = Local.Array.try_set a i x\n\n\
         move : Int -> Int -> Local.Array.Array s Int ->{mut s; Local.Array.IndexError} Unit\n\
         let move i j a = a[i] = Local.Array.get a j\n",
    );
    let of = |name: &str| {
        (js.split("export const "))
            .find(|code| code.starts_with(&format!("{name} = ")))
            .expect("an export")
    };
    let read = of("read");
    assert!(read.contains("if (i >= 0 && i < a.length)"), "{read}");
    assert!(read.contains("const x = a[i];"), "{read}");
    assert!(!read.contains("get_option"), "{read}");
    // outside the bounds the shared function answers or fails
    let held = of("held");
    assert!(
        held.contains("{ _tag: \"Some\", value: a[i] } : $m_Local$Array.get_option$2(a, i)"),
        "{held}"
    );
    let write = of("write");
    assert!(
        write.contains("a[i] = x;") && !write.contains("try_set"),
        "{write}"
    );
    let moved = of("move");
    assert!(
        moved.contains("a[j] : yield* $m_Local$Array.get$2(a, j)"),
        "{moved}"
    );
    assert!(
        moved.contains("yield* $m_Local$Array.set$3(a, i, $t"),
        "{moved}"
    );
}

#[test]
fn a_small_function_calls_the_shared_accesses() {
    let js = emitted(
        "module App exposing (..)\n\n\
         @optimize(size)\nread : Int -> Local.Array.Array s Int ->{mut s} Option Int\nlet read i a = a[i]\n",
    );
    assert!(js.contains("get_option$2(a, i)"), "{js}");
    assert!(!js.contains("a.length"), "{js}");
}
