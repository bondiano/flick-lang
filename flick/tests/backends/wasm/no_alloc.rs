//! `@no_alloc` on direct Wasm: what a build confirms and refuses, against the
//! allocations the module itself counts; and what the other targets answer.

use std::thread;

use wasmtime::{Engine, Instance, Module, Store};

use super::super::common::{flick_in, project};

/// Loops over a mutable buffer of four slots, with writes in and out of range,
/// and over bytes, read with a proof and with a `match`. The setup before the
/// loops allocates, the loops do not.
const LOOPS: &str = "module Entry exposing (main, writes, reads, matches)

import Buffer exposing (Size)
import Buffer.Local as LocalBuffer
import Bytes
import List

four : Size 4
let four = Buffer.double (Buffer.double Buffer.one)

@no_alloc
rounds : LocalBuffer.Mutable s Buffer.Managed 4 Int -> Int ->{mut s} Int
let rounds b n =
  if n == 0 then
    0
  else if LocalBuffer.set b (n % 4) n && not (LocalBuffer.set b 9 n) then
    rounds b (n - 1)
  else
    n

@export \"writes\"
writes : Int -> Int
let writes n = mut {
  match LocalBuffer.make four 4 0 with
  | None -> -1
  | Some buffer ->
    let left = rounds buffer n
    left + Option.with_default 0 (LocalBuffer.get buffer 1)
}

@no_alloc
high : Bytes.Bytes -> Int -> Int -> Int -> Int
let high bytes n i total =
  if n == 0 then
    total
  else if i >= 0 && i < Bytes.length bytes then
    high bytes (n - 1) (i + 1) (if Bytes.get i bytes >= 128 then total + 1 else total)
  else
    high bytes n 0 total

@export \"reads\"
reads : Int -> Int
let reads n =
  match Bytes.from_list (List.initialize 64 (fun i -> (73 * i + 19) % 256)) with
  | Err _ -> -1
  | Ok bytes -> high bytes n 0 0

@no_alloc
matched : Bytes.Bytes -> Int -> Int -> Int -> Int
let matched bytes n i total =
  if n == 0 then
    total
  else
    match Bytes.at i bytes with
    | Some byte -> matched bytes (n - 1) (i + 1) (if byte >= 128 then total + 1 else total)
    | None -> matched bytes n 0 total

@export \"matches\"
matches : Int -> Int
let matches n =
  match Bytes.from_list (List.initialize 64 (fun i -> (73 * i + 19) % 256)) with
  | Err _ -> -1
  | Ok bytes -> matched bytes n 0 0

main : Unit -> Unit
let main () = ()
";

fn manifest(build: &str) -> String {
    let std = concat!(env!("CARGO_MANIFEST_DIR"), "/../packages/std");
    format!(
        "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"Entry\"\n[dependencies]\nstd = {{ path = \"{std}\" }}\n{build}"
    )
}

const WASM: &str = "[build]\nenvironment = \"wasm/node\"\n";

#[test]
fn confirmed_loops_allocate_as_much_in_ten_times_the_rounds() -> wasmtime::Result<()> {
    let root = project(
        "wasm_no_alloc_loops",
        &[("flick.toml", &manifest(WASM)), ("src/Entry.fl", LOOPS)],
    );
    let engine = Engine::default();
    for profile in ["debug", "release"] {
        let build = flick_in(&root, &["build", "--offline", "--profile", profile]);
        let stderr = String::from_utf8_lossy(&build.stderr);
        assert!(build.status.success(), "{profile}: {stderr}");
        let module = Module::from_file(&engine, root.join("dist/program.wasm"))?;
        let mut store = Store::new(&engine, ());
        let instance = Instance::new(&mut store, &module, &[])?;
        let count = instance.get_typed_func::<(), i32>(&mut store, "flick_heap_allocations")?;
        // 28 of the 64 bytes are at least 128
        for (name, few, many) in [
            ("Entry.writes", (40, 1), (400, 1)),
            ("Entry.reads", (64, 28), (640, 280)),
            ("Entry.matches", (64, 28), (640, 280)),
        ] {
            let run = instance.get_typed_func::<i32, i32>(&mut store, name)?;
            let mut cost = |(rounds, expected)| -> wasmtime::Result<i32> {
                let before = count.call(&mut store, ())?;
                assert_eq!(run.call(&mut store, rounds)?, expected, "{profile} {name}");
                Ok(count.call(&mut store, ())? - before)
            };
            let (few, many) = (cost(few)?, cost(many)?);
            assert!(few > 0, "{profile} {name}: the setup is counted");
            assert_eq!(few, many, "{profile} {name}");
        }
    }
    Ok(())
}

/// Each function under the demand, the message and the place in the source.
const REFUSED: [(&str, &str, &str, &str); 8] = [
    (
        "direct",
        "@no_alloc\nprobe : Int -> Int\nlet probe x = List.length [x, x]\n",
        "`probe` allocates memory",
        "Entry.fl:8:27",
    ),
    (
        "boxing_helper",
        "half : Int -> Option Int\nlet half x = if x % 2 == 0 then Some (x / 2) else None\n\n@no_alloc\nprobe : Int -> Int\nlet probe x = Option.with_default 0 (half x)\n",
        "`probe` calls `half`, which allocates memory",
        "Entry.fl:11:38",
    ),
    (
        "growing_collection",
        "@no_alloc\ngrow : Int -> List Int -> List Int\nlet grow n xs = if n == 0 then xs else grow (n - 1) (List.append [n] xs)\n\nprobe : Int -> Int\nlet probe x = List.length (grow x [])\n",
        "`grow` allocates memory",
        "Entry.fl:7:66",
    ),
    (
        "unknown_callback",
        "@no_alloc\ntwice : (Int -> Int) -> Int -> Int\nlet twice f x = f (f x)\n\nprobe : Int -> Int\nlet probe x = twice (if x > 0 then (+ x) else (* x)) x\n",
        "`twice` applies a function value, whose code may allocate",
        "Entry.fl:7:20",
    ),
    (
        "copy_of_a_generic",
        "import Numeric exposing (Numeric)\n\n@no_alloc\nfirst : forall a. Numeric a => a -> a -> List a\nlet first a b = [a * b + b]\n\nprobe : Int -> Int\nlet probe x = List.length (first x 2)\n",
        "`first` allocates memory",
        "Entry.fl:9:17",
    ),
    (
        "error_path",
        "type error Low = Low Int\n\nneed : Int -> Int ->{; Low} Int\nlet need least x = if x > least then x + x else Fail.fail (Low x)\n\n@no_alloc\nboth : Int ->{; Low} Int\nlet both x = need 0 x + need 1 x\n\nprobe : Int -> Int\nlet probe x =\n  try both x with\n  | Low n -> n\n",
        "`both` calls `need`, which allocates memory",
        "Entry.fl:12:14",
    ),
    (
        "returned_option",
        "import Bytes\n\n@no_alloc\nlast : Bytes.Bytes -> Option Int\nlet last bytes = Bytes.at (Bytes.length bytes - 1) bytes\n\nprobe : Int -> Int\nlet probe x =\n  match Bytes.from_list [x] with\n  | Ok bytes -> Option.with_default 0 (last bytes)\n  | Err _ -> 0\n",
        "`last` allocates memory",
        "Entry.fl:9:18",
    ),
    (
        "partial_application",
        "add : Int -> Int -> Int\nlet add x y = x * y + 1\n\n@no_alloc\nprobe : Int -> Int\nlet probe x =\n  let more = add x\n  more 1 + more 2\n",
        "`probe` applies a function value, whose code may allocate",
        "Entry.fl:12:14",
    ),
];

/// Builds `declarations` for each environment in both profiles and hands
/// over what the build printed, with whether it succeeded.
fn built(name: &str, declarations: &str, environment: &str) -> Vec<(bool, String)> {
    let source = format!(
        "module Entry exposing (main, probe)\nimport List\nimport Option\n\n{}\nmain : Unit -> Unit\nlet main () = ()\n",
        declarations.replace("probe : Int", "@export \"probe\"\nprobe : Int")
    );
    let root = project(
        &format!("wasm_no_alloc_{name}"),
        &[
            ("flick.toml", &manifest(environment)),
            ("src/Entry.fl", &source),
        ],
    );
    ["debug", "release"]
        .map(|profile| {
            let build = flick_in(&root, &["build", "--offline", "--profile", profile]);
            let stderr = String::from_utf8_lossy(&build.stderr).into_owned();
            (build.status.success(), stderr)
        })
        .into()
}

#[test]
fn an_allocation_is_refused_at_its_place_with_the_calls_that_lead_to_it() {
    thread::scope(|scope| {
        for (name, declarations, message, place) in REFUSED {
            scope.spawn(move || {
                for (passed, stderr) in built(name, declarations, WASM) {
                    assert!(!passed, "{name} was confirmed");
                    for expected in ["FLICK-T145", message, place] {
                        assert!(stderr.contains(expected), "{name}: {expected}: {stderr}");
                    }
                }
            });
        }
    });
}

#[test]
fn a_target_that_cannot_confirm_refuses_unless_the_condition_leaves_it_out() {
    let probe = |attribute: &str| format!("{attribute}\nprobe : Int -> Int\nlet probe x = x * x\n");
    for (target, environment, why) in [
        ("js", "", "the JavaScript engine decides"),
        (
            "go",
            "[build]\ntarget = \"go\"\n[tools]\n\"flick/go\" = [\"go\"]\n",
            "the Go compiler decides",
        ),
    ] {
        for (passed, stderr) in built(&format!("bare_{target}"), &probe("@no_alloc"), environment) {
            assert!(!passed, "{target} confirmed what it cannot");
            assert!(stderr.contains("FLICK-T145"), "{target}: {stderr}");
            assert!(stderr.contains(why), "{target}: {stderr}");
        }
        let limited = probe("@no_alloc when wasm");
        for (passed, stderr) in built(&format!("limited_{target}"), &limited, environment) {
            assert!(passed, "{target}: {stderr}");
        }
    }
}
