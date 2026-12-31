//! `Bytes` that cross a JavaScript binding are a `Uint8Array` of the host's
//! own, and what a host gives is copied: neither side sees a later write of
//! the other or the rest of a larger buffer.
//!
//! Ignored by default because it runs Node; runs in `just e2e-tests`.

mod common;

use std::fs;
use std::path::PathBuf;
use std::process::Command;

use common::{APP, flick_in, project};
use serde_json::Value;

const EXPECTED: &str = "\
whole=Uint8Array [1,2,3,4] at 0 of 4
slice=Uint8Array [2,3] at 0 of 2
empty=Uint8Array [] at 0 of 0
list=Uint8Array [2,3] at 0 of 2; Uint8Array [1,2,3,4] at 0 of 4
field=part Uint8Array [2,3] at 0 of 2
optional=Uint8Array [2,3] at 0 of 2, nothing
kept=Uint8Array [9,9,9,9] at 0 of 4, here [1, 2, 3, 4]
callback=3
given=[1, 2, 3] [[90], [91]] Some [92, 93]
none=true
pooled=[97, 98, 99] Uint8Array [97,98,99] at 0 of 3
view=[8, 9]
same=[2, 3]
tracking=[4, 4, 4] | [4, 4, 4]
empty=[] | []
shared=[6, 6] | [6, 6]
detached=DETACHED | DETACHED
cut off=DETACHED | DETACHED
cut off view=DETACHED | DETACHED
words=OTHER | OTHER
list=OTHER | OTHER
";

const DETACHED: &str =
    "TypeError: the bytes of the host are gone: their buffer was detached or cut off";
const OTHER: &str = "TypeError: `Bytes` come from a `Uint8Array` or a `DataView`";

/// Builds and runs the program with both runtimes and both profiles, and
/// compares what it prints. Gives the last project.
fn prints(name: &str, main: &str, host: &str, expected: &str) -> PathBuf {
    let mut last = PathBuf::new();
    for runtime in ["rt", "effect"] {
        let config = format!("{APP}\n[target.js]\nruntime = \"{runtime}\"\n");
        let root = project(
            &format!("{name}_{runtime}"),
            &[
                ("flick.toml", &config),
                ("src/App/Main.fl", main),
                ("src/App/host.mjs", host),
            ],
        );
        for profile in ["debug", "release"] {
            let build = flick_in(&root, &["build", "--declarations", "--profile", profile]);
            let err = String::from_utf8_lossy(&build.stderr);
            assert!(build.status.success(), "{runtime} {profile}:\n{err}");
            let run = Command::new("node")
                .arg(root.join("dist/flick-main.js"))
                .current_dir(&root)
                .output()
                .expect("node executes");
            let err = String::from_utf8_lossy(&run.stderr);
            assert!(run.status.success(), "{runtime} {profile}:\n{err}");
            eprint!("{runtime} {profile}: {err}");
            assert_eq!(
                String::from_utf8_lossy(&run.stdout),
                expected,
                "{runtime} {profile}"
            );
        }
        last = root;
    }
    last
}

#[test]
#[ignore = "runs JS builds and Node; run `just e2e-tests`"]
fn bytes_are_copied_both_ways() {
    let expected = EXPECTED
        .replace("DETACHED", DETACHED)
        .replace("OTHER", OTHER);
    let host = include_str!("js_bytes/host.mjs");
    prints(
        "js_bytes",
        include_str!("js_bytes/Main.fl"),
        host,
        &expected,
    );
}

/// What a host does with the memory of a `Js.Buffer`: in place, as a copy of
/// what cannot be lent, and for good.
const LOANS: &str = r#"filled=Ok "[7,7,7,7] of 4", before [0, 0, 0, 0]
same=Ok true
empty=Ok "[] of 0"
failed=Error: the disk is gone [9, 9, 7, 7]
part=refused after 0
local=refused after 0, copied [9, 7]
overlap=refused after 0
stolen=refused after 0
callback=Ok 26, then 104
pool=refused after 0, copied true [7, 7, 7] [6, 6, 6, 6, 6, 6, 6, 6], back (false, true) [6, 6, 6, 6, 6, 7, 7, 7]
buffer=[1, 2, 3, 4]
view=[1, 2, 3, 4]
data view=[1, 2, 3, 4]
resizable=[5, 5, 5, 5]
part=TypeError: the view has 3 of the 4 bytes of its buffer
shared=TypeError: only an `ArrayBuffer`, or a view of one, can change its owner
wasm=TypeError: the host does not move this memory
detached=TypeError: the `ArrayBuffer` has been detached already
text=TypeError: only an `ArrayBuffer`, or a view of one, can change its owner
pooled=true
alias=[7, 7] and 0 bytes left
open=gone, [1,2,3]
none=TypeError: port.postMessage is not a function, kept [1, 2, 3]
refuses=Error: no room, kept [1, 2, 3]
closed=gone, nothing
cloned=[1,2,3], here [9, 9, 9]
worked=[3, 4, 5]
stopped=gone
late=timed out, then [77,77]
"#;

#[test]
#[ignore = "runs JS builds and Node; run `just e2e-tests`"]
fn a_host_uses_a_whole_buffer_in_place_or_takes_it() {
    let host = include_str!("js_loans/host.mjs");
    let root = prints("js_loans", include_str!("js_loans/Main.fl"), host, LOANS);
    let types = fs::read_to_string(root.join("dist/_flick/Js/Buffer.d.ts")).expect("declarations");
    assert!(
        types.contains("make: (arg: number) => $Effect.Effect<ArrayBuffer, never, never>;"),
        "{types}"
    );
}

/// What workers do to cells they all have, after what is adopted and refused.
const SHARED: &str = "\
SharedArrayBuffer=3 cells, (0, 2147483647, -2147483647)
part=1 cells, (0, 2147483647, -2147483647)
growable=1 cells, (0, 2147483647, -2147483647)
WebAssembly.Memory=16384 cells, (0, 2147483647, -2147483647)
ArrayBuffer=UNSHARED
Int32Array=UNSHARED
Uint8Array=UNSHARED
odd=TypeError: 6 bytes are no whole number of cells
text=UNSHARED
two=2 cells, [false, true, true, false]
none=RangeError: there cannot be -1 cells
nobody=TypeError: port.postMessage is not a function
meetings=true
added=40000, each once true
taken back=0
exchanged=40000
tokens=true
unordered=0
stale=0
split=0
";

const UNSHARED: &str = "TypeError: only a `SharedArrayBuffer`, or an `Int32Array` over one, has cells that workers share";

/// Four workers run the program itself on threads of their own, and hold them:
/// a run on one thread would never get past the first meeting.
#[test]
#[ignore = "runs JS builds and Node; run `just e2e-tests`"]
fn workers_have_the_same_cells() {
    prints(
        "js_shared",
        include_str!("js_shared/Main.fl"),
        include_str!("js_shared/host.mjs"),
        &SHARED.replace("UNSHARED", UNSHARED),
    );
}

/// A page that is not isolated from other origins has no `SharedArrayBuffer`.
const ALONE: &str = "\
module App.Main exposing (main)

import Host
import Js.Shared exposing (SharedError(..))
import Platform

isolated : Unit ->{IO} Bool
foreign isolated from \"./host.mjs\" \"isolated\"
  arity 0

main : Unit ->{IO, Host.Console} Unit
let main () =
  Platform.stdout_line (show (isolated ()))
  try Platform.stdout_line (show (Js.Shared.size (Js.Shared.make 1))) with
  | SharedError why -> Platform.stdout_line why
";

#[test]
#[ignore = "runs JS builds and Node; run `just e2e-tests`"]
fn a_host_without_shared_memory_refuses_the_cells() {
    prints(
        "js_unshared",
        ALONE,
        "delete globalThis.SharedArrayBuffer;
export const isolated = () => \"SharedArrayBuffer\" in globalThis;",
        "false
Error: this host has no shared memory; a browser gives it to a page served with \
         `Cross-Origin-Opener-Policy: same-origin` and `Cross-Origin-Embedder-Policy: require-corp`
",
    );
}

/// Loans that no runtime takes: a wider row, a kept range, and memory used
/// after it changed its owner.
const REFUSED: &str = "\
module App.Main exposing (..)

import Buffer.Range exposing (Range)
import Bytes exposing (Bytes)
import Js.Buffer
import UInt8

noisy : Range u UInt8 ->{IO, mut u} Int
foreign noisy from \"./host.mjs\" \"f\"
  retention call
  reviewed \"host@1.0.0\"

calling : Range u UInt8 -> (Int ->{mut u} Int) ->{mut u} Int
foreign calling from \"./host.mjs\" \"f\"
  retention call
  reviewed \"host@1.0.0\"

kept : Range u UInt8 ->{mut u} Int
foreign kept from \"./host.mjs\" \"f\"
  reviewed \"host@1.0.0\"

twice : JsValue -> Js.Buffer.Buffer ->{IO, State} Bytes
let twice port buffer =
  ignore (Js.Buffer.transfer port buffer)
  Js.Buffer.to_bytes buffer

main : Unit ->{IO} Unit
let main () = ()
";

/// The codes of the errors in `main`, on each runtime.
fn refuses(name: &str, main: &str, expected: &[&str]) {
    for runtime in ["rt", "effect"] {
        let root = project(
            &format!("{name}_{runtime}"),
            &[
                (
                    "flick.toml",
                    &format!("{APP}\n[target.js]\nruntime = \"{runtime}\"\n"),
                ),
                ("src/App/Main.fl", main),
            ],
        );
        let checked = flick_in(&root, &["check", "--diagnostics", "json"]);
        let err = String::from_utf8(checked.stderr).expect("UTF-8");
        let codes: Vec<String> = err
            .lines()
            .filter_map(|line| serde_json::from_str::<Value>(line).ok())
            .filter(|d| d["severity"] == "error")
            .map(|d| d["code"].as_str().expect("a code").to_owned())
            .collect();
        assert_eq!(codes, expected, "{runtime}:\n{err}");
    }
}

#[test]
fn both_runtimes_refuse_what_is_no_loan() {
    let expected = [
        "FLICK-F001",
        "FLICK-F001",
        "FLICK-F001",
        // `kept` says nothing of its retention
        "FLICK-F002",
        "FLICK-T106",
    ];
    refuses("js_loans_refused", REFUSED, &expected);
}

/// Storage that belongs to the fibers of one worker. A message would copy it,
/// and the two copies would go on apart.
const OF_ONE_WORKER: &str = "\
module App.Main exposing (..)

import AtomicRef exposing (AtomicRef)
import Js.Shared exposing (SharedError)

type alias Hits = { atomic count : Int }

snapshot : JsValue ->{IO, State; SharedError} Unit
let snapshot worker = Js.Shared.post worker (AtomicRef.make [1])

record : JsValue -> Hits ->{IO; SharedError} Unit
let record worker hits =
  Js.Shared.post worker hits
  ignore hits

past_the_module : Hits ->{IO} Unit
foreign past_the_module from \"./host.mjs\" \"f\"

main : Unit ->{IO} Unit
let main () = ()
";

#[test]
fn only_cells_go_to_a_worker() {
    let expected = ["FLICK-T003", "FLICK-T003", "FLICK-F002"];
    refuses("js_shared_refused", OF_ONE_WORKER, &expected);
}
