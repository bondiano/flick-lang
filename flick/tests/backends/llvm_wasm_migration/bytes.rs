//! `Bytes` at the boundary of `native/wasm32`. The host of a core module reads
//! the memory of the guest in place. WIT copies on both sides.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

use wasmtime::component::{Component, Linker as ComponentLinker};
use wasmtime::{
    Caller, Engine, Extern, Linker, Memory, Module, Store, StoreLimits, StoreLimitsBuilder, Trap,
};

use super::super::common::{flick_in, project};
use super::{NATIVE_TOOLS, require_llvm_tools};

#[path = "bytes/memory.rs"]
mod memory;

/// One module with the world that it has as a component.
struct Program {
    file: &'static str,
    source: &'static str,
    world: &'static str,
}

const BOUNDS: Program = Program {
    file: "src/Bounds.fl",
    source: include_str!("bytes/Bounds.fl"),
    world: include_str!("bytes/world.wit"),
};
const PROFILES: [&str; 2] = ["debug", "release"];

fn payload(count: i32) -> Vec<u8> {
    (0..count)
        .map(|i| u8::try_from(i % 251).expect("a byte"))
        .collect()
}

fn total(bytes: &[u8]) -> i32 {
    bytes.iter().copied().map(i32::from).sum()
}

fn manifest(environment: &str) -> String {
    let std_path = concat!(env!("CARGO_MANIFEST_DIR"), "/../packages/std");
    let (backend, place) = environment.split_once('/').expect("a backend");
    let wit = if place.ends_with("component") {
        format!("[target.{backend}]\nwit = \"world.wit\"\n")
    } else {
        String::new()
    };
    let tools = if backend == "native" {
        NATIVE_TOOLS
    } else {
        ""
    };
    format!(
        "schema-version = 1\n[project]\nkind = \"lib\"\n\
         [dependencies]\nstd = {{ path = \"{std_path}\" }}\n\
         [build]\nenvironment = \"{environment}\"\n{wit}{tools}"
    )
}

/// The project, built for `place` of `native` once for each profile.
fn built(name: &str, program: &Program, place: &str, profile: &str) -> PathBuf {
    let root = project(
        &format!("{name}_{profile}"),
        &[
            ("flick.toml", &manifest(&format!("native/{place}"))),
            ("world.wit", program.world),
            (program.file, program.source),
            ("host.mjs", include_str!("bytes/host.mjs")),
        ],
    );
    let build = flick_in(&root, &["build", "--offline", "--profile", profile]);
    let err = String::from_utf8_lossy(&build.stderr);
    assert!(build.status.success(), "{profile}: {err}");
    root
}

fn component(name: &str, program: &Program, profile: &str) -> Vec<u8> {
    let root = built(name, program, "wasm32-component", profile);
    fs::read(root.join("dist/component.wasm")).expect("a component")
}

/// A store whose memories may have at most `limit` bytes.
fn limited(engine: &Engine, limit: usize) -> Store<StoreLimits> {
    let limits = StoreLimitsBuilder::new().memory_size(limit).build();
    let mut store = Store::new(engine, limits);
    store.limiter(|limits| limits);
    store
}

#[test]
fn a_core_host_reads_bytes_in_place_while_it_may() {
    if !require_llvm_tools() {
        return;
    }
    for profile in PROFILES {
        let root = built("native_core_bytes", &BOUNDS, "wasm32-node", profile);
        let run = Command::new("node")
            .arg(root.join("host.mjs"))
            .output()
            .expect("Node runs");
        let err = String::from_utf8_lossy(&run.stderr);
        assert!(run.status.success(), "{profile}: {err}");
        assert_eq!(String::from_utf8_lossy(&run.stdout).lines().count(), 11);
    }
}

/// Address 0 is memory too. Without a check a program that gets no more of it
/// writes there and goes on with other values.
#[test]
fn a_module_without_memory_stops() -> wasmtime::Result<()> {
    if !require_llvm_tools() {
        return Ok(());
    }
    for profile in PROFILES {
        let root = built("native_bytes_memory", &BOUNDS, "wasm32-node", profile);
        let engine = Engine::default();
        let module = Module::new(&engine, fs::read(root.join("dist/module.wasm"))?)?;
        let mut linker = Linker::new(&engine);
        linker.func_wrap("wit:host", "see", |_: i32, _: i32| 0)?;
        linker.func_wrap("wit:host", "given", |_: i32| 0)?;
        linker.func_wrap("wit:host", "keep", |_: i32| 0)?;

        let mut store = limited(&engine, 4 << 20);
        let guest = linker.instantiate(&mut store, &module)?;
        let memory = guest.get_memory(&mut store, "memory").expect("memory");
        let filled = guest.get_typed_func::<i32, i32>(&mut store, "Bounds.filled")?;
        let data = guest.get_typed_func::<i32, i32>(&mut store, "flick_cabi_bytes_data")?;
        let bytes = payload(20_000);
        let mut kept = Vec::new();
        let stopped = loop {
            match filled.call(&mut store, 20_000) {
                Ok(at) => kept.push(data.call(&mut store, at)?),
                Err(error) => break error,
            }
            assert!(kept.len() < 1000, "{profile}");
        };
        let trap = stopped.downcast_ref::<Trap>();
        assert_eq!(
            trap,
            Some(&Trap::UnreachableCodeReached),
            "{profile}: {stopped:?}"
        );
        assert!(kept.len() > 50, "{profile}: {}", kept.len());
        for at in kept {
            let at = usize::try_from(at)?;
            assert!(memory.data(&store)[at..at + 20_000] == bytes, "{profile}");
        }

        // a canonical buffer of any size, or none at all
        for (limit, size, fits) in [(64, 20_u32, true), (16, 20, false), (64, 3000, false)] {
            let mut store = limited(&engine, limit << 20);
            let guest = linker.instantiate(&mut store, &module)?;
            let realloc =
                guest.get_typed_func::<(i32, i32, i32, i32), i32>(&mut store, "cabi_realloc")?;
            let size = (size << 20).cast_signed();
            let at = realloc.call(&mut store, (0, 0, 1, size));
            assert_eq!(at.is_ok(), fits, "{profile}: {size}");
            assert!(at.map_or(true, |at| at != 0), "{profile}: {size}");
        }
    }
    Ok(())
}

/// Every result is a list of the host. More bytes cross than the memory of the
/// guest may hold, so each call gives back what it took: canonical buffers, the
/// large value of a short slice, and what `sent` gave away.
#[test]
fn a_component_copies_bytes_and_keeps_none() -> wasmtime::Result<()> {
    if !require_llvm_tools() {
        return Ok(());
    }
    for profile in PROFILES {
        let engine = Engine::default();
        let component = Component::new(&engine, component("native_wit_bytes", &BOUNDS, profile))?;
        let mut linker = ComponentLinker::new(&engine);
        let mut host = linker.instance("host")?;
        host.func_wrap("see", |_, (bytes, depth): (Vec<u8>, i32)| {
            if depth < 0 {
                wasmtime::bail!("the host stops");
            }
            Ok((total(&bytes),))
        })?;
        host.func_wrap("given", |_, (count,): (i32,)| Ok((payload(count),)))?;
        host.func_wrap("keep", |_, (bytes,): (Vec<u8>,)| {
            assert_eq!(bytes, [1, 2, 3]);
            Ok((1,))
        })?;
        let mut store = limited(&engine, 5 << 20);
        let guest = linker.instantiate(&mut store, &component)?;
        let filled = guest.get_typed_func::<(i32,), (Vec<u8>,)>(&mut store, "filled")?;
        let short = guest.get_typed_func::<(i32,), (Vec<u8>,)>(&mut store, "short")?;
        let relay = guest.get_typed_func::<(i32,), (Vec<u8>,)>(&mut store, "relay")?;
        let tail = guest.get_typed_func::<(&[u8],), (Vec<u8>,)>(&mut store, "tail")?;
        let shown = guest.get_typed_func::<(&[u8], i32), (i32,)>(&mut store, "shown")?;
        let sent = guest.get_typed_func::<(i32,), (i32,)>(&mut store, "sent")?;

        let bytes = payload(65536);
        let mut kept = Vec::new();
        for _ in 0..100 {
            kept.push(short.call(&mut store, (65536,))?.0);
            assert_eq!(sent.call(&mut store, (65536,))?, (1 + 6,));
            assert_eq!(tail.call(&mut store, (&bytes,))?.0, bytes[1..]);
            assert_eq!(relay.call(&mut store, (65536,))?.0, bytes);
            assert_eq!(shown.call(&mut store, (&bytes, 0))?, (2 * total(&bytes),));
        }
        assert!(kept.iter().all(|slice| *slice == [1, 2, 3]));
        for empty in [
            filled.call(&mut store, (0,))?.0,
            tail.call(&mut store, (&[1],))?.0,
        ] {
            assert!(empty.is_empty());
        }
        assert_eq!(shown.call(&mut store, (&[], 0))?, (0,));

        // what an interrupted call held is lost with its instance
        let stopped = shown.call(&mut store, (&bytes, -1)).expect_err("stopped");
        assert!(format!("{stopped:?}").contains("the host stops"));
        assert!(filled.call(&mut store, (1,)).is_err());

        // one large list: whole, or the call ends
        let large = payload(20 << 20);
        for (limit, fits) in [(128, true), (48, false)] {
            let mut store = limited(&engine, limit << 20);
            let guest = linker.instantiate(&mut store, &component)?;
            let tail = guest.get_typed_func::<(&[u8],), (Vec<u8>,)>(&mut store, "tail")?;
            let ran = tail.call(&mut store, (&large,));
            assert_eq!(ran.is_ok(), fits, "{profile}: {limit} MiB");
            assert!(ran.map_or(true, |(all,)| all == large[1..]), "{profile}");
        }
    }
    Ok(())
}

/// The core module of the program, the first of its component.
fn program(component: &[u8]) -> &[u8] {
    let mut at = 8;
    loop {
        let id = component[at];
        let (mut size, mut shift) = (0, 0);
        loop {
            at += 1;
            size |= usize::from(component[at] & 0x7f) << shift;
            shift += 7;
            if component[at] & 0x80 == 0 {
                break;
            }
        }
        at += 1;
        if id == 1 {
            return &component[at..at + size];
        }
        at += size;
    }
}

fn places(memory: &[u8], bytes: &[u8]) -> usize {
    memory
        .windows(bytes.len())
        .filter(|window| *window == bytes)
        .count()
}

fn word(memory: &[u8], at: usize) -> usize {
    let bytes = memory[at..at + 4].try_into().expect("four bytes");
    usize::try_from(u32::from_le_bytes(bytes)).expect("an address")
}

/// Calls the canonical functions as a host of the component does, and counts
/// the places of a fresh memory that have the bytes. Each is one copy.
#[test]
fn each_side_of_wit_copies_the_bytes_once_per_crossing() -> wasmtime::Result<()> {
    if !require_llvm_tools() {
        return Ok(());
    }
    for profile in PROFILES {
        let engine = Engine::default();
        let module = Module::new(
            &engine,
            program(&component("native_wit_copies", &BOUNDS, profile)),
        )?;
        let mut linker = Linker::<Vec<usize>>::new(&engine);
        linker.func_wrap(
            "cm32p2|host",
            "see",
            |mut caller: Caller<'_, Vec<usize>>, at: i32, count: i32, _depth: i32| {
                let Some(Extern::Memory(memory)) = caller.get_export("memory") else {
                    panic!("the guest exports its memory");
                };
                let memory = memory.data(&caller);
                let at = usize::try_from(at).expect("an address");
                let seen = &memory[at..at + usize::try_from(count).expect("a length")];
                assert_eq!(seen, payload(count));
                let copies = places(memory, seen);
                let sum = total(seen);
                caller.data_mut().push(copies);
                sum
            },
        )?;
        linker.func_wrap("cm32p2|host", "given", |_: i32, _: i32| ())?;
        linker.func_wrap("cm32p2|host", "keep", |_: i32, _: i32| 0)?;
        let start = || -> wasmtime::Result<_> {
            let mut store = Store::new(&engine, Vec::new());
            let guest = linker.instantiate(&mut store, &module)?;
            let memory: Memory = guest.get_memory(&mut store, "memory").expect("memory");
            let realloc =
                guest.get_typed_func::<(i32, i32, i32, i32), i32>(&mut store, "cm32p2_realloc")?;
            let bytes = payload(4096);
            // the host copies the argument in
            let at = realloc.call(&mut store, (0, 0, 1, 4096))?;
            memory.write(&mut store, usize::try_from(at)?, &bytes)?;
            assert_eq!(places(memory.data(&store), &bytes), 1);
            Ok((store, guest, memory, at, bytes))
        };

        let (mut store, guest, _, at, bytes) = start()?;
        let shown = guest.get_typed_func::<(i32, i32, i32), i32>(&mut store, "cm32p2||shown")?;
        assert_eq!(shown.call(&mut store, (at, 4096, 0))?, 2 * total(&bytes));
        // the argument of the host, the value of the guest, the argument of the import
        assert_eq!(store.data(), &[3], "{profile}");

        let (mut store, guest, memory, at, bytes) = start()?;
        let tail = guest.get_typed_func::<(i32, i32), i32>(&mut store, "cm32p2||tail")?;
        let post = guest.get_typed_func::<i32, ()>(&mut store, "cm32p2||tail_post")?;
        let result = usize::try_from(tail.call(&mut store, (at, 4096))?)?;
        let data = memory.data(&store);
        let (start_at, count) = (word(data, result), word(data, result + 4));
        // these three, and the slice, which is a value of its own
        assert_eq!((count, places(data, &bytes[1..])), (4095, 4), "{profile}");
        // a write to the argument does not reach the result
        let input = usize::try_from(at)?;
        memory.data_mut(&mut store)[input..input + 4096].fill(0);
        let out = memory.data(&store)[start_at..start_at + count].to_vec();
        assert_eq!(out, bytes[1..]);
        post.call(&mut store, i32::try_from(result)?)?;

        // three bytes of a large value are three bytes on both sides
        let short = guest.get_typed_func::<i32, i32>(&mut store, "cm32p2||short")?;
        let result = usize::try_from(short.call(&mut store, 65536)?)?;
        let data = memory.data(&store);
        let (start_at, count) = (word(data, result), word(data, result + 4));
        assert_eq!(&data[start_at..start_at + count], [1, 2, 3], "{profile}");
        assert_ne!(&data[start_at..start_at + 4], [1, 2, 3, 4], "{profile}");

        // A range that is not in memory traps before anything reads it. The
        // call itself makes memory grow by some pages, so these are far out.
        for (from_end, count, fits) in [
            (-4, 4, true),
            (0, 0, true),
            (-4, 1 << 24, false),
            (-16, -1, false),
        ] {
            let (mut store, guest, memory, ..) = start()?;
            let sum = guest.get_typed_func::<(i32, i32), i32>(&mut store, "cm32p2||sum")?;
            let at = i32::try_from(memory.data_size(&store))? + from_end;
            let ran = sum.call(&mut store, (at, count)).is_ok();
            assert_eq!(ran, fits, "{profile}: {from_end}, {count}");
        }
    }
    Ok(())
}

const RANGE: &str = "\
module Strict exposing (run)

import Buffer
import Buffer.Local
import Buffer.Range exposing (Range)
import UInt8

sum : Range u UInt8 ->{mut u} Int
foreign sum from \"wit:host\" \"sum\"
  retention call
  reviewed \"host@1\"

@export \"run\"
run : Int -> Int
let run n = mut {
  let zero : UInt8 = 0
  match Buffer.Local.make Buffer.one 1 zero with
  | None -> 0
  | Some b ->
    match Buffer.Local.lend b 0 1 sum with
    | Ok sum -> sum
    | Err _ -> n
}
";

const GIVEN: &str = "\
module Strict exposing (run)

import Bytes exposing (Bytes)

sum : Bytes -> Int
foreign pure sum from \"wit:host\" \"sum\"
  owned 0
  reviewed \"host@1\"

@export \"run\"
run : Int -> Int
let run n = n + sum Bytes.empty
";

/// A host that would have the storage of the guest gets no module.
#[test]
fn a_wasm_import_takes_no_loans() {
    let native = "`Strict.sum` lends storage to its host";
    let direct = "`Strict.sum` lends or gives storage to its host";
    for (name, source, environment, said) in [
        ("range", RANGE, "native/wasm32-node", native),
        ("range", RANGE, "native/wasm32-component", native),
        ("range", RANGE, "wasm/node", direct),
        ("range", RANGE, "wasm/component", direct),
        ("given", GIVEN, "wasm/node", direct),
        ("given", GIVEN, "wasm/component", direct),
    ] {
        if environment.starts_with("native/") && !require_llvm_tools() {
            continue;
        }
        let root = project(
            &format!("loan_{name}_{}", environment.replace('/', "_")),
            &[
                ("flick.toml", &manifest(environment)),
                (
                    "world.wit",
                    "package example:loan; world loan { import host: interface { sum: func(bytes: list<u8>) -> s32; } export run: func(n: s32) -> s32; }",
                ),
                ("src/Strict.fl", source),
            ],
        );
        let build = flick_in(&root, &["build", "--offline"]);
        let err = String::from_utf8_lossy(&build.stderr);
        assert!(!build.status.success(), "{name} {environment}: {err}");
        assert!(
            err.contains("FLICK-P012") && err.contains(said),
            "{name} {environment}: {err}"
        );
        assert!(!root.join("dist").exists(), "{name} {environment}");
    }
}
