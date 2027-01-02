//! What a module does when its memory ends, and how much of it a call takes.

use std::fs;

use wasmtime::component::{Component, Linker as ComponentLinker};
use wasmtime::{Engine, Instance, Linker, Module, Store, StoreLimits, Trap};

use super::{PROFILES, Program, built, component, limited, program, require_llvm_tools};

const MEMORY: Program = Program {
    file: "src/Memory.fl",
    source: include_str!("Memory.fl"),
    world: include_str!("memory.wit"),
};

/// The answer of `name`: the number, or the bytes at the address it gives.
fn answer(
    store: &mut Store<StoreLimits>,
    guest: &Instance,
    name: &str,
    arg: i32,
) -> wasmtime::Result<Vec<u8>> {
    let run = guest.get_typed_func::<i32, i32>(&mut *store, &format!("Memory.{name}"))?;
    let got = run.call(&mut *store, arg)?;
    if name != "wire" {
        return Ok(got.to_string().into_bytes());
    }
    let mut ask = |name| -> wasmtime::Result<usize> {
        let ask = guest.get_typed_func::<i32, i32>(&mut *store, name)?;
        Ok(usize::try_from(ask.call(&mut *store, got)?)?)
    };
    let (at, count) = (ask("flick_cabi_bytes_data")?, ask("flick_bytes_len")?);
    let memory = guest.get_memory(&mut *store, "memory").expect("memory");
    Ok(memory.data(&store)[at..at + count].to_vec())
}

/// Whatever is left of its memory, a call gives the right answer or stops.
#[test]
fn a_call_without_memory_stops_or_is_right() -> wasmtime::Result<()> {
    if !require_llvm_tools() {
        return Ok(());
    }
    for profile in PROFILES {
        let root = built("native_memory_ends", &MEMORY, "wasm32-node", profile);
        let engine = Engine::default();
        let module = Module::new(&engine, fs::read(root.join("dist/module.wasm"))?)?;
        let linker = Linker::new(&engine);
        let first = module
            .exports()
            .find_map(|export| export.ty().memory().map(wasmtime::MemoryType::minimum))
            .expect("memory");
        let limit = usize::try_from(first + 4)? * 65536;
        for (name, arg, most, step) in [
            ("wire", 830, 90_000, 512),
            ("tree", 5, 12_000, 64),
            ("asked", 50, 24_000, 128),
        ] {
            let mut store = limited(&engine, usize::MAX);
            let guest = linker.instantiate(&mut store, &module)?;
            let right = answer(&mut store, &guest, name, arg)?;
            let (mut finished, mut stopped) = (0, 0);
            for room in (0..most).step_by(step) {
                let mut store = limited(&engine, limit);
                let guest = linker.instantiate(&mut store, &module)?;
                let take = guest.get_typed_func::<i32, i32>(&mut store, "flick_cabi_bytes_new")?;
                // the heap starts below the first value, and the second takes the rest
                let heap = usize::try_from(take.call(&mut store, 0)?)?;
                take.call(&mut store, i32::try_from(limit - heap - room - 128)?)?;
                match answer(&mut store, &guest, name, arg) {
                    Ok(got) => {
                        assert!(got == right, "{profile}: {name} with {room} bytes");
                        finished += 1;
                    }
                    Err(error) => {
                        let trap = error.downcast_ref::<Trap>();
                        let unreachable = Some(&Trap::UnreachableCodeReached);
                        assert_eq!(trap, unreachable, "{profile}: {name} with {room} bytes");
                        stopped += 1;
                    }
                }
            }
            assert!(
                finished > 0 && stopped > 0,
                "{profile}: {name} finished {finished} times and stopped {stopped} times"
            );
        }
    }
    Ok(())
}

/// A call has as many canonical buffers as its lists need, and lists that are a
/// little larger each time do not use the table of these buffers up.
#[test]
fn a_component_takes_many_lists_and_growing_ones() -> wasmtime::Result<()> {
    if !require_llvm_tools() {
        return Ok(());
    }
    for profile in PROFILES {
        let engine = Engine::default();
        let bytes = component("native_wit_lists", &MEMORY, profile);
        let component = Component::new(&engine, bytes)?;
        let linker = ComponentLinker::new(&engine);
        for (count, each) in [(17, 60_000), (40, 60_000), (3000, 1000)] {
            let mut store = limited(&engine, 16 << 20);
            let guest = linker.instantiate(&mut store, &component)?;
            let total = guest.get_typed_func::<(Vec<Vec<u8>>,), (i32,)>(&mut store, "total")?;
            let lists = vec![vec![7; each]; count];
            let sum = i32::try_from(count * each)?;
            assert_eq!(total.call(&mut store, (lists,))?, (sum,), "{profile}");
        }
        // the counted heap does not join what it gets back: a hole for each call
        let mut store = limited(&engine, 448 << 20);
        let guest = linker.instantiate(&mut store, &component)?;
        let size = guest.get_typed_func::<(&[u8],), (i32,)>(&mut store, "size")?;
        for more in 0..20 {
            let bytes = vec![7; (17 << 20) + more * 65536];
            let all = i32::try_from(bytes.len())?;
            assert_eq!(size.call(&mut store, (&bytes,))?, (all,), "{profile}");
        }
    }
    Ok(())
}

/// Memory grows to hold the value of the guest, so a range that ends outside
/// is refused before.
#[test]
fn a_list_that_is_not_in_memory_is_refused() -> wasmtime::Result<()> {
    if !require_llvm_tools() {
        return Ok(());
    }
    for profile in PROFILES {
        let engine = Engine::default();
        let bytes = component("native_wit_ranges", &MEMORY, profile);
        let module = Module::new(&engine, program(&bytes))?;
        let linker = Linker::new(&engine);
        for name in ["size", "ints", "total", "text"] {
            for (from_end, count, fits) in [
                (-64, 8, true),
                (0, 0, true),
                (-16, 1 << 10, false),
                (-16, 1 << 20, false),
                (-16, 1 << 24, false),
                (-16, (1 << 30) + 1, false),
                (-16, -1, false),
            ] {
                let mut store = Store::new(&engine, ());
                let guest = linker.instantiate(&mut store, &module)?;
                let memory = guest.get_memory(&mut store, "memory").expect("memory");
                let call = guest
                    .get_typed_func::<(i32, i32), i32>(&mut store, &format!("cm32p2||{name}"))?;
                // the last page is new, and nothing of the guest is in it
                memory.grow(&mut store, 1)?;
                let at = i32::try_from(memory.data_size(&store))? + from_end;
                let ran = call.call(&mut store, (at, count)).is_ok();
                assert_eq!(ran, fits, "{profile}: {name} {from_end}, {count}");
            }
        }
    }
    Ok(())
}
