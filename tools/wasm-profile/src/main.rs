//! Runs the profile component with the same Wasmtime dependency as the CLI.
use std::env;
use std::fs;
use std::io;
use std::time::Instant;

use wasmtime::component::{Component, Instance, Linker};
use wasmtime::{Config, Engine, Result, Store, bail, ensure};

const CORE: &str = include_str!("../profile.wat");
const WORLD: &str = include_str!("../world.wat");
const DEPTH: u32 = 1_000_000;

#[derive(Default)]
struct Ticks {
    calls: u32,
    weight: u32,
}

fn strings(instance: Instance, store: &mut Store<Ticks>) -> Result<()> {
    let hello = instance.get_typed_func::<(), (String,)>(&mut *store, "hello")?;
    let (message,) = hello.call(&mut *store, ())?;
    ensure!(
        message == "Hello, world!",
        "unexpected greeting {message:?}"
    );
    println!("Wasmtime guest: {message}");
    let echo = instance.get_typed_func::<(&str,), (String,)>(&mut *store, "echo")?;
    let live = instance.get_typed_func::<(), (u32,)>(&mut *store, "live-strings")?;
    for input in ["", "λ", "A𐐷😀Z", "\u{feff}x\0y", &"🍐".repeat(16_128)] {
        let (output,) = echo.call(&mut *store, (input,))?;
        ensure!(input == output, "incorrect UTF-16 round trip");
        ensure!(live.call(&mut *store, ())? == (0,), "live canonical input");
    }
    Ok(())
}

fn tails(instance: Instance, store: &mut Store<Ticks>) -> Result<()> {
    for (name, weight) in [("self-tail", DEPTH), ("mutual-tail", DEPTH / 2 * 3)] {
        let func = instance.get_typed_func::<(u32,), (u32,)>(&mut *store, name)?;
        let mut samples = Vec::new();
        for _ in 0..5 {
            *store.data_mut() = Ticks::default();
            let start = Instant::now();
            let (last,) = func.call(&mut *store, (DEPTH,))?;
            samples.push(start.elapsed().as_micros());
            ensure!(
                last == 0 && store.data().calls == DEPTH && store.data().weight == weight,
                "{name} returned {last} after {} calls of weight {}",
                store.data().calls,
                store.data().weight
            );
        }
        println!("Wasmtime {name} (us) {samples:?}");
    }
    Ok(())
}

fn callbacks(instance: Instance, store: &mut Store<Ticks>) -> Result<()> {
    let start = instance.get_typed_func::<(i32,), (u32,)>(&mut *store, "start")?;
    let finish =
        instance.get_typed_func::<(u32, bool, i32), (Result<i32, i32>,)>(&mut *store, "finish")?;
    let closes = instance.get_typed_func::<(), (u32,)>(&mut *store, "closes")?;
    let mut previous = 0;
    for (index, abort) in [false, true].into_iter().enumerate() {
        let (ticket,) = start.call(&mut *store, (37,))?;
        ensure!(ticket > previous, "reused ticket");
        ensure!(
            start.call(&mut *store, (0,))? == (0,),
            "overwrote a pending continuation"
        );
        ensure!(
            finish.call(&mut *store, (previous, false, 1))? == (Err(-1),),
            "stale event consumed continuation"
        );
        let expected = if abort { Err(5) } else { Ok(42) };
        ensure!(
            finish.call(&mut *store, (ticket, abort, 5))? == (expected,),
            "incorrect outcome"
        );
        ensure!(
            finish.call(&mut *store, (ticket, false, 5))? == (Err(-1),),
            "resumed consumed continuation"
        );
        ensure!(
            closes.call(&mut *store, ())? == (u32::try_from(index)? + 1,),
            "expected one cleanup per owner"
        );
        previous = ticket;
    }
    Ok(())
}

fn main() -> Result<()> {
    let out = env::args_os()
        .nth(1)
        .ok_or_else(|| io::Error::other("expected path for the core Wasm module"))?;
    let core = wat::parse_str(CORE)?;
    fs::write(out, &core)?;
    // Embed the very same core module in the component that Wasmtime runs.
    let inside = CORE.replacen("(module", "(core module", 1);
    let binary = wat::parse_str(WORLD.replace(";; CORE_MODULE", &inside))?;
    let mut config = Config::new();
    config.wasm_tail_call(true).wasm_stack_switching(false);
    let engine = Engine::new(&config)?;
    let callback = wat::parse_str(include_str!("../async.wat"))?;
    match Component::new(&engine, callback) {
        Ok(_) => {
            bail!("embedded engine accepted the async callback component; revisit its profile")
        }
        Err(error) => {
            ensure!(
                format!("{error:#}").contains(
                    "async component functions require the component model async feature"
                ),
                "unexpected async probe error: {error:#}"
            );
            println!("Embedded callback ABI: {error:#}");
        }
    }
    let mut linker = Linker::<Ticks>::new(&engine);
    linker
        .root()
        .func_wrap("tick", |mut cx, (weight,): (u32,)| {
            let ticks = cx.data_mut();
            ticks.calls += 1;
            ticks.weight += weight;
            Ok(())
        })?;
    let mut samples = Vec::new();
    for _ in 0..5 {
        let start = Instant::now();
        let compiled = Component::new(&engine, &binary)?;
        samples.push(start.elapsed().as_micros());
        drop(compiled);
    }
    println!(
        "Wasmtime component compile (us) {samples:?}; component {} bytes, core {} bytes",
        binary.len(),
        core.len()
    );
    let component = Component::new(&engine, &binary)?;
    let mut store = Store::new(&engine, Ticks::default());
    let instance = linker.instantiate(&mut store, &component)?;
    strings(instance, &mut store)?;
    tails(instance, &mut store)?;
    callbacks(instance, &mut store)?;
    for low in [false, true] {
        let mut store = Store::new(&engine, Ticks::default());
        let instance = linker.instantiate(&mut store, &component)?;
        let invalid = instance.get_typed_func::<(bool,), (String,)>(&mut store, "invalid")?;
        let error = invalid
            .call(&mut store, (low,))
            .expect_err("isolated UTF-16 surrogate must fail at the component boundary");
        ensure!(
            error
                .chain()
                .any(|cause| cause.to_string().contains("surrogate")),
            "unexpected error for invalid UTF-16: {error:#}"
        );
    }
    Ok(())
}
