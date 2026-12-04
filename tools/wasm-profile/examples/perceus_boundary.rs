//! Repeated canonical UTF-16 crossings of a real Flick-produced WIT component.
use std::env;
use std::fs;
use std::time::Instant;

use wasmtime::component::{Component, Linker};
use wasmtime::{Engine, ResourceLimiter, Result, Store, ensure, format_err};

#[derive(Default)]
struct Memory {
    peak: usize,
}

impl ResourceLimiter for Memory {
    fn memory_growing(
        &mut self,
        _current: usize,
        desired: usize,
        _maximum: Option<usize>,
    ) -> Result<bool> {
        self.peak = self.peak.max(desired);
        Ok(true)
    }

    fn table_growing(
        &mut self,
        _current: usize,
        _desired: usize,
        _maximum: Option<usize>,
    ) -> Result<bool> {
        Ok(true)
    }
}

fn main() -> Result<()> {
    let path = env::args_os()
        .nth(1)
        .ok_or_else(|| format_err!("usage: perceus_boundary component.wasm"))?;
    let bytes = fs::read(path)?;
    let engine = Engine::default();
    let component = Component::new(&engine, &bytes)?;
    let mut store = Store::new(&engine, Memory::default());
    store.limiter(|m| m);
    let mut linker = Linker::new(&engine);
    let imported = "λ🍐".repeat(1024);
    linker
        .instance("bench:memory/input")?
        .func_wrap("text", move |_, (_index,): (i32,)| Ok((imported.clone(),)))?;
    let guest = linker.instantiate(&mut store, &component)?;
    let tag = guest.get_typed_func::<(&str,), (String,)>(&mut store, "tag")?;
    let input = "a🍐λ".repeat(1024);
    let expected = format!("{input}!");
    let before = store.data().peak;
    for _ in 0..15 {
        ensure!(
            tag.call(&mut store, (&input,))?.0 == expected,
            "warmup result"
        );
    }
    let warm = store.data().peak;
    let calls = 500;
    let start = Instant::now();
    for _ in 0..calls {
        ensure!(
            tag.call(&mut store, (&input,))?.0 == expected,
            "canonical string contents"
        );
    }
    let elapsed = start.elapsed().as_nanos();
    let export_peak = store.data().peak;
    let measure = guest.get_typed_func::<(i32,), (i32,)>(&mut store, "measure")?;
    let start = Instant::now();
    ensure!(
        measure.call(&mut store, (calls,))?.0 == 3072 * calls,
        "all import results observed"
    );
    let import_ns = start.elapsed().as_nanos();
    println!(
        "{{\"calls\":{calls},\"utf16Units\":{},\"exportNs\":{elapsed},\"initialBytes\":{before},\"warmBytes\":{warm},\"exportPeakBytes\":{export_peak},\"importNs\":{import_ns},\"importPeakBytes\":{},\"componentBytes\":{}}}",
        input.encode_utf16().count(),
        store.data().peak,
        bytes.len()
    );
    Ok(())
}
