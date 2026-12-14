//! Run the same range queries as the core Wasm host through WIT.
use std::env;
use std::io::{self, BufRead};

use wasmtime::component::{Component, Linker};
use wasmtime::{Engine, Result, Store, format_err};

fn main() -> Result<()> {
    let path = env::args_os()
        .nth(1)
        .ok_or_else(|| format_err!("expected a component path"))?;
    let engine = Engine::default();
    let component = Component::from_file(&engine, path)?;
    let mut store = Store::new(&engine, ());
    let guest = Linker::new(&engine).instantiate(&mut store, &component)?;
    let scan = guest.get_typed_func::<(i32, i32), (i32,)>(&mut store, "scan")?;
    for line in io::stdin().lock().lines() {
        let line = line?;
        let (start, end) = line
            .split_once(' ')
            .ok_or_else(|| format_err!("expected two endpoints"))?;
        let (result,) = scan.call(&mut store, (start.parse()?, end.parse()?))?;
        println!("{result}");
    }
    Ok(())
}
