//! Run the same memory queries as the core Wasm host through WIT.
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
    let read = guest.get_typed_func::<(i32, i32), (i32,)>(&mut store, "read")?;
    let write = guest.get_typed_func::<(i32, i32), (i32,)>(&mut store, "write")?;
    for line in io::stdin().lock().lines() {
        let line = line?;
        let fields: Vec<_> = line.split_whitespace().collect();
        let [name, a, b] = fields.as_slice() else {
            return Err(format_err!("expected operation and two integers"));
        };
        let operation = match *name {
            "scan" => scan,
            "read" => read,
            "write" => write,
            _ => return Err(format_err!("unknown operation: {name}")),
        };
        let (result,) = operation.call(&mut store, (a.parse()?, b.parse()?))?;
        println!("{result}");
    }
    Ok(())
}
