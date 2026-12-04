//! Print generated Flick guest bindings or a compiler plugin entry module.
use std::env;
use std::io::{self, Write as _};

use anyhow::{Result, bail};
use flick_wit::{class_entry, generate, plugin_class, plugin_entry};
use wit_parser::Resolve;

fn main() -> Result<()> {
    let args: Vec<_> = env::args().skip(1).collect();
    let (mode, args) = match args.split_first() {
        Some((flag, rest)) if flag.starts_with("--") => (flag.as_str(), rest),
        _ => ("", args.as_slice()),
    };
    let [path, name, rest @ ..] = args else {
        bail!("expected a WIT path and world");
    };
    let mut resolve = Resolve::default();
    let (pkg, _) = resolve.push_path(path)?;
    let world = resolve.select_world(&[pkg], Some(name))?;
    let source = match (mode, rest) {
        ("", [module]) => generate(&resolve, world, module)?.source,
        ("--plugin-entry", [module, hooks, overrides @ ..]) => {
            plugin_entry(&resolve, world, module, hooks, overrides)?
        }
        ("--plugin-class", []) => plugin_class(&resolve, world)?,
        ("--plugin-class-entry", [module, guest]) => {
            class_entry(&resolve, world, module, guest, "")?
        }
        ("--plugin-class-entry", [module, guest, services]) => {
            class_entry(&resolve, world, module, guest, services)?
        }
        _ => bail!(
            "expected <wit> <world> <module>, --plugin-entry <wit> <world> <module> <hooks> [override ...], --plugin-class <wit> <world>, or --plugin-class-entry <wit> <world> <module> <guest> [ReadFile+Env+Fetch]"
        ),
    };
    io::stdout().lock().write_all(source.as_bytes())?;
    Ok(())
}
