//! Print generated Flick guest bindings for a WIT world.
use std::env;
use std::io::{self, Write as _};

use anyhow::{Result, bail};
use flick_wit::{generate, plugin_entry};
use wit_parser::Resolve;

fn main() -> Result<()> {
    let args: Vec<_> = env::args().skip(1).collect();
    let (path, world, module, entry) = match args.as_slice() {
        [path, world, module] => (path, world, module, None),
        [flag, path, world, module, hooks, overrides @ ..] if flag == "--plugin-entry" => {
            (path, world, module, Some((hooks, overrides)))
        }
        _ => bail!(
            "usage: flick-wit <wit-path> <world> <module> OR flick-wit --plugin-entry <wit-path> <world> <module> <implementation-module> [hook ...]"
        ),
    };
    let mut resolve = Resolve::default();
    let (pkg, _) = resolve.push_path(path)?;
    let world = resolve.select_world(&[pkg], Some(world))?;
    let source = if let Some((hooks, overrides)) = entry {
        plugin_entry(&resolve, world, module, hooks, overrides)?
    } else {
        generate(&resolve, world, module)?.source
    };
    io::stdout().lock().write_all(source.as_bytes())?;
    Ok(())
}
