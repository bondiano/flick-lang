//! Generate the SDK class and component exports dispatched to a concrete instance.
use std::fmt::Write as _;

use anyhow::Result;
use wit_parser::{Resolve, WorldId};

use crate::{
    Direction, Names, SignatureSite, Types, ensure_plugin_world, functions, plugin_services,
    valid_module, write_signature,
};

/// The class uses the instance's service row for each synchronous hook.
/// Every WIT export has a real SDK default, including command interface hooks.
pub fn plugin_class(resolve: &Resolve, world: WorldId) -> Result<String> {
    ensure_plugin_world(resolve, world)?;
    let names = Names::for_world(resolve, world);
    let types = Types {
        resolve,
        names: &names,
    };
    let mut source = String::from(
        "module Plugin.Author exposing (..)\n\nimport Bytes\nimport Plugin.Bindings exposing (..)\nimport Plugin.Defaults as Defaults\n\ntype Instance p (r : ServiceRow) = Instance p\n\nclass CompilerPlugin p (r : ServiceRow) | p -> r =\n",
    );
    for f in functions(resolve, world)?
        .into_iter()
        .filter(|f| f.binding.direction == Direction::Export)
    {
        let name = &f.binding.flick_name;
        let args = f.export_args();
        let sig = format!("Instance p r -> {}", f.signature(&types)?);
        write_signature(&mut source, name, &sig, SignatureSite::Method)?;
        writeln!(source, "  let {name} _ {args} = Defaults.{name} {args}")?;
    }
    Ok(source)
}

/// Generate all WIT exports by applying the class methods to `implementation.plugin`.
pub fn class_entry(
    resolve: &Resolve,
    world: WorldId,
    module: &str,
    implementation: &str,
    services: &str,
) -> Result<String> {
    ensure_plugin_world(resolve, world)?;
    valid_module(module)?;
    valid_module(implementation)?;
    let row = format!("{{{}}}", plugin_services(services)?);
    let names = Names::for_world(resolve, world);
    let types = Types {
        resolve,
        names: &names,
    };
    let mut source = format!(
        "module {module} exposing (..)\n\nimport Bytes\nimport Plugin.Bindings exposing (..)\nimport Plugin.Author as Author\nimport {implementation} as Guest\n"
    );
    for f in functions(resolve, world)?
        .into_iter()
        .filter(|f| f.binding.direction == Direction::Export)
    {
        let name = &f.binding.flick_name;
        let args = f.export_args();
        let sig = f.signature(&types)?.replace("{r}", &row);
        writeln!(source, "\n@export \"{}\"", f.binding.canonical_name())?;
        write_signature(&mut source, name, &sig, SignatureSite::Value)?;
        writeln!(
            source,
            "let {name} {args} = Author.{name} Guest.plugin {args}"
        )?;
    }
    Ok(source)
}
