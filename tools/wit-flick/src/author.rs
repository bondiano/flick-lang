//! Generate the SDK class and component exports dispatched to a concrete instance.
use std::fmt::{self, Write as _};

use anyhow::Result;
use wit_parser::{Resolve, WorldId};

use crate::{
    Direction, GuestFunction, Names, SignatureSite, Types, ensure_plugin_world, field_name,
    functions, plugin_services, valid_module, write_signature,
};

impl GuestFunction<'_> {
    // The instance adds one argument to class methods. Standalone editor
    // hooks still take their four original arguments.
    fn request_type(&self, method: bool) -> Option<&'static str> {
        match self.binding.flick_name.as_str() {
            "complete" if method => Some("CompletionRequest"),
            "hover" if method => Some("HoverRequest"),
            "derive" => Some("DeriveRequest"),
            _ => None,
        }
    }

    fn request_fields(&self) -> impl Iterator<Item = String> {
        self.function.params.iter().map(|p| match p.name.as_str() {
            "class" => "class_name".into(),
            "module" => "module_types".into(),
            name => field_name(name),
        })
    }

    /// Only the exported function sees the positional WIT arguments.
    pub(super) fn write_hook(
        &self,
        source: &mut String,
        target: &str,
        instance: Option<&str>,
    ) -> fmt::Result {
        let name = &self.binding.flick_name;
        let args = self.export_args();
        let receiver = instance.map_or(String::new(), |v| format!(" {v}"));
        let call = format!("{target}.{name}{receiver}");
        if self.request_type(instance.is_some()).is_some() {
            let fields = self
                .request_fields()
                .enumerate()
                .map(|(i, field)| format!("{field} = arg{i}"))
                .collect::<Vec<_>>()
                .join("; ");
            writeln!(
                source,
                "let {name} {args} =\n  let request = {{ {fields} }}\n  {call} request"
            )
        } else {
            writeln!(source, "let {name} {args} = {call} {args}")
        }
    }
}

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
        "module Plugin.Author exposing (..)\n\nimport Bytes\nimport Plugin.Bindings exposing (..)\nimport Plugin.Defaults as Defaults\nimport Plugin.Requests exposing (..)\n\ntype Instance p (r : ServiceRow) = Instance p\n\nclass CompilerPlugin p (r : ServiceRow) | p -> r =\n",
    );
    for f in functions(resolve, world)?
        .into_iter()
        .filter(|f| f.binding.direction == Direction::Export)
    {
        let name = &f.binding.flick_name;
        let (sig, args, defaults) = if let Some(request) = f.request_type(true) {
            let result = f.result_type(&types)?;
            let defaults = if f.request_type(false).is_some() {
                "req".into()
            } else {
                f.request_fields()
                    .map(|field| format!("req.{field}"))
                    .collect::<Vec<_>>()
                    .join(" ")
            };
            (
                format!("{request} ->{{r}} {result}"),
                "req".into(),
                defaults,
            )
        } else {
            let args = f.export_args();
            (f.signature(&types)?, args.clone(), args)
        };
        write_signature(
            &mut source,
            name,
            &format!("Instance p r -> {sig}"),
            SignatureSite::Method,
        )?;
        writeln!(source, "  let {name} _ {args} = Defaults.{name} {defaults}")?;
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
    // an export that uses no capability is pure
    let row = match plugin_services(services)? {
        row if row.is_empty() => row,
        row => format!("{{{row}}}"),
    };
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
        let sig = f.signature(&types)?.replace("{r}", &row);
        writeln!(source, "\n@export \"{}\"", f.binding.canonical_name())?;
        write_signature(&mut source, name, &sig, SignatureSite::Value)?;
        f.write_hook(&mut source, "Author", Some("Guest.plugin"))?;
    }
    Ok(source)
}
