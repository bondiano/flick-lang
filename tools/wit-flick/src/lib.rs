//! Generate typed Flick module source and a symbol map for a synchronous WIT world.

pub mod builtin;
mod names;
mod types;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{self, Write as _};

use anyhow::{Context, Result, ensure};
use wit_parser::{Function, FunctionKind, LiveTypes, Resolve, WorldId, WorldItem, WorldKey};

pub use names::{Names, field_name};
use names::{allocate, valid_module};
use types::Types;
pub use types::is_bytes;

const SOURCE_WIDTH: usize = 100;

#[derive(Clone, Copy)]
enum SignatureSite {
    Value,
    Field,
    Method,
}

fn write_signature(
    source: &mut String,
    name: &str,
    signature: &str,
    site: SignatureSite,
) -> fmt::Result {
    let indent = match site {
        SignatureSite::Value => "",
        SignatureSite::Field | SignatureSite::Method => "  ",
    };
    let line = format!("{indent}{name} : {signature}");
    if line.len() <= SOURCE_WIDTH {
        return writeln!(source, "{line}");
    }
    write!(source, "{indent}{name} :")?;
    if matches!(site, SignatureSite::Field) {
        source.push(' ');
    } else {
        write!(source, "\n{indent}  ")?;
        if matches!(site, SignatureSite::Method)
            && indent.len() + 2 + signature.len() <= SOURCE_WIDTH
        {
            return writeln!(source, "{signature}");
        }
    }
    let mut rest = signature;
    while let Some((argument, arrow)) = rest.split_once(" ->") {
        write!(source, "{argument} ->")?;
        if arrow.starts_with('{') {
            let (effects, result) = arrow.split_once("} ").ok_or(fmt::Error)?;
            write!(source, "{effects}}}")?;
            rest = result;
        } else {
            rest = arrow.trim_start();
        }
        write!(source, "\n{indent}  ")?;
    }
    source.push_str(rest);
    writeln!(source)
}

/// Which side of the guest boundary supplies a function.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Direction {
    Import,
    Export,
}

/// One WIT function and the Flick identifier used in the generated module.
#[derive(Debug)]
pub struct FunctionBinding {
    pub direction: Direction,
    /// The WIT world key of an interface, or `None` for a world-level function.
    pub interface: Option<String>,
    /// Original WIT function name.
    pub name: String,
    /// Name of the imported function or field in the guest's `Exports` record.
    pub flick_name: String,
}

impl FunctionBinding {
    /// Canonical host symbol accepted by a Flick `@export` declaration.
    pub fn canonical_name(&self) -> String {
        self.interface.as_ref().map_or_else(
            || self.name.clone(),
            |interface| format!("{interface}#{}", self.name),
        )
    }
}

/// A generated Flick module and the corresponding names for component glue.
#[derive(Debug)]
pub struct Bindings {
    pub source: String,
    pub names: Names,
    pub functions: Vec<FunctionBinding>,
}

struct GuestFunction<'a> {
    binding: FunctionBinding,
    function: &'a Function,
    /// The import is one of the compiler's deterministic queries or gated host operations.
    compiler: bool,
}

impl GuestFunction<'_> {
    fn export_args(&self) -> String {
        (0..self.function.params.len().max(1))
            .map(|index| format!("arg{index}"))
            .collect::<Vec<_>>()
            .join(" ")
    }

    fn service(&self) -> Option<&'static str> {
        if !self.compiler || self.binding.direction != Direction::Import {
            return None;
        }
        match self.binding.name.as_str() {
            "read-file" => Some("ReadFile"),
            "env" => Some("Env"),
            "fetch" => Some("Fetch"),
            _ => None,
        }
    }

    fn pure(&self) -> bool {
        self.compiler
            && self.binding.direction == Direction::Import
            && matches!(
                self.binding.name.as_str(),
                "parse-expr"
                    | "parse-type"
                    | "parse-pat"
                    | "parse-decl"
                    | "parse-body"
                    | "parse-lines"
                    | "literal-of"
                    | "published"
                    | "published-names"
                    | "in-scope"
            )
    }

    fn signature(&self, types: &Types<'_>) -> Result<String> {
        let f = self.function;
        let mut params = f
            .params
            .iter()
            .map(|p| types.reference(p.ty, false))
            .collect::<Result<Vec<_>>>()?;
        if params.is_empty() {
            params.push("Unit".into());
        }
        let row = if self.binding.direction == Direction::Export {
            "{r}".into()
        } else if let Some(service) = self.service() {
            format!("{{{service}}}")
        } else if self.pure() {
            String::new()
        } else {
            // a host import without a named service may do anything the host does
            "{IO}".into()
        };
        let result = self.result_type(types)?;
        Ok(format!("{} ->{row} {result}", params.join(" -> ")))
    }

    fn result_type(&self, types: &Types<'_>) -> Result<String> {
        self.function
            .result
            .map_or_else(|| Ok("Unit".into()), |ty| types.reference(ty, false))
    }
}

fn functions(resolve: &Resolve, world: WorldId) -> Result<Vec<GuestFunction<'_>>> {
    let world = &resolve.worlds[world];
    let mut entries = Vec::new();
    for (direction, items) in [
        (Direction::Import, &world.imports),
        (Direction::Export, &world.exports),
    ] {
        let mut used = BTreeSet::new();
        // Keep the unqualified names of world-level functions even when an interface
        // function's prefixed name would otherwise take one.
        for (_, item) in items {
            if let WorldItem::Function(f) = item {
                used.insert(field_name(&f.name));
            }
        }
        for (key, item) in items {
            match item {
                WorldItem::Type { .. } => {}
                WorldItem::Function(f) => entries.push(GuestFunction {
                    function: f,
                    compiler: false,
                    binding: FunctionBinding {
                        direction,
                        interface: None,
                        name: f.name.clone(),
                        flick_name: field_name(&f.name),
                    },
                }),
                WorldItem::Interface { id, .. } => {
                    let interface = &resolve.interfaces[*id];
                    let key_name = resolve.name_world_key(key);
                    let prefix = match key {
                        WorldKey::Name(n) => n.as_str(),
                        WorldKey::Interface(_) => interface
                            .name
                            .as_deref()
                            .context("missing WIT interface name")?,
                    };
                    let compiler = interface.name.as_deref() == Some("compiler")
                        && interface.package.is_some_and(|id| {
                            let name = &resolve.packages[id].name;
                            name.namespace == "flick" && name.name == "plugin"
                        });
                    for f in interface.functions.values() {
                        let base = format!("{}_{}", field_name(prefix), field_name(&f.name));
                        entries.push(GuestFunction {
                            function: f,
                            compiler,
                            binding: FunctionBinding {
                                direction,
                                interface: Some(key_name.clone()),
                                name: f.name.clone(),
                                flick_name: allocate(&mut used, &base),
                            },
                        });
                    }
                }
            }
        }
    }
    for entry in &entries {
        ensure!(
            matches!(entry.function.kind, FunctionKind::Freestanding),
            "{} requires a guest ABI outside the synchronous value profile",
            entry.binding.canonical_name()
        );
    }
    Ok(entries)
}

/// Generate guest bindings from a fully resolved WIT world.
///
/// Imported functions are callable Flick foreign declarations. Exported functions
/// are fields of the typed `Exports` contract. The implementation uses each
/// binding's canonical name as its `@export` symbol.
pub fn generate(resolve: &Resolve, world: WorldId, module_name: &str) -> Result<Bindings> {
    valid_module(module_name)?;
    let mut live = LiveTypes::default();
    live.add_world(resolve, world);
    let names = Names::new(resolve, world, &live);
    let types = Types {
        resolve,
        names: &names,
    };
    let entries = functions(resolve, world)?;
    let mut body = String::new();
    for id in names.declarations() {
        types.declare(&mut body, id).with_context(|| {
            format!("generating type {}", names.ty(id).unwrap_or("<anonymous>"))
        })?;
        body.push('\n');
    }
    for service in entries
        .iter()
        .filter_map(GuestFunction::service)
        .collect::<BTreeSet<_>>()
    {
        writeln!(body, "service {service}\n")?;
    }
    let mut fields = String::new();
    for entry in &entries {
        let b = &entry.binding;
        let signature = entry
            .signature(&types)
            .with_context(|| format!("generating {}", b.canonical_name()))?;
        if b.direction == Direction::Export {
            write_signature(&mut fields, &b.flick_name, &signature, SignatureSite::Field)?;
            continue;
        }
        let mode = if entry.pure() { " pure" } else { "" };
        let interface = b.interface.as_deref().unwrap_or("$root");
        write_signature(&mut body, &b.flick_name, &signature, SignatureSite::Value)?;
        writeln!(
            body,
            "foreign{mode} {} from \"wit:{interface}\" \"{}\"",
            b.flick_name, b.name
        )?;
        if entry.function.params.len() != 1 {
            writeln!(body, "  arity {}", entry.function.params.len())?;
        }
        body.push('\n');
    }
    if !fields.is_empty() {
        writeln!(body, "type alias Exports (r : ServiceRow) = {{\n{fields}}}")?;
    }
    let imports = if live
        .iter()
        .any(|id| is_bytes(resolve, &resolve.types[id].kind))
    {
        "import Bytes\n\n"
    } else {
        ""
    };
    Ok(Bindings {
        source: format!("module {module_name} exposing (..)\n\n{imports}{body}"),
        names,
        functions: entries.into_iter().map(|entry| entry.binding).collect(),
    })
}

mod author;
pub use author::{class_entry, plugin_class};

fn ensure_plugin_world(resolve: &Resolve, world: WorldId) -> Result<()> {
    let owner = resolve.worlds[world]
        .package
        .context("plugin world has no package")?;
    ensure!(
        resolve.packages[owner].name.to_string() == "flick:plugin@0.7.0"
            && resolve.worlds[world].name == "plugin",
        "Plugin.Defaults implements flick:plugin/plugin@0.7.0"
    );
    Ok(())
}

fn plugin_services(spec: &str) -> Result<String> {
    if spec.is_empty() {
        return Ok(String::new());
    }
    let labels: Vec<_> = spec.split('+').collect();
    ensure!(
        labels
            .iter()
            .all(|s| matches!(*s, "ReadFile" | "Env" | "Fetch")),
        "unknown plugin capability in {spec}"
    );
    let unique: BTreeSet<_> = labels.iter().collect();
    ensure!(
        unique.len() == labels.len(),
        "duplicate plugin capability in {spec}"
    );
    Ok(labels.join(", "))
}

/// Emit a plugin component's entry module. Selected hooks delegate to the
/// author's implementation and the other hooks use the SDK defaults.
pub fn plugin_entry(
    resolve: &Resolve,
    world: WorldId,
    module: &str,
    implementation: &str,
    overrides: &[String],
) -> Result<String> {
    valid_module(module)?;
    valid_module(implementation)?;
    ensure_plugin_world(resolve, world)?;
    let names = Names::for_world(resolve, world);
    let types = Types {
        resolve,
        names: &names,
    };
    let mut selected = BTreeMap::new();
    for spec in overrides {
        let (hook, services) = spec.split_once('=').unwrap_or((spec, ""));
        let row = if services.is_empty() {
            String::new()
        } else {
            format!("{{{}}}", plugin_services(services)?)
        };
        ensure!(
            selected.insert(hook, row).is_none(),
            "duplicate override for {hook}"
        );
    }
    let mut source = format!(
        "module {module} exposing (..)\n\nimport Bytes\nimport Plugin.Bindings exposing (..)\n"
    );
    if !selected.is_empty() {
        writeln!(source, "import {implementation} as Hooks")?;
    }
    let exports: Vec<_> = functions(resolve, world)?
        .into_iter()
        .filter(|f| f.binding.direction == Direction::Export)
        .collect();
    if exports
        .iter()
        .any(|f| !selected.contains_key(f.binding.flick_name.as_str()))
    {
        writeln!(source, "import Plugin.Defaults as Defaults")?;
    }
    for f in exports {
        let name = &f.binding.flick_name;
        let row = selected.remove(name.as_str());
        let target = if row.is_some() { "Hooks" } else { "Defaults" };
        let signature = f
            .signature(&types)?
            .replace("{r}", &row.unwrap_or_default());
        writeln!(source, "\n@export \"{}\"", f.binding.canonical_name())?;
        write_signature(&mut source, name, &signature, SignatureSite::Value)?;
        f.write_hook(&mut source, target, None)?;
    }
    ensure!(selected.is_empty(), "unknown plugin hooks: {selected:?}");
    Ok(source)
}
