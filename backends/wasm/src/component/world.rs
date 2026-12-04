//! Resolve a WIT world from the backend request's content-addressed inputs.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use flick_backend::{BuildRequest, InputKind, Inputs};
use flick_ir::Program;
use flick_wit::builtin;
use wit_parser::{
    Function, Resolve, SourceMap, UnresolvedPackageGroup, WorldId, WorldItem, WorldKey,
};

use super::{Result, failure, option};

pub(super) struct World {
    pub resolve: Resolve,
    pub id: WorldId,
    pub wasi_command: bool,
}

const WASI_CLI: &str = "package wasi:cli@0.2.0; interface run { run: func() -> result; } world command { export run; }";

fn package(files: &[(&str, &str)]) -> SourceMap {
    let mut group = SourceMap::default();
    for (name, source) in files {
        group.push_str(name, *source);
    }
    group
}

fn parsed(map: SourceMap) -> Result<UnresolvedPackageGroup> {
    map.parse().map_err(|(map, e)| failure(e.render(&map)))
}

impl World {
    pub fn requested(request: &BuildRequest, inputs: &mut dyn Inputs) -> Result<Option<Self>> {
        let path = option(request, "option.wit");
        let name = option(request, "option.world");
        match (path, name, request.target.environment.platform.as_str()) {
            (Some(_), _, "node" | "browser") | (None, Some(_), "node" | "browser") => Err(failure(
                "WIT worlds require wasm/component; the selected core-module environment uses a JavaScript loader",
            )),
            (Some(path), world, _) => Self::resource(request, inputs, path, world).map(Some),
            (None, Some(name @ ("plugin" | "backend")), _) => {
                let (resolve, id) = builtin::world(name).map_err(|e| failure(format!("{e:#}")))?;
                Ok(Some(Self {
                    resolve,
                    id,
                    wasi_command: false,
                }))
            }
            (None, Some(other), _) => Err(failure(format!(
                "supply a WIT file or package for world {other}"
            ))),
            (None, None, "wasi") => Self::from_sources(
                package(&[("cli.wit", WASI_CLI)]),
                Vec::new(),
                Some("command"),
                true,
            )
            .map(Some),
            (None, None, "node" | "browser") => Ok(None),
            _ => Err(failure(
                "a Wasm component needs a WIT file or a built-in world (plugin or backend)",
            )),
        }
    }

    fn from_sources(
        main: SourceMap,
        deps: Vec<SourceMap>,
        name: Option<&str>,
        wasi_command: bool,
    ) -> Result<Self> {
        let mut resolve = Resolve::default();
        let package = resolve
            .push_groups(
                parsed(main)?,
                deps.into_iter().map(parsed).collect::<Result<_>>()?,
            )
            .map_err(|e| failure(resolve.render_error(&e.into())))?;
        let id = resolve
            .select_world(&[package], name)
            .map_err(|e| failure(resolve.render_error(&e)))?;
        Ok(Self {
            resolve,
            id,
            wasi_command,
        })
    }

    fn resource(
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
        path: &str,
        name: Option<&str>,
    ) -> Result<Self> {
        let root = path.trim_start_matches("./").trim_end_matches('/');
        let mut main = SourceMap::default();
        let mut deps = BTreeMap::<String, SourceMap>::new();
        for resource in &request.inputs {
            if resource.kind != InputKind::Resource {
                continue;
            }
            let Some(name) = resource.id.strip_prefix("resource/wit/").filter(|p| {
                Path::new(p)
                    .extension()
                    .is_some_and(|ext| ext.eq_ignore_ascii_case("wit"))
            }) else {
                continue;
            };
            let relative = if name == root {
                name.rsplit('/').next().unwrap_or(name)
            } else if let Some(subpath) = name.strip_prefix(root).and_then(|p| p.strip_prefix('/'))
            {
                subpath
            } else {
                continue;
            };
            let group = if let Some(dep) = relative.strip_prefix("deps/") {
                deps.entry(dep.split('/').next().unwrap_or(dep).to_owned())
                    .or_default()
            } else if relative.contains('/') {
                continue;
            } else {
                &mut main
            };
            let bytes = inputs
                .read(&resource.id)
                .map_err(|e| failure(format!("cannot read WIT input {name}: {e:?}")))?;
            let source = String::from_utf8(bytes)
                .map_err(|e| failure(format!("invalid WIT input {name}: {e}")))?;
            group.push_str(name, source);
        }
        Self::from_sources(main, deps.into_values().collect(), name, false)
    }

    pub fn functions(&self, imports: bool) -> Vec<(Option<&WorldKey>, &Function)> {
        let world = &self.resolve.worlds[self.id];
        let items = if imports {
            &world.imports
        } else {
            &world.exports
        };
        let mut funcs = Vec::new();
        for (key, item) in items {
            match item {
                WorldItem::Function(func) => funcs.push((None, func)),
                WorldItem::Interface { id, .. } => {
                    funcs.extend(
                        self.resolve.interfaces[*id]
                            .functions
                            .values()
                            .map(|f| (Some(key), f)),
                    );
                }
                WorldItem::Type { .. } => (),
            }
        }
        funcs
    }

    pub fn name(&self, interface: Option<&WorldKey>, func: &Function) -> String {
        match interface {
            Some(key) => format!("{}#{}", self.resolve.name_world_key(key), func.name),
            None => func.name.clone(),
        }
    }

    pub fn is_plugin(&self) -> bool {
        let world = &self.resolve.worlds[self.id];
        world.name == "plugin"
            && world.package.is_some_and(|id| {
                let name = &self.resolve.packages[id].name;
                name.namespace == "flick" && name.name == "plugin"
            })
    }

    pub fn check(&self, program: &Program, request: &BuildRequest) -> Result<()> {
        if self.is_plugin() {
            for option in &request.target.options {
                if let Some(permission) = option.key.strip_prefix("plugin.requires.")
                    && let Some(export) = request.exports.iter().find(|e| e.name == option.value)
                {
                    super::abi::check_permission(request, permission, &export.name, export.span)?;
                }
            }
        }
        if self.wasi_command {
            if request.entries.is_empty() {
                return Err(failure("the wasm/wasi target needs an entry with main"));
            }
            for entry in &request.entries {
                super::abi::check_entry(program, &entry.symbol)?;
            }
            return Ok(());
        }
        let mut remaining: BTreeMap<_, _> = request
            .exports
            .iter()
            .map(|e| (e.name.as_str(), e))
            .collect();
        if remaining.len() != request.exports.len() {
            return Err(failure(
                "more than one Flick function declares the same WIT export",
            ));
        }
        let mut missing = BTreeSet::new();
        for (interface, func) in self.functions(false) {
            let name = self.name(interface, func);
            if let Some(export) = remaining.remove(name.as_str()) {
                super::abi::check_export(self, program, func, export)?;
            } else {
                missing.insert(name);
            }
        }
        if !missing.is_empty() {
            return Err(failure(format!(
                "missing Flick implementations for WIT exports: {}",
                missing.into_iter().collect::<Vec<_>>().join(", ")
            )));
        }
        if let Some((name, export)) = remaining.first_key_value() {
            let mut found = failure(format!("the selected WIT world has no export {name}"));
            found[0].span = Some(export.span);
            return Err(found);
        }
        Ok(())
    }
}
