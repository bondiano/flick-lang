//! WIT world resolution and validation for `native/wasm32-component` and
//! `native/wasm32-wasi` (`#2542`).

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::result;

use flick_backend::{BuildRequest, InputKind, Inputs, Span, Symbol};
use flick_backend_support::Known;
use flick_ir::{IrType, ItemKind, Lang, Program, TypeRef};
use flick_wit::builtin;
use wit_parser::{
    Function, FunctionKind, Resolve, SourceMap, UnresolvedPackageGroup, WorldId, WorldItem,
    WorldKey,
};

use super::{Result, failure, option};

const WASI_CLI: &str = "package wasi:cli@0.2.0; interface run { run: func() -> result; } world command { export run; }";

/// Resolved WIT world requested for a `wasm32-component` or `wasm32-wasi` build.
pub struct WitWorld {
    pub resolve: Resolve,
    pub id: WorldId,
    pub wasi_command: bool,
}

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

fn at(message: String, span: Span) -> Vec<flick_backend::Diagnostic> {
    let mut errors = failure(message);
    errors[0].span = Some(span);
    errors
}

impl WitWorld {
    /// Resolves the requested WIT world for `request`, returning `Ok(None)` for
    /// non-component targets (`linux-*`, `wasm32`, `wasm32-node`, `wasm32-browser`).
    pub fn requested(request: &BuildRequest, inputs: &mut dyn Inputs) -> Result<Option<Self>> {
        let path = option(request, "wit");
        let name = option(request, "world");
        let platform = request.target.environment.platform.as_str();
        match (path, name, platform) {
            (Some(_), _, "wasm32-node" | "wasm32-browser" | "wasm32")
            | (None, Some(_), "wasm32-node" | "wasm32-browser" | "wasm32") => Err(failure(
                "WIT worlds require native/wasm32-component; the selected core-module environment does not package a component",
            )),
            (Some(_), _, p) | (None, Some(_), p)
                if !matches!(p, "wasm32-component" | "wasm32-wasi") =>
            {
                Err(failure(format!(
                    "`--wit` and `--world` require native/wasm32-component, not `{p}`"
                )))
            }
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
            (None, None, "wasm32-wasi") => Self::from_sources(
                package(&[("cli.wit", WASI_CLI)]),
                Vec::new(),
                Some("command"),
                true,
            )
            .map(Some),
            (None, None, "wasm32-component") => Err(failure(
                "a Wasm component needs a WIT file (`--wit`) or a built-in world (`--world plugin` or `--world backend`)",
            )),
            _ => Ok(None),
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

    #[must_use]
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

    #[must_use]
    pub fn name(&self, interface: Option<&WorldKey>, func: &Function) -> String {
        match interface {
            Some(key) => format!("{}#{}", self.resolve.name_world_key(key), func.name),
            None => func.name.clone(),
        }
    }

    #[must_use]
    pub fn is_plugin(&self) -> bool {
        let world = &self.resolve.worlds[self.id];
        world.name == "plugin"
            && world.package.is_some_and(|id| {
                let name = &self.resolve.packages[id].name;
                name.namespace == "flick" && name.name == "plugin"
            })
    }

    /// Rejects async / `WASIp3` functions on synchronous profiles before lowering.
    pub fn validate_sync_profile(&self) -> Result<()> {
        for (is_import, (key, func)) in self
            .functions(true)
            .into_iter()
            .map(|x| (true, x))
            .chain(self.functions(false).into_iter().map(|x| (false, x)))
        {
            if matches!(
                func.kind,
                FunctionKind::AsyncFreestanding
                    | FunctionKind::AsyncMethod(_)
                    | FunctionKind::AsyncStatic(_)
            ) {
                let dir = if is_import { "import" } else { "export" };
                return Err(failure(format!(
                    "async WIT {dir} `{}` requires an async-capable host profile (refused in synchronous profile)",
                    func.name
                )));
            }
            if is_import
                && let Some(k) = key
                && self
                    .resolve
                    .name_world_key(k)
                    .starts_with("wasi:clocks/monotonic-clock@0.3")
            {
                return Err(failure(format!(
                    "WASIp3 import `{}` requires an external async host profile (refused in synchronous profile)",
                    self.resolve.name_world_key(k)
                )));
            }
        }
        Ok(())
    }

    /// Validates exports, WASI entry signature, and plugin permissions.
    pub fn check_contract(&self, program: &Program, request: &BuildRequest) -> Result<()> {
        self.validate_sync_profile()?;
        if self.is_plugin() {
            for opt in &request.target.options {
                if let Some(permission) = opt.key.strip_prefix("plugin.requires.")
                    && let Some(export) = request.exports.iter().find(|e| e.name == opt.value)
                {
                    check_permission(request, permission, &export.name, export.span)?;
                }
            }
        }
        if self.wasi_command {
            if request.entries.is_empty() {
                return Err(failure(
                    "the native/wasm32-wasi target needs an entry with main",
                ));
            }
            for entry in &request.entries {
                check_wasi_entry(program, &entry.symbol)?;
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
            if remaining.remove(name.as_str()).is_none() {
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
            return Err(at(
                format!("the selected WIT world has no export {name}"),
                export.span,
            ));
        }
        Ok(())
    }

    /// Checks plugin grant requirements for a `wit:flick:plugin/compiler@0.7.0` import.
    pub fn check_foreign_grant(
        &self,
        request: &BuildRequest,
        module: &str,
        name: &str,
        span: Span,
    ) -> Result<()> {
        if self.is_plugin() && module == "wit:flick:plugin/compiler@0.7.0" {
            let grant = match name {
                "fetch" => "net",
                "read-file" => "fs-read",
                "env" => "env",
                _ => return Ok(()),
            };
            check_permission(request, grant, name, span)?;
        }
        Ok(())
    }
}

fn check_permission(request: &BuildRequest, grant: &str, name: &str, span: Span) -> Result<()> {
    let key = format!("plugin.grant.{grant}");
    if !request.target.options.iter().any(|o| o.key == key) {
        return Err(at(
            format!(
                "plugin hook {name} requires a {grant} permission in the authoring package's [plugins.<package>] table"
            ),
            span,
        ));
    }
    Ok(())
}

pub(crate) fn find_monomorphic_value<'a>(
    program: &'a Program,
    symbol: &Symbol,
) -> result::Result<&'a TypeRef, String> {
    program
        .modules
        .iter()
        .find(|m| m.name == symbol.module)
        .and_then(|module| {
            module.items.iter().find_map(|item| match &item.kind {
                ItemKind::Value {
                    name,
                    ty,
                    dicts,
                    type_params,
                    ..
                } if name == &symbol.name && dicts.is_empty() && type_params.is_empty() => {
                    ty.as_ref()
                }
                _ => None,
            })
        })
        .ok_or_else(|| {
            format!(
                "Wasm export {}.{} needs a monomorphic Flick value",
                symbol.module, symbol.name
            )
        })
}

fn check_wasi_entry(program: &Program, symbol: &Symbol) -> Result<()> {
    let ty = find_monomorphic_value(program, symbol).map_err(failure)?;
    let IrType::Fun { param, result, .. } = &**ty else {
        return Err(failure(format!(
            "WASI entry {}.{} must take Unit and return Unit",
            symbol.module, symbol.name
        )));
    };
    let lang = Known::of(&program.lang);
    let is_unit = |t: &TypeRef| matches!(&**t, IrType::Named { module, name, args } if args.is_empty() && lang.is(Lang::Unit, module, name));
    if is_unit(param) && is_unit(result) {
        Ok(())
    } else {
        Err(failure(format!(
            "WASI entry {}.{} must take Unit and return Unit",
            symbol.module, symbol.name
        )))
    }
}
