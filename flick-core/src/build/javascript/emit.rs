//! Native JavaScript build orchestration (`emit` and shared per-build context).

use std::collections::{BTreeMap, HashMap, HashSet};
use std::iter;

use super::super::Backend;
#[cfg(feature = "native-project")]
use super::super::runner_file;
#[cfg(not(target_arch = "wasm32"))]
use super::super::target_preflight;
use super::super::{
    Artifact, Settings, bridge_select, builtin_modules_of, effects,
    optimized_builtin_with_primitives, published_interfaces,
};
use super::module::{compiled_module, declarations, dts_path};
use super::runner::entry_runners;
use super::{foreign_specifier, preflight};
#[cfg(not(target_arch = "wasm32"))]
use crate::codegen::ts::Typing;
use crate::codegen::{self, EffectBridge, Known, Options, Resolved};
use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::iface::Interface;
#[cfg(not(target_arch = "wasm32"))]
use crate::project::target_preflight::prune_compilation_for_env;
use crate::project::{Compilation, Compiled};
use crate::source::SourceMap;
use crate::types::NativeOverrideEnv;
use crate::{ir, types};
use flick_backend_js::codegen::{collect_adapter_stubs, reachable_builtin_items};
use flick_backend_support::opt::eval::ReviewedPrimitives;

/// The output of a compilation, and what it could not write: exports
/// without a TypeScript form under `--emit-dts`.
#[allow(clippy::too_many_lines)]
pub fn emit(
    compilation: &Compilation,
    sources: &SourceMap,
    settings: &Settings,
) -> (Vec<Artifact>, Vec<Diagnostic>) {
    #[cfg(not(feature = "native-project"))]
    let _ = sources;
    let mut diagnostics = Vec::new();
    preflight(compilation, sources, settings, &mut diagnostics);
    if !diagnostics.is_empty() {
        return (Vec::new(), diagnostics);
    }
    #[cfg(not(target_arch = "wasm32"))]
    let pruned = prune_for_settings(compilation, sources, settings);
    #[cfg(not(target_arch = "wasm32"))]
    let compilation = &pruned;
    let modules = &compilation.modules;
    let builtin_names: Vec<&str> = types::builtin_sources().iter().map(|(n, _)| *n).collect();
    let path = super::module_paths(compilation, settings.typescript);
    let paths: BTreeMap<String, String> = (modules.iter())
        .flat_map(|m| {
            let prefixes = m.ir.initialization.prefixes.iter();
            let parts = prefixes.map(|p| codegen::prefix_key(&m.name, p.before));
            iter::once(m.name.clone()).chain(parts)
        })
        .map(|m| (m.clone(), path(&m)))
        .collect();
    let packages = module_packages(modules, settings.package);
    let package = |m: &str| packages.get(m).cloned();
    let published_interfaces =
        match published_interfaces(compilation, settings.package, settings.root, None) {
            Ok(interfaces) => interfaces,
            Err(error) => return interface_failure(diagnostics, error),
        };
    let interface_of = |m: &str| published_interfaces.get(m).cloned();
    let foreign =
        |module: &str, spec: &str| shipped_specifier(compilation, settings, &path, module, spec);
    let by_class = settings.backend == Backend::Rt;
    let any_interface = |m: &str| {
        interface_of(m).or_else(|| {
            types::builtins_of(by_class)
                .iter()
                .find(|i| i.module == m)
                .cloned()
        })
    };
    let resolved = resolved(compilation, by_class, &foreign);
    let effect_bridge =
        bridge_select::select(compilation, settings.effect_bridge, settings.runners);
    let (workers, direct) = exports(
        settings.release,
        modules,
        &any_interface,
        by_class,
        effect_bridge,
        &resolved,
    );
    let own: Vec<&str> = modules.iter().map(|m| m.name.as_str()).collect();
    let lang = ir::lang_items_of(&own);
    let known = Known::of_program(&lang, &own);
    #[cfg(not(target_arch = "wasm32"))]
    let typing = Typing {
        interface: &any_interface,
        package: &package,
        foreign: &foreign,
        path: &path,
        rt: by_class,
        natives: compilation.native_overrides.as_ref(),
    };
    // each module gets its own as the build writes it (see `typed_options`)
    #[cfg(not(target_arch = "wasm32"))]
    let untyped = BTreeMap::new();
    let adapter_stubs = collect_adapter_stubs(
        builtin_modules_of(by_class),
        &resolved,
        by_class,
        effect_bridge,
    );
    let mut types = codegen::TypeDecls::new();
    let all_modules: Vec<_> = compilation
        .modules
        .iter()
        .map(|m| (*m.ir).clone())
        .chain(builtin_modules_of(by_class).iter().cloned())
        .collect();
    for m in compilation
        .modules
        .iter()
        .map(|m| &*m.ir)
        .chain(builtin_modules_of(by_class))
    {
        for decl in &m.types {
            types.insert((m.name.as_str(), decl.name.as_str()), decl);
        }
    }
    let sync_foreigns = codegen::collect_sync_foreigns(
        &all_modules,
        &resolved,
        settings.backend == Backend::Rt,
        effect_bridge,
    );
    let options = Options {
        builtins: &builtin_names,
        paths: Some(&paths),
        packages: &packages,
        resolved: &resolved,
        #[cfg(not(target_arch = "wasm32"))]
        typescript: settings.typescript.then_some(&untyped),
        #[cfg(target_arch = "wasm32")]
        typescript: None,
        release: settings.release,
        workers: &workers,
        direct: &direct,
        labels: settings.extras.labels,
        rt: settings.backend == Backend::Rt,
        effect_bridge,
        lang: &known,
        adapter_stubs: Some(&adapter_stubs),
        types: Some(&types),
        sync_foreigns: Some(&sync_foreigns),
    };
    let primitives = settings
        .release
        .then(|| reviewed_primitives(modules, by_class, &known, options.effect_bridge, &resolved));
    let mut out = Vec::new();
    #[cfg(feature = "native-project")]
    out.push(package_json(settings));
    let layout = codegen::RuntimeLayout::new(compilation.modules.iter().map(|m| &*m.ir));
    let ctx = Context {
        layout: &layout,
        modules: &compilation.modules,
        settings,
        #[cfg(feature = "native-project")]
        sources,
        options: &options,
        primitives: primitives.as_ref(),
        #[cfg(not(target_arch = "wasm32"))]
        typing: settings.typescript.then_some(&typing),
        path: &path,
        package: &package,
        foreign: &foreign,
        published_interfaces: &published_interfaces,
        any_interface: &any_interface,
        natives: compilation.native_overrides.as_ref(),
    };
    // a built-in runner is written like any module the program imports
    let mut imports: Vec<String> = settings.runners.iter().map(|(_, r)| r.clone()).collect();
    let optimized_own = match own_modules(&ctx, compilation, &mut out, &mut diagnostics) {
        Ok((own, optimized)) => {
            imports.extend(own);
            optimized
        }
        Err(error) => return interface_failure(diagnostics, error),
    };
    builtins(&ctx, imports, &optimized_own, &known, &mut out);
    entry_runners(settings, modules, &path, &mut out, &mut diagnostics);
    (out, diagnostics)
}

fn interface_failure(
    mut diagnostics: Vec<Diagnostic>,
    error: String,
) -> (Vec<Artifact>, Vec<Diagnostic>) {
    diagnostics.push(Diagnostic::new(codes::P010, Severity::Error, error));
    (Vec::new(), diagnostics)
}

fn module_packages(modules: &[Compiled], default: Option<&str>) -> BTreeMap<String, String> {
    let mut packages = BTreeMap::new();
    for c in modules {
        if let Some(package) = c.ir.package.as_deref().or(c.package.as_deref()).or(default) {
            packages.insert(c.name.clone(), package.to_owned());
        }
    }
    packages
}

fn reviewed_primitives(
    modules: &[Compiled],
    by_class: bool,
    known: &Known<'_>,
    bridge: EffectBridge,
    resolved: &[Resolved],
) -> ReviewedPrimitives {
    let is_builtin = |owner: &str| !modules.iter().any(|m| m.name == owner);
    ReviewedPrimitives::for_js(
        builtin_modules_of(by_class),
        &is_builtin,
        known,
        by_class,
        bridge,
        &|module, spec| {
            resolved
                .iter()
                .find(|r| r.module == module && r.spec == spec)
                .map(|r| r.specifier.as_str())
        },
    )
}

#[cfg(not(target_arch = "wasm32"))]
fn prune_for_settings(
    compilation: &Compilation,
    sources: &SourceMap,
    settings: &Settings,
) -> Compilation {
    let env = target_preflight::resolved_from_settings(compilation, settings);
    prune_compilation_for_env(compilation, sources, settings.backend == Backend::Rt, &env)
}

/// The specifiers of the foreign modules of `compilation` and the built-in
/// modules that the build resolves, by module and specifier: one named
/// relative to its module or shipped beside it. The JS backend resolves the others, a package's, itself.
fn resolved(
    compilation: &Compilation,
    by_class: bool,
    foreign: &dyn Fn(&str, &str) -> String,
) -> Vec<Resolved> {
    let own = compilation.modules.iter().map(|c| &*c.ir);
    let mut out: Vec<Resolved> = Vec::new();
    for module in own.chain(builtin_modules_of(by_class)) {
        for item in &module.items {
            let ir::ItemKind::Foreign(f) = &item.kind else {
                continue;
            };
            let Some(spec) = f.binding.from() else {
                continue;
            };
            let relative = spec.starts_with("./") || spec.starts_with("../");
            let known = |r: &Resolved| r.module == module.name && r.spec == spec;
            if (relative || compilation.shipped_foreign(&module.name, spec).is_some())
                && !out.iter().any(known)
            {
                out.push(Resolved {
                    module: module.name.clone(),
                    spec: spec.to_owned(),
                    specifier: foreign(&module.name, spec),
                });
            }
        }
    }
    out
}

/// The specifier `module` writes for its foreign file `spec`: a library's
/// own file ships beside its module, so its spelling holds.
fn shipped_specifier(
    compilation: &Compilation,
    settings: &Settings,
    path: &dyn Fn(&str) -> String,
    module: &str,
    spec: &str,
) -> String {
    if compilation.shipped_foreign(module, spec).is_some() {
        spec.to_owned()
    } else {
        foreign_specifier(settings, path, module, spec)
    }
}

/// The output of the program's own modules; what they import and their optimized IR.
fn own_modules(
    ctx: &Context,
    compilation: &Compilation,
    out: &mut Vec<Artifact>,
    diagnostics: &mut Vec<Diagnostic>,
) -> Result<(Vec<String>, HashMap<usize, ir::Module>), String> {
    let mut imports = Vec::new();
    let mut optimized_own = HashMap::new();
    for (idx, module) in compilation.modules.iter().enumerate() {
        let (mod_imports, opt_mod) = compiled_module(ctx, module, out, diagnostics)?;
        imports.extend(mod_imports);
        if let Some(opt_mod) = opt_mod {
            optimized_own.insert(idx, opt_mod);
        }
    }
    Ok((imports, optimized_own))
}

#[cfg(feature = "native-project")]
/// `package.json` of the output. Top-level initialization is pure
/// (spec 11): only the runner of an app runs anything when loaded.
fn package_json(settings: &Settings) -> Artifact {
    let side_effects = if settings.entries.is_empty() {
        "false".to_owned()
    } else {
        let runners: Vec<String> = settings
            .entries
            .iter()
            .map(|(name, _)| format!("\"./{}\"", runner_file(name, settings.typescript)))
            .collect();
        format!("[{}]", runners.join(", "))
    };
    Artifact {
        path: "package.json".to_owned(),
        contents: format!("{{ \"type\": \"module\", \"sideEffects\": {side_effects} }}\n"),
    }
}

/// Workers by module and value, and direct methods by module, instance
/// and method.
type Exports = (
    HashMap<(String, String), codegen::Worker>,
    HashSet<(String, String, String)>,
);

/// In release, what each module of the build and each built-in module
/// exports for a full application or a canonical method call in another
/// module, from its reference lowering: the worker `name$n` of a value, as
/// its `.iface` summaries say, and the constants of instance methods.
fn exports(
    release: bool,
    modules: &[Compiled],
    any_interface: &dyn Fn(&str) -> Option<Interface>,
    by_class: bool,
    effect_bridge: codegen::EffectBridge,
    resolved: &[Resolved],
) -> Exports {
    let mut out = Exports::default();
    if !release {
        return out;
    }
    let program: Vec<_> = (modules.iter().map(|c| &*c.ir))
        .chain(builtin_modules_of(by_class))
        .collect();
    let layouts = codegen::program_layouts(&program);
    let own = modules.iter().map(|c| (&c.name, &c.ir.items));
    let builtin = builtin_modules_of(by_class)
        .iter()
        .map(|m| (&m.name, &m.items));
    for (module, items) in own.chain(builtin) {
        let Some(interface) = any_interface(module) else {
            continue;
        };
        let layout = |name: &str| (layouts.get(&(module.clone(), name.to_owned()))).copied();
        let foreign_spec = |spec: &str| {
            resolved
                .iter()
                .find(|r| r.module == *module && r.spec == spec)
                .map_or_else(
                    || effects::runtime_specifier(by_class, spec),
                    |r| r.specifier.clone(),
                )
        };
        for (name, worker) in items.iter().filter_map(|item| {
            codegen::exported_worker_for(item, &layout, by_class, effect_bridge, &foreign_spec)
        }) {
            if interface.exports_runtime_value(name) {
                out.0.insert((module.clone(), name.to_owned()), worker);
            }
        }
        for (instance, method) in items.iter().flat_map(codegen::direct_methods) {
            out.1
                .insert((module.clone(), instance.to_owned(), method.to_owned()));
        }
    }
    out
}

/// The built-in modules the build's modules import, directly or through
/// one another. `.d.ts` files of other modules may name the types of any
/// built-in module, so with them every built-in module is written whole.
fn builtins(
    ctx: &Context,
    imports: Vec<String>,
    optimized_own: &HashMap<usize, ir::Module>,
    lang: &Known<'_>,
    out: &mut Vec<Artifact>,
) {
    let dts = ctx.settings.extras.dts;
    let by_class = ctx.settings.backend == Backend::Rt;
    let mut pending = imports;
    let lowered = builtin_modules_of(by_class);
    let own_count = ctx.modules.len();
    let reached = (!dts).then(|| {
        let all_ir: Vec<&ir::Module> = ctx
            .modules
            .iter()
            .enumerate()
            .map(|(i, m)| optimized_own.get(&i).unwrap_or(&m.ir))
            .chain(lowered.iter())
            .collect();
        let own_names: HashSet<&str> = ctx.modules.iter().map(|m| m.name.as_str()).collect();
        let runner_modules: HashSet<&str> = ctx
            .settings
            .runners
            .iter()
            .map(|(_, r)| r.as_str())
            .collect();
        let is_root = |name: &str| own_names.contains(name) || runner_modules.contains(name);
        reachable_builtin_items(&all_ir, &is_root, &[], lang)
    });
    if dts {
        pending = lowered.iter().map(|module| module.name.clone()).collect();
    }
    let builtin_primitives = (!dts).then_some(ctx.primitives).flatten();
    let mut written = HashSet::new();
    while let Some(name) = pending.pop() {
        let Some((builtin_idx, module)) = lowered.iter().enumerate().find(|(_, m)| m.name == name)
        else {
            continue;
        };
        if !written.insert(name) {
            continue;
        }
        let mod_idx = own_count + builtin_idx;
        let pruned = reached.as_ref().map(|r| {
            let mut copy = module.clone();
            copy.items = module
                .items
                .iter()
                .enumerate()
                .filter(|(i, _)| r.items.contains(&(mod_idx, *i)))
                .map(|(_, item)| item.clone())
                .collect();
            copy
        });
        let candidate = pruned.as_ref().unwrap_or(module);
        let iface = (ctx.any_interface)(&module.name);
        let extra = reached.as_ref().map(|r| &r.external_refs);
        let optimized = builtin_primitives.map(|prims| {
            let exported_val = |n: &str| {
                iface.as_ref().is_some_and(|i| i.exports_runtime_value(n))
                    || extra.is_some_and(|refs| {
                        refs.iter().any(|(m, item)| m == &module.name && item == n)
                    })
            };
            optimized_builtin_with_primitives(
                ctx.modules,
                candidate,
                by_class,
                &exported_val,
                prims,
            )
        });
        let emitted = optimized.as_ref().unwrap_or(candidate);
        let output = typed_options(ctx, emitted, |options| codegen::js(emitted, options));
        pending.extend(output.imports);
        out.push(Artifact {
            path: (ctx.path)(&module.name),
            contents: output.code,
        });
        if dts
            && let Some((text, _)) = declarations(
                &module.name,
                ctx.any_interface,
                ctx.package,
                ctx.path,
                ctx.foreign,
                by_class,
            )
        {
            out.push(Artifact {
                path: dts_path(&(ctx.path)(&module.name)),
                contents: text,
            });
        }
    }
}

/// What the compilation of every module shares.
pub(super) struct Context<'a> {
    pub(super) layout: &'a codegen::RuntimeLayout,
    pub(super) modules: &'a [Compiled],
    pub(super) settings: &'a Settings<'a>,
    #[cfg(feature = "native-project")]
    pub(super) sources: &'a SourceMap,
    options: &'a Options<'a>,
    pub(super) primitives: Option<&'a ReviewedPrimitives>,
    /// In TypeScript, what projects the types of a module's exports.
    #[cfg(not(target_arch = "wasm32"))]
    typing: Option<&'a Typing<'a>>,
    pub(super) path: &'a dyn Fn(&str) -> String,
    pub(super) package: &'a dyn Fn(&str) -> Option<String>,
    pub(super) foreign: &'a dyn Fn(&str, &str) -> String,
    pub(super) published_interfaces: &'a BTreeMap<&'a str, Interface>,
    pub(super) any_interface: &'a dyn Fn(&str) -> Option<Interface>,
    /// The environment the build selected `@native` clauses in.
    pub(super) natives: Option<&'a NativeOverrideEnv>,
}

/// `js` with the options of `module`'s code: in TypeScript they hold the
/// types of its exports, projected here, for the modules the build writes
/// and no others.
#[cfg(not(target_arch = "wasm32"))]
pub(super) fn typed_options<R>(
    ctx: &Context,
    module: &ir::Module,
    js: impl FnOnce(&Options) -> R,
) -> R {
    let typed = ctx.typing.map(|typing| typing.prepare(module));
    js(&Options {
        typescript: typed.as_ref().or(ctx.options.typescript),
        ..*ctx.options
    })
}

#[cfg(target_arch = "wasm32")]
pub(super) fn typed_options<R>(
    ctx: &Context,
    _module: &ir::Module,
    js: impl FnOnce(&Options) -> R,
) -> R {
    js(ctx.options)
}
