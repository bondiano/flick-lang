//! A build: the checked and lowered modules of a project, compiled to ESM
//! with source maps and `.iface` files, the built-in modules they use, and
//! for an app the runner that starts `main`.

mod bridge_select;
pub use crate::project::builtins::{
    BuiltinModules, BuiltinSource, BuiltinStore, LoweredBuiltin, builtin_bundle_of,
    builtin_declarations, builtin_edges_cached, builtin_module_at, builtin_module_of,
    builtin_modules, builtin_modules_of, keep_builtin_modules,
};
#[cfg(not(target_arch = "wasm32"))]
pub use crate::project::builtins::{builtin_preflight_of, lower_builtins_at, try_builtin_bundle};
#[cfg(not(target_arch = "wasm32"))]
pub use crate::project::target_preflight::BuiltinPreflight;
#[cfg(all(test, not(target_arch = "wasm32"), feature = "native-js"))]
mod capability_tests;
#[cfg(feature = "native-project")]
pub mod go;
#[cfg(test)]
mod inline_tests;
#[cfg(not(feature = "native-project"))]
mod interfaces;
mod javascript;
mod no_alloc;
mod paths;
#[cfg(feature = "native-project")]
mod published;
#[cfg(all(test, feature = "native-js"))]
mod shadowed_tests;
#[cfg(not(target_arch = "wasm32"))]
pub mod target_preflight;

pub use crate::effects;
pub use crate::project::abi::interface;
pub use bridge_select::select as javascript_effect_bridge;
#[cfg(not(feature = "native-project"))]
pub use interfaces::published_interfaces;
#[cfg(feature = "native-js")]
pub use javascript::emit;
pub use javascript::foreign_inputs as javascript_foreign_inputs;
pub use javascript::foreign_specifier as javascript_foreign_specifier;
pub use javascript::module_paths as javascript_module_paths;
pub use javascript::shared_files as javascript_shared_files;
#[cfg(feature = "native-project")]
pub use javascript::source_from_output as javascript_source_from_output;
pub use javascript::{
    EntryFacts, entry_facts as javascript_entries, preflight as javascript_preflight,
};
pub use no_alloc::{unconfirmed_host_stack, unconfirmed_no_alloc};
#[cfg(feature = "native-project")]
pub use published::{Published, published, published_interfaces};

use std::path::{Path, PathBuf};

use paths::specifier;

#[cfg(not(target_arch = "wasm32"))]
use crate::codegen::{EffectBridge, Known, Labels};
#[cfg(target_arch = "wasm32")]
use crate::codegen::{EffectBridge, Labels};
#[cfg(not(target_arch = "wasm32"))]
use crate::project::Compiled;
use crate::project::config::{BackendEnvironment, MAIN_ENTRY};
use crate::source::FileId;
#[cfg(not(target_arch = "wasm32"))]
use crate::{ir, opt, types};
#[cfg(not(target_arch = "wasm32"))]
use flick_backend_support::dict_norm::{InstanceLookup, InstanceSummary, instance_summary};
#[cfg(not(target_arch = "wasm32"))]
use flick_backend_support::opt::eval::{PrimitiveEval, ReviewedPrimitives};

pub use crate::codegen::BUILTIN_DIR;

/// Which JS effect runtime the native JS emitter targets (used by internal
/// emitter tests and the browser playground).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Backend {
    Effect,
    /// Flick's own runtime, without Effect.
    Rt,
}

/// The launcher of the entry `main`, the one `entry` names: a hyphen
/// cannot occur in a module name.
pub const fn runner_path(typescript: bool) -> &'static str {
    if typescript {
        "flick-main.ts"
    } else {
        "flick-main.js"
    }
}

/// The launcher of the entry `name`: `flick-<name>.js`.
pub fn runner_file(name: &str, typescript: bool) -> String {
    format!("flick-{name}.{}", if typescript { "ts" } else { "js" })
}

/// The compiled decoders the runner of the entry `name` installs: those of
/// `main` keep the name a single entry always had.
pub fn schema_aot_file(name: &str) -> String {
    if name == MAIN_ENTRY {
        SCHEMA_AOT.to_owned()
    } else {
        format!("schemas.{name}.aot.js")
    }
}

/// A file of the output, by its path relative to the output directory.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Artifact {
    pub path: String,
    pub contents: String,
}

pub struct Settings<'a> {
    /// The package the project's modules belong to.
    pub package: Option<&'a str>,
    /// The entry points of an app: a runner for each name, starting the
    /// `main` of the module.
    pub entries: &'a [(String, String)],
    pub typescript: bool,
    /// The release profile: the optimizer's passes before code generation.
    pub release: bool,
    /// What else the build writes.
    pub extras: Extras,
    /// How a source map refers to a source file; an absolute path becomes
    /// relative to the map.
    pub source_path: &'a dyn Fn(FileId) -> String,
    /// The directory of a module's source, which a relative foreign module
    /// is resolved against; `None` for a module outside the build.
    pub source_dir: &'a dyn Fn(&str) -> Option<PathBuf>,
    /// The absolute output directory.
    pub out_dir: &'a Path,
    /// The project's root: interfaces name their source relative to it.
    pub root: Option<&'a Path>,
    /// What runs effects: without Effect, compiled code imports the
    /// runtime's `core`.
    pub backend: Backend,
    /// Whether the project has the optional Effect adapter for RT fallbacks.
    pub effect_bridge: EffectBridge,
    /// The module whose `run` starts an entry, by the entry's name; an entry
    /// without one starts the default way.
    pub runners: &'a [(String, String)],
    /// Selected backend/platform for environment-specific preflight.
    pub environment: Option<&'a BackendEnvironment>,
}

/// The opt-in outputs of a build.
#[derive(Debug, Clone, Copy, Default)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "each flag asks for one thing of a build"
)]
pub struct Extras {
    /// Write `A/B.d.ts`, the public TypeScript interface of each module.
    pub dts: bool,
    /// Write `A/B.promise.js`: Promise façades of runtime functions.
    pub promise_facade: bool,
    /// Build for Flick's own runtime, whatever the project's `build.effect`.
    pub rt: bool,
    /// The runner of an app compiles pure codecs ahead of use.
    pub schema_aot: bool,
    /// What a release build labels for debugging tools.
    pub labels: Labels,
}

/// The function `name` of `module`, a module of the build or a built-in one,
/// with its dictionary parameters and body: for the optimizer to copy, or,
/// `kept`, also one that names what its module keeps, for the evaluator to run.
#[cfg(not(target_arch = "wasm32"))]
fn generic_of(
    modules: &[Compiled],
    module: &str,
    name: &str,
    by_class: bool,
    kept: bool,
) -> Option<opt::Generic> {
    if let Some(m) = modules.iter().find(|m| m.name == module) {
        return opt::names_only(&m.ir, name, &|n| {
            kept || m.interface.exports_runtime_value(n)
        });
    }
    let ir = &builtin_module_of(module, by_class)?.module;
    let interface = types::builtins_of(by_class)
        .iter()
        .find(|i| i.module == module)?;
    opt::names_only(ir, name, &|n| kept || interface.exports_runtime_value(n))
}

/// How many arguments `name` of `module` takes before its body runs, for
/// the optimizer: a module of the build, else a built-in one.
#[cfg(not(target_arch = "wasm32"))]
fn arity_of(modules: &[Compiled], module: &str, name: &str, by_class: bool) -> Option<usize> {
    let items = match modules.iter().find(|m| m.name == module) {
        Some(m) => &m.ir.items,
        None => &builtin_module_of(module, by_class)?.module.items,
    };
    (items.iter().filter_map(opt::arity)).find_map(|(n, arity)| (n == name).then_some(arity))
}

/// The module of compiled decoders an app's runner installs.
pub const SCHEMA_AOT: &str = "schemas.aot.js";

/// Whether a JS build ships the file `path` of a library into its output: a
/// foreign JS module or its TypeScript declarations.
#[cfg(feature = "native-project")]
pub fn js_ships(path: &str) -> bool {
    [".mjs", ".cjs", ".d.mts", ".d.cts", ".d.ts"]
        .iter()
        .any(|end| path.ends_with(end))
}

/// The IR of `module` of the build `modules` as a release build optimizes
/// it, for every target alike; `by_class` is the mode the build is checked in.
#[cfg(not(target_arch = "wasm32"))]
pub fn optimized(modules: &[Compiled], module: &Compiled, by_class: bool) -> ir::Module {
    optimizer(modules, by_class)(module)
}

/// [`optimized`] for many modules of one build: what they share is found once.
#[cfg(not(target_arch = "wasm32"))]
pub fn optimizer(
    modules: &[Compiled],
    by_class: bool,
) -> impl Fn(&Compiled) -> ir::Module + Sync + '_ {
    let own: Vec<&str> = modules.iter().map(|m| m.name.as_str()).collect();
    let table = ir::lang_items();
    let mut names: Vec<&str> = vec!["Int", "String", "List", "List.Core"];
    let known = Known::of_program(&table, &own);
    names.extend(
        [flick_ir::Lang::Instances, flick_ir::Lang::Option]
            .into_iter()
            .filter_map(|role| known.get(role).map(|(module, _)| module)),
    );
    names.sort_unstable();
    names.dedup();
    let reviewed: Vec<ir::Module> = names
        .into_iter()
        .filter_map(|name| builtin_module_of(name, by_class).map(|b| b.module.clone()))
        .collect();
    move |module| {
        let primitives = ReviewedPrimitives::for_js(
            &reviewed,
            &|owner| !own.contains(&owner),
            &Known::of_program(&table, &own),
            by_class,
            EffectBridge::Absent,
            &|_, _| None,
        );
        optimized_with_primitives(modules, module, by_class, &primitives)
    }
}

#[cfg(all(feature = "native-js", not(target_arch = "wasm32")))]
pub(super) fn optimized_builtin_with_primitives(
    modules: &[Compiled],
    module: &ir::Module,
    by_class: bool,
    exported_value: &dyn Fn(&str) -> bool,
    primitives: &dyn PrimitiveEval,
) -> ir::Module {
    let mut ir = module.clone();
    let exported = |name: &str| {
        #[cfg(not(target_arch = "wasm32"))]
        let is_host = module.exports.host.iter().any(|h| h.name == name);
        #[cfg(target_arch = "wasm32")]
        let is_host = false;
        exported_value(name)
            || is_host
            || module
                .initialization
                .prefixes
                .iter()
                .any(|p| p.bindings.iter().any(|n| n == name))
    };
    let generics = |m: &str, name: &str| generic_of(modules, m, name, by_class, false);
    let definitions = |m: &str, name: &str| generic_of(modules, m, name, by_class, true);
    let arity = |m: &str, name: &str| arity_of(modules, m, name, by_class);
    let own: Vec<&str> = modules.iter().map(|m| m.name.as_str()).collect();
    let instances = CompiledInstanceLookup {
        modules,
        current_module: &module.name,
        by_class,
    };
    let _ = opt::optimize_builtin_with_cost_and_instances(
        &mut ir,
        &own,
        &exported,
        &generics,
        &definitions,
        &arity,
        primitives,
        &opt::NoInlineCost,
        &instances,
    );
    ir
}

#[cfg(not(target_arch = "wasm32"))]
pub(super) fn optimized_with_primitives(
    modules: &[Compiled],
    module: &Compiled,
    by_class: bool,
    primitives: &dyn PrimitiveEval,
) -> ir::Module {
    optimized_with_cost(modules, module, by_class, primitives, &opt::NoInlineCost).0
}

#[cfg(not(target_arch = "wasm32"))]
pub(super) fn optimized_with_cost(
    modules: &[Compiled],
    module: &Compiled,
    by_class: bool,
    primitives: &dyn PrimitiveEval,
    inline_cost: &dyn opt::InlineCost,
) -> (ir::Module, opt::ModuleInlineStats) {
    let mut ir = (*module.ir).clone();
    let exported = |name: &str| {
        #[cfg(not(target_arch = "wasm32"))]
        let is_host = module.ir.exports.host.iter().any(|h| h.name == name);
        #[cfg(target_arch = "wasm32")]
        let is_host = false;
        module.interface.exports_runtime_value(name)
            || is_host
            || module
                .ir
                .initialization
                .prefixes
                .iter()
                .any(|p| p.bindings.iter().any(|n| n == name))
    };
    let generics = |m: &str, name: &str| generic_of(modules, m, name, by_class, false);
    let definitions = |m: &str, name: &str| generic_of(modules, m, name, by_class, true);
    let arity = |m: &str, name: &str| arity_of(modules, m, name, by_class);
    let own: Vec<&str> = modules.iter().map(|m| m.name.as_str()).collect();
    let instances = CompiledInstanceLookup {
        modules,
        current_module: &module.name,
        by_class,
    };
    let report = opt::optimize_with_cost_and_instances(
        &mut ir,
        &own,
        &exported,
        &generics,
        &definitions,
        &arity,
        primitives,
        inline_cost,
        &instances,
    );
    (ir, report.inline)
}

#[cfg(not(target_arch = "wasm32"))]
struct CompiledInstanceLookup<'a> {
    modules: &'a [Compiled],
    current_module: &'a str,
    by_class: bool,
}

#[cfg(not(target_arch = "wasm32"))]
impl InstanceLookup for CompiledInstanceLookup<'_> {
    fn lookup_instance(&self, module: &str, name: &str) -> Option<InstanceSummary> {
        if let Some(found) = self.modules.iter().find(|m| m.name == module) {
            return instance_summary(&found.ir, name);
        }
        let builtin = &builtin_module_of(module, self.by_class)?.module;
        instance_summary(builtin, name)
    }

    fn is_value_reachable(&self, module: &str, name: &str) -> bool {
        if module == self.current_module {
            return true;
        }
        if let Some(found) = self.modules.iter().find(|m| m.name == module) {
            return found.interface.exports_runtime_value(name);
        }
        builtin_module_of(module, self.by_class)
            .is_some_and(|b| b.module.exports.values.iter().any(|v| v.name == name))
    }
}

#[cfg(test)]
mod tests {
    use crate::iface::{self, Interface};
    use crate::ir::tests::check_text;

    #[test]
    fn published_memory_requirements_follow_a_private_helper() {
        use flick_ir::{Expr, ExprKind, ItemKind, MemoryEvidence, MemoryProperty, StorageOp};
        fn annotate(expr: &mut Expr) {
            if let ExprKind::Storage(storage) = &mut expr.kind
                && matches!(storage.op, StorageOp::Alloc { .. })
            {
                let mut contract = MemoryEvidence::access(&storage.op).expect("allocation");
                contract.required.push(MemoryProperty::Alignment(32));
                storage.evidence = Some(Box::new(contract));
            }
            expr.each_child_mut(&mut annotate);
        }
        let (mut ir, interface) = check_text(
            "App.Counter",
            "module App.Counter exposing (answer)\n\
             type alias Counter = { mut value : Int }\n\
             new_counter : Int ->{mut s} Local s Counter\n\
             let new_counter n = { value = n }\n\
             answer : Unit -> Int\n\
             let answer () = mut {\n  let c = new_counter 40\n  c.value\n}\n",
        )
        .expect("checked counter");
        for item in &mut ir.items {
            if let ItemKind::Value { name, body, .. } = &mut item.kind
                && name == "new_counter"
            {
                annotate(body);
            }
        }
        let built = super::interface(&ir, &interface, None, &[], &|_| None).expect("public ABI");
        let text = iface::write(&built).expect("publish");
        let imported = iface::read(text.as_bytes(), "App.Counter").expect("import");
        let abi = imported.abi.expect("value summaries");
        assert_eq!(abi.values.len(), 1);
        assert_eq!(abi.values[0].name, "answer");
        assert_eq!(abi.values[0].memory.len(), 1);
        assert!(
            abi.values[0].memory[0]
                .required
                .contains(&MemoryProperty::Alignment(32))
        );
    }

    #[test]
    fn built_interface_has_the_abi_and_round_trips() {
        let (ir, interface) = check_text(
            "App.Shapes",
            "module App.Shapes exposing (Shape(..), area, scale, now)\n\
             type Shape = Circle Float | Rect Float Float\n  deriving Eq, Show\n\
             class Describe a =\n  describe : a -> String\n\
             instance Describe Shape =\n  let describe s = \"shape\"\n\
             area : Shape -> Float\nlet area s =\n  match s with\n  | Circle r -> r * r\n  | Rect w h -> w * h\n\
             scale : Float -> Shape -> Shape\nlet scale k s = Circle k\n\
             now : Unit ->{IO} Float\nforeign now from global \"Date.now\"\n",
        )
        .expect("checks");
        let dependency = Interface {
            module: "Geo".into(),
            ..Interface::default()
        };
        let lookup = |m: &str| (m == "Geo").then(|| dependency.clone());
        let built = super::interface(
            &ir,
            &interface,
            Some("@acme/shapes"),
            &["Geo".into()],
            &lookup,
        )
        .expect("publishable dependency");
        let json = iface::write(&built).expect("publishable interface");
        insta::assert_snapshot!(json);
        let back = iface::read(json.as_bytes(), "App.Shapes").expect("valid");
        assert_eq!(iface::write(&back).expect("publishable interface"), json);
        assert_eq!(
            iface::fingerprint(&back).expect("publishable fingerprint"),
            iface::fingerprint(&built).expect("publishable fingerprint")
        );
        assert_eq!(
            built.dependencies["Geo"],
            iface::fingerprint(&dependency).expect("publishable fingerprint")
        );
    }

    #[test]
    fn summaries_see_through_calls_of_total_values() {
        let (ir, interface) = check_text(
            "Calc",
            "module Calc exposing (..)\n\
             double : Float -> Float\nlet double x = x + x\n\
             quad : Float -> Float\nlet quad x = double (double x)\n\
             adder : Float -> Float -> Float\nlet adder = (+)\n\
             add_one : Float -> Float\nlet add_one = adder 1\n\
             loop : Float -> Float\nlet loop x = loop x\n\
             via_loop : Float -> Float\nlet via_loop x = double (loop x)\n\
             ratio : Float -> Float\nlet ratio = (/ 2)\n\
             via_alias : Float -> Float\nlet via_alias x = add_one (adder 2 x)\n\
             same : Float -> Float\nlet same = quad\n\
             via_same : Float -> Float\nlet via_same x = same x\n",
        )
        .expect("checks");
        let built =
            super::interface(&ir, &interface, None, &[], &|_| None).expect("publishable interface");
        let partial: Vec<(String, bool)> = built
            .abi
            .expect("abi")
            .values
            .into_iter()
            .map(|s| (s.name, s.partial))
            .collect();
        let expected = [
            ("double", false),
            ("quad", false),
            ("adder", false),
            ("add_one", false),
            ("loop", true),
            ("via_loop", true),
            ("ratio", false),
            // a value bound to a function, or to one with arguments given,
            // is called as that function
            ("via_alias", false),
            ("via_same", false),
        ];
        for (name, p) in expected {
            assert!(
                partial.contains(&(name.to_owned(), p)),
                "{name}: {partial:?}"
            );
        }
    }
}
