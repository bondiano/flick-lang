//! Lowered built-ins and the exact text whose offsets their spans use.

use std::borrow::Cow;
#[cfg(target_arch = "wasm32")]
use std::cell::RefCell;
use std::sync::{Arc, LazyLock, OnceLock};

#[cfg(not(target_arch = "wasm32"))]
use tracing::debug;

#[cfg(not(target_arch = "wasm32"))]
use crate::clock::{micros, timed};
#[cfg(not(target_arch = "wasm32"))]
use crate::diagnostics::Diagnostic;
use crate::iface::Interface;
#[cfg(not(target_arch = "wasm32"))]
use crate::plugin::derive::builtin_expansion;
#[cfg(not(target_arch = "wasm32"))]
use crate::resolve;
use crate::source::FileId;
#[cfg(not(target_arch = "wasm32"))]
use crate::source::SourceMap;
#[cfg(not(target_arch = "wasm32"))]
use crate::syntax;
use crate::world::PerWorld;
use crate::{ir, types};

pub struct BuiltinSource {
    pub name: String,
    /// Includes generated declarations used during lowering.
    pub text: String,
}

type Declarations = Vec<Arc<Interface>>;

/// One source table for the separately checked built-in modules. Its file
/// identities are local to this bundle, not to any project source map.
pub struct BuiltinModules {
    pub modules: Vec<ir::Module>,
    pub sources: Vec<BuiltinSource>,
    /// The `@native` alternatives of each module, as many as `modules`: the
    /// modules lower the clauses the default environment selects, and a
    /// build selects again ([`BuiltinModules::module_for`]).
    pub alternatives: Vec<Vec<ir::NativeAlternative>>,
    /// What checking each module declared, as many as `modules`: the
    /// counted lowering of a phrase reads them beside its own. Nothing else
    /// does, so a saved bundle decodes them when first asked.
    pub declarations: LazyLock<Declarations, Box<dyn FnOnce() -> Declarations + Send>>,
}

impl BuiltinModules {
    /// Module `i` as `env` selects its `@native` clauses; as the default
    /// environment does without one.
    pub fn module_for(&self, i: usize, env: Option<&types::NativeOverrideEnv>) -> ir::Module {
        let mut module = self.modules[i].clone();
        if let (Some(env), Some(alternatives)) = (env, self.alternatives.get(i)) {
            ir::select_native(&mut module, alternatives, env);
        }
        module
    }

    /// Borrow module `i` directly when `env` keeps its lowered `@native`
    /// selection, cloning only when an alternative clause differs.
    pub fn module_for_cow(
        &self,
        i: usize,
        env: Option<&types::NativeOverrideEnv>,
    ) -> Cow<'_, ir::Module> {
        if let (Some(env), Some(alternatives)) = (env, self.alternatives.get(i))
            && ir::needs_native_selection(alternatives, env)
        {
            let mut module = self.modules[i].clone();
            ir::select_native(&mut module, alternatives, env);
            return Cow::Owned(module);
        }
        Cow::Borrowed(&self.modules[i])
    }
}

/// One built-in module lowered on demand for the default JS environment,
/// alongside the exact text whose byte offsets its spans use (relocated to `FileId(0)`).
pub struct LoweredBuiltin {
    pub module: ir::Module,
    pub source: BuiltinSource,
    pub alternatives: Vec<ir::NativeAlternative>,
    pub declarations: Arc<Interface>,
}

impl LoweredBuiltin {
    /// Module as `env` selects its `@native` clauses; as the default
    /// environment does without one.
    pub fn module_for(&self, env: Option<&types::NativeOverrideEnv>) -> ir::Module {
        let mut module = self.module.clone();
        if let Some(env) = env
            && !self.alternatives.is_empty()
        {
            ir::select_native(&mut module, &self.alternatives, env);
        }
        module
    }

    /// Borrow module directly when `env` keeps its lowered `@native` selection,
    /// cloning only when an alternative clause differs.
    pub fn module_for_cow(&self, env: Option<&types::NativeOverrideEnv>) -> Cow<'_, ir::Module> {
        if let Some(env) = env
            && ir::needs_native_selection(&self.alternatives, env)
        {
            let mut module = self.module.clone();
            ir::select_native(&mut module, &self.alternatives, env);
            return Cow::Owned(module);
        }
        Cow::Borrowed(&self.module)
    }
}

fn build_builtin_module(idx: usize, stages_by_class: bool) -> LoweredBuiltin {
    #[cfg(target_arch = "wasm32")]
    {
        types::check_one_for_lowering(idx, stages_by_class, |module, typing, interface| {
            let mut lowered = ir::lower(module, typing).expect("built-in modules compile");
            let declarations = typing.declarations.clone();
            lowered.builtin = true;
            lowered.each_span_mut(&mut |span| span.file = FileId::new(0));
            ir::fill_exports(&mut lowered, interface);
            LoweredBuiltin {
                module: lowered,
                source: BuiltinSource {
                    name: format!("<builtin>/{}.fl", module.name),
                    text: module.text.to_owned(),
                },
                alternatives: Vec::new(),
                declarations,
            }
        })
        .expect("built-in index checked")
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        let sources_table = types::builtin_sources();
        let (name, text) = sources_table[idx];
        let interfaces = types::builtins_of(stages_by_class);
        let before = &interfaces[..idx];
        let mut sources = SourceMap::default();
        let file = sources.add(format!("<builtin>/{name}.fl"), text);
        let parse = syntax::parse(text, file);
        let module_syntax = resolve::module_syntax(&parse.tree, text, file);
        let (expansion, _) = builtin_expansion(text, file, &parse.tree, name, &module_syntax);
        let module = resolve::Module {
            name,
            file,
            text: expansion.as_ref().map_or(text, |e| &e.text),
            tree: expansion.as_ref().map_or(&parse.tree, |e| &e.tree),
            syntax: &module_syntax,
            generated: expansion.as_ref().map_or(resolve::NO_GENERATED, |e| e.len),
        };
        let imported = |m: &str| before.iter().find(|i| i.module == m).cloned();
        let (mut interface, _) = resolve::resolve(&module, &imported);
        let local = |n: &str| sources_table.iter().any(|(m, _)| *m == n);
        let options = types::Options {
            local: &local,
            limits: types::Limits::default(),
            no_let_assert: false,
            thresholds: types::Thresholds::default(),
            watched: types::Watched::none(),
            stages_by_class,
            foreign_backend: types::ForeignBackendSpec::default_js(),
            validate_foreign_metadata: true,
            native_overrides: Some(types::NativeOverrideEnv::builtins()),
            plugin_attributes: &[],
        };
        let (_, typing) =
            types::check_builtin_typed(&module, &imported, before, options, &mut interface);
        let (mut lowered, local_schemes) =
            ir::lower_with_local_schemes(&module, &typing).expect("built-in modules compile");
        let mut declarations = typing.declarations.clone();
        if !local_schemes.is_empty() {
            Arc::make_mut(&mut declarations).local_schemes = local_schemes;
        }
        lowered.builtin = true;
        lowered.each_span_mut(&mut |span| span.file = FileId::new(0));
        ir::fill_exports(&mut lowered, &interfaces[idx]);
        let mut alternatives =
            ir::native_alternatives(&module, &typing).expect("built-in modules compile");
        for alternative in &mut alternatives {
            alternative.each_span_mut(&mut |span| span.file = FileId::new(0));
        }
        LoweredBuiltin {
            module: lowered,
            source: BuiltinSource {
                name: format!("<builtin>/{}.fl", module.name),
                text: module.text.to_owned(),
            },
            alternatives,
            declarations,
        }
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn builtin_from_bundle(bundle: &BuiltinModules, idx: usize) -> LoweredBuiltin {
    let mut module = bundle.modules[idx].clone();
    module.each_span_mut(&mut |span| span.file = FileId::new(0));
    let mut alternatives = bundle.alternatives[idx].clone();
    for alternative in &mut alternatives {
        alternative.each_span_mut(&mut |span| span.file = FileId::new(0));
    }
    let source = &bundle.sources[idx];
    LoweredBuiltin {
        module,
        source: BuiltinSource {
            name: source.name.clone(),
            text: source.text.clone(),
        },
        alternatives,
        declarations: Arc::clone(&bundle.declarations[idx]),
    }
}

/// Lowers and caches the built-in module at `idx` in [`types::builtin_sources`]
/// for the default JS environment without lowering the rest of the standard library.
///
/// When a host has installed a persistent store ([`keep_module_store`],
/// the native CLI disk cache), reads from the cached bundle instead of re-checking and re-lowering
/// individual stdlib modules from scratch on every invocation.
pub fn builtin_module_at(idx: usize, stages_by_class: bool) -> Option<&'static LoweredBuiltin> {
    let len = types::builtin_sources().len();
    if idx >= len {
        return None;
    }
    let build_one = || build_builtin_module(idx, stages_by_class);
    #[cfg(target_arch = "wasm32")]
    {
        thread_local! {
            static SLOTS: RefCell<[Vec<Option<&'static LoweredBuiltin>>; 2]> =
                const { RefCell::new([Vec::new(), Vec::new()]) };
        }
        if let Some(cached) = SLOTS.with(|slots| {
            let slots = slots.borrow();
            slots[usize::from(stages_by_class)]
                .get(idx)
                .copied()
                .flatten()
        }) {
            return Some(cached);
        }
        let leaked: &'static LoweredBuiltin = Box::leak(Box::new(build_one()));
        SLOTS.with(|slots| {
            let mut slots = slots.borrow_mut();
            let list = &mut slots[usize::from(stages_by_class)];
            if list.len() < len {
                list.resize(len, None);
            }
            list[idx] = Some(leaked);
        });
        Some(leaked)
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        static SLOTS: [PerWorld<Vec<OnceLock<LoweredBuiltin>>>; 2] =
            [PerWorld::new(), PerWorld::new()];
        let slots = SLOTS[usize::from(stages_by_class)]
            .get_or_init(|| (0..len).map(|_| OnceLock::new()).collect());
        Some(slots[idx].get_or_init(|| {
            if let Some(bundle) = MODULES[usize::from(stages_by_class)].get() {
                builtin_from_bundle(bundle, idx)
            } else if let Some(lowered) = MODULE_STORE
                .get()
                .and_then(|store| (store.load_one?)(stages_by_class, idx))
            {
                lowered
            } else {
                build_one()
            }
        }))
    }
}

/// Lowers and caches a single built-in module `name` for the default JS
/// environment without lowering the rest of the standard library.
pub fn builtin_module_of(name: &str, stages_by_class: bool) -> Option<&'static LoweredBuiltin> {
    let idx = types::builtin_sources()
        .iter()
        .position(|(n, _)| *n == name)?;
    builtin_module_at(idx, stages_by_class)
}

pub fn builtin_modules() -> &'static [ir::Module] {
    builtin_modules_of(false)
}

pub fn builtin_modules_of(stages_by_class: bool) -> &'static [ir::Module] {
    &builtin_bundle_of(stages_by_class).modules
}

static MODULES: [PerWorld<BuiltinModules>; 2] = [PerWorld::new(), PerWorld::new()];

pub fn builtin_bundle_of(stages_by_class: bool) -> &'static BuiltinModules {
    MODULES[usize::from(stages_by_class)].get_or_init(|| {
        let store = MODULE_STORE.get();
        if let Some(kept) = store.and_then(|store| (store.load)(stages_by_class)) {
            return kept;
        }
        #[cfg(target_arch = "wasm32")]
        let modules = lower_builtins(stages_by_class);
        #[cfg(not(target_arch = "wasm32"))]
        let modules = lower_builtins(stages_by_class).unwrap_or_else(|problem| panic!("{problem}"));
        if let Some(store) = store {
            (store.save)(stages_by_class, &modules);
        }
        modules
    })
}

/// [`types::try_builtins`] for a run that goes on to read the bundle: one
/// full check of each module both finds what is wrong with it and lowers it.
#[cfg(not(target_arch = "wasm32"))]
pub fn try_builtin_bundle(stages_by_class: bool) -> Result<&'static [Interface], String> {
    let interfaces = types::check_builtins_interface_only(stages_by_class);
    types::install_builtins(stages_by_class, interfaces);
    let bundle = lower_builtins(stages_by_class)?;
    MODULES[usize::from(stages_by_class)].get_or_init(|| {
        if let Some(store) = MODULE_STORE.get() {
            (store.save)(stages_by_class, &bundle);
        }
        bundle
    });
    Ok(types::builtins_of(stages_by_class))
}

pub type BuiltinEdges = Vec<Vec<usize>>;
#[cfg(not(target_arch = "wasm32"))]
pub type LoadOneBuiltin = fn(bool, usize) -> Option<LoweredBuiltin>;
pub type LoadBuiltinEdges = fn(bool) -> Option<BuiltinEdges>;

/// Precomputed built-in module dependency edges from an indexed host archive.
pub fn builtin_edges_cached(stages_by_class: bool) -> Option<BuiltinEdges> {
    MODULE_STORE
        .get()
        .and_then(|store| (store.load_edges?)(stages_by_class))
}

/// How a host keeps the lowered bundle between runs. The project layer
/// installs it, with what environment preflight reads of the bundle.
pub(crate) struct ModuleStore {
    pub(crate) load: fn(bool) -> Option<BuiltinModules>,
    pub(crate) save: fn(bool, &BuiltinModules),
    #[cfg(not(target_arch = "wasm32"))]
    pub(crate) load_one: Option<LoadOneBuiltin>,
    pub(crate) load_edges: Option<LoadBuiltinEdges>,
}

static MODULE_STORE: OnceLock<ModuleStore> = OnceLock::new();

/// Installs the host's store; false when one is installed already.
pub(crate) fn keep_module_store(store: ModuleStore) -> bool {
    MODULE_STORE.set(store).is_ok()
}

/// Whether this world has lowered or loaded the bundle of this checking
/// mode already.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn bundle_loaded(stages_by_class: bool) -> bool {
    MODULES[usize::from(stages_by_class)].get().is_some()
}

/// The laws of the built-in classes, lowered. Only a proof reads them, so
/// they are checked again when one first does, apart from the bundle a host
/// keeps.
pub fn builtin_laws(stages_by_class: bool) -> &'static [ir::Proven] {
    static LAWS: [PerWorld<Vec<ir::Proven>>; 2] = [PerWorld::new(), PerWorld::new()];
    LAWS[usize::from(stages_by_class)].get_or_init(|| {
        let mut laws = Vec::new();
        types::check_each(
            types::builtin_sources(),
            stages_by_class,
            |module, typing| {
                if !typing.laws.is_empty() {
                    laws.extend(ir::laws_of(module, typing));
                }
            },
        );
        laws
    })
}

pub fn builtin_declarations() -> &'static [Arc<Interface>] {
    &builtin_bundle_of(false).declarations
}

#[cfg(target_arch = "wasm32")]
fn lower_builtins(stages_by_class: bool) -> BuiltinModules {
    let (mut modules, mut sources, mut alternatives, mut declarations) =
        (vec![], vec![], vec![], vec![]);
    for idx in 0..types::builtin_sources().len() {
        let lowered = builtin_module_at(idx, stages_by_class).expect("built-in index checked");
        let file = FileId::new(u32::try_from(idx).expect("built-in source count fits u32"));
        let mut module = lowered.module.clone();
        module.each_span_mut(&mut |span| span.file = file);
        modules.push(module);
        sources.push(BuiltinSource {
            name: lowered.source.name.clone(),
            text: lowered.source.text.clone(),
        });
        alternatives.push(Vec::new());
        declarations.push(lowered.declarations.clone());
    }
    BuiltinModules {
        modules,
        sources,
        alternatives,
        declarations: LazyLock::new(Box::new(move || declarations)),
    }
}

/// What lowering one built-in module makes, before its spans name its place
/// in the bundle.
#[cfg(not(target_arch = "wasm32"))]
struct Lowered {
    file: FileId,
    source: BuiltinSource,
    module: ir::Module,
    alternatives: Vec<ir::NativeAlternative>,
    declarations: Arc<Interface>,
}

/// Checks each built-in module against the interfaces before it, on the
/// available cores, and lowers it; or what the first one that does not check
/// says.
#[cfg(not(target_arch = "wasm32"))]
fn lower_builtins(stages_by_class: bool) -> Result<BuiltinModules, String> {
    let (bundle, elapsed) = timed(|| {
        let interfaces = types::builtins_of(stages_by_class);
        let lower = |module: &resolve::Module, typing: &types::Typing, found: &[Diagnostic]| {
            if !found.is_empty() {
                return None;
            }
            let (module_ir, local_schemes) =
                ir::lower_with_local_schemes(module, typing).expect("built-in modules compile");
            let mut declarations = typing.declarations.clone();
            if !local_schemes.is_empty() {
                Arc::make_mut(&mut declarations).local_schemes = local_schemes;
            }
            Some(Lowered {
                file: module.file,
                source: BuiltinSource {
                    name: format!("<builtin>/{}.fl", module.name),
                    text: module.text.to_owned(),
                },
                module: module_ir,
                alternatives: ir::native_alternatives(module, typing)
                    .expect("built-in modules compile"),
                declarations,
            })
        };
        let checked = types::check_after(interfaces, stages_by_class, false, &lower);
        let mut modules = Vec::with_capacity(checked.len());
        let mut sources = Vec::with_capacity(checked.len());
        let mut all_alternatives = Vec::with_capacity(checked.len());
        let mut all_declarations = Vec::with_capacity(checked.len());
        for (i, mut checked) in checked.into_iter().enumerate() {
            if let Some(problem) = types::problem_of(i, &mut checked.diagnostics, interfaces) {
                return Err(problem);
            }
            let Lowered {
                file: checked_in,
                source,
                mut module,
                mut alternatives,
                declarations,
            } = checked.value.expect("a module without errors lowers");
            let file = FileId::new(u32::try_from(i).expect("built-in source count fits u32"));
            let mut relocate = |span: &mut flick_ir::Span| {
                assert_eq!(
                    span.file, checked_in,
                    "a built-in check has one source file"
                );
                span.file = file;
            };
            module.each_span_mut(&mut relocate);
            for alternative in &mut alternatives {
                alternative.each_span_mut(&mut relocate);
            }
            assert_eq!(
                module.name, checked.interface.module,
                "a module and its interface"
            );
            module.builtin = true;
            ir::fill_exports(&mut module, &checked.interface);
            modules.push(module);
            sources.push(source);
            all_alternatives.push(alternatives);
            all_declarations.push(declarations);
        }
        Ok(BuiltinModules {
            modules,
            sources,
            alternatives: all_alternatives,
            declarations: LazyLock::new(Box::new(move || all_declarations)),
        })
    });
    let bundle: BuiltinModules = bundle?;
    debug!(
        modules = bundle.modules.len(),
        ?elapsed,
        micros = micros(elapsed),
        "built-in modules lowered"
    );
    Ok(bundle)
}

#[cfg(test)]
mod tests;
