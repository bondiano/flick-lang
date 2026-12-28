//! The built-in modules, which `ir` lowers, and what environment preflight
//! reads of them. A host keeps both between runs.

use std::sync::OnceLock;

#[cfg(not(target_arch = "wasm32"))]
use crate::ir::builtins::bundle_loaded;
pub use crate::ir::builtins::{
    BuiltinModules, BuiltinSource, LoadBuiltinEdges, LoweredBuiltin, builtin_bundle_of,
    builtin_declarations, builtin_edges_cached, builtin_laws, builtin_module_at, builtin_module_of,
    builtin_modules, builtin_modules_of,
};
#[cfg(not(target_arch = "wasm32"))]
pub use crate::ir::builtins::{LoadOneBuiltin, try_builtin_bundle};
use crate::ir::builtins::{ModuleStore, keep_module_store};
#[cfg(not(target_arch = "wasm32"))]
use crate::project::target_preflight::BuiltinPreflight;
#[cfg(not(target_arch = "wasm32"))]
use crate::world::PerWorld;

/// What environment preflight reads of the built-in modules. A loaded bundle
/// is read as it is; otherwise the summary a host kept spares loading the
/// whole lowered standard library, which an editor otherwise holds for good.
#[cfg(not(target_arch = "wasm32"))]
pub fn builtin_preflight_of(stages_by_class: bool) -> &'static BuiltinPreflight {
    static KEPT: [PerWorld<BuiltinPreflight>; 2] = [PerWorld::new(), PerWorld::new()];
    KEPT[usize::from(stages_by_class)].get_or_init(|| {
        let store = BUILTIN_STORE.get();
        if !bundle_loaded(stages_by_class)
            && let Some(kept) = store.and_then(|store| (store.load_preflight)(stages_by_class))
        {
            return kept;
        }
        let made = BuiltinPreflight::of(builtin_modules_of(stages_by_class));
        if let Some(store) = store {
            (store.save_preflight)(stages_by_class, &made);
        }
        made
    })
}

/// A host cache preserves the complete bundle for the same compiler,
/// sources and checking mode, and what preflight reads of it. A legacy
/// IR-only cache must be regenerated.
pub struct BuiltinStore {
    pub load: fn(bool) -> Option<BuiltinModules>,
    pub save: fn(bool, &BuiltinModules),
    #[cfg(not(target_arch = "wasm32"))]
    pub load_one: Option<LoadOneBuiltin>,
    pub load_edges: Option<LoadBuiltinEdges>,
    #[cfg(not(target_arch = "wasm32"))]
    pub load_preflight: fn(bool) -> Option<BuiltinPreflight>,
    #[cfg(not(target_arch = "wasm32"))]
    pub save_preflight: fn(bool, &BuiltinPreflight),
}

static BUILTIN_STORE: OnceLock<BuiltinStore> = OnceLock::new();

pub fn keep_builtin_modules(store: BuiltinStore) -> bool {
    let modules = ModuleStore {
        load: store.load,
        save: store.save,
        #[cfg(not(target_arch = "wasm32"))]
        load_one: store.load_one,
        load_edges: store.load_edges,
    };
    BUILTIN_STORE.set(store).is_ok() && keep_module_store(modules)
}
