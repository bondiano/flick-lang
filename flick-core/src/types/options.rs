//! What checking a module is given besides the module and its imports: the
//! bounds of instance resolution and the settings of the project.

use flick_plugin::AttributeSpec;
#[cfg(feature = "native-project")]
use serde::{Deserialize, Serialize};

use super::{Dict, ForeignBackendSpec, NativeOverrideEnv, Type, Watched};
use crate::plugin::expansion::Expansion;
use crate::resolve::Interface;
#[cfg(not(target_arch = "wasm32"))]
use crate::source::FileId;
use crate::syntax::structure::Thresholds;

/// A validated plugin-declared custom `@attribute` active in the current project.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
#[cfg_attr(feature = "native-project", derive(Serialize, Deserialize))]
pub struct PluginAttribute {
    pub package: String,
    pub spec: AttributeSpec,
}

/// Bounds of instance resolution for one definition; exceeding them is a
/// diagnostic, never a success.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Limits {
    pub steps: u32,
    pub depth: u32,
}

impl Default for Limits {
    fn default() -> Self {
        Limits {
            steps: 100_000,
            depth: 256,
        }
    }
}

/// What checking a module needs beyond its imports.
#[derive(Clone, Copy)]
pub struct Options<'a> {
    /// Whether a module belongs to the package being checked: only the
    /// package of a class or of the type an instance is for may declare it.
    pub local: &'a dyn Fn(&str) -> bool,
    pub limits: Limits,
    /// `[lint] no-let-assert`: every `let assert` is an error.
    pub no_let_assert: bool,
    pub thresholds: Thresholds,
    /// The names whose places of call the plugins of the project watch:
    /// each one checked gives a [`super::Typing::call_sites`].
    pub watched: &'a Watched,
    /// Whether a stage comes from the classes of the operations of its row, as
    /// on Flick's own runtime: see [`super::effects::Effects::direct`]. Every module of a build
    /// and the built-in modules it reads are checked alike.
    pub stages_by_class: bool,
    /// Foreign adapter words and type-form attributes declared by the active backend.
    pub foreign_backend: &'a ForeignBackendSpec,
    /// Whether unknown foreign metadata words (`FLICK-S011`) and unknown
    /// attributes (`FLICK-S014`) should be rejected against `foreign_backend`.
    /// False only when a frontend-only host cannot load an uncached custom backend.
    pub validate_foreign_metadata: bool,
    /// Environment vocabulary, world model, and active tags for `@native` overrides.
    /// `None` uses [`NativeOverrideEnv::default_js`].
    pub native_overrides: Option<&'a NativeOverrideEnv>,
    /// Custom `@attributes` declared by active plugins.
    pub plugin_attributes: &'a [PluginAttribute],
}

impl<'a> Options<'a> {
    pub fn native_env(&self) -> &'a NativeOverrideEnv {
        match self.native_overrides {
            Some(env) => env,
            None => NativeOverrideEnv::default_js(),
        }
    }
}

/// Unsealed module interface lookup used during IR type lowering.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) type ModuleLookup<'a> = &'a dyn Fn(&str) -> Option<Interface>;

/// Source-file lookup for imported modules in the current `SourceMap`.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) type ModuleFileLookup<'a> = &'a dyn Fn(&str) -> Option<FileId>;

#[derive(Clone, Copy, Default)]
pub(crate) struct StaticContext<'a> {
    pub max_params_by_function: &'a [(String, u32)],
    pub dictionaries: &'a [(Type, Dict)],
    /// Transparent definitions available when comparing a concrete result.
    /// They are not added to the body's abstract parameter environment.
    pub witnesses: &'a [Interface],
    /// Unsealed module lookup used only during IR type lowering so transparent
    /// aliases sealed behind a module contract expand to their concrete layout.
    #[cfg(not(target_arch = "wasm32"))]
    pub ir_lookup: Option<ModuleLookup<'a>>,
    /// Source file of an imported module in the current `SourceMap`, for related spans.
    #[cfg(not(target_arch = "wasm32"))]
    pub module_file: Option<ModuleFileLookup<'a>>,
    /// Plugin expansion for the module being checked, so `CallSite` resolves
    /// generated-code spans back to their source origin line.
    pub expansion: Option<&'a Expansion>,
    /// Skip building interned IR types (for `flick check` / LSP runs that do not lower).
    pub skip_ir_types: bool,
    /// Give the types of every function to the logic, also of one without a
    /// contract.
    pub logic_types: bool,
}
