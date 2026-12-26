//! Typed Memory IR lowering from a compiled Flick project (`#2526`).

use std::collections::BTreeMap;

#[cfg(not(target_arch = "wasm32"))]
use crate::build;
use crate::ir::memory::{self, Name as MemoryName};
use crate::ir::{ItemKind, Module};
use crate::opt::perceus::{self, LowerError};
use crate::project::Compilation;

use super::reachability::reachable_builtins;
#[cfg(target_arch = "wasm32")]
use super::vm_native_env;
use super::{combined_modules_from, declarations_from};

/// A lowered typed memory-IR program (`#2526`) and its optional `Host.live` root layer.
#[derive(Debug, Clone)]
pub struct LoweredTypedProgram {
    pub typed: memory::TypedMemoryProgram,
    pub root: Option<MemoryName>,
}

/// Lowers `entries` (plus `Host.live` when present) from `compilation` into a
/// validated [`memory::TypedMemoryProgram`] for backend components and VM
/// consumers sharing the pre-register Memory IR boundary (`#2526`).
///
/// # Errors
///
/// Returns an error when declaration contexts conflict, Perceus lowering
/// rejects an unsupported construct, or typed-IR validation fails.
pub fn lower_compilation_typed(
    compilation: &Compilation,
    entries: &[MemoryName],
    release: bool,
    target_profile: memory::TargetMemoryProfile,
) -> Result<LoweredTypedProgram, LowerError> {
    let modules = &compilation.modules;
    let explicit_ir: Vec<Module> = modules
        .iter()
        .map(|module| {
            #[cfg(not(target_arch = "wasm32"))]
            if release {
                return build::optimized(modules, module, false);
            }
            (*module.ir).clone()
        })
        .collect();
    let reachable = reachable_builtins(&explicit_ir, modules, &[], &[]);
    let declarations = declarations_from(modules, &reachable)?;
    #[cfg(not(target_arch = "wasm32"))]
    let ir = combined_modules_from(
        &explicit_ir,
        &reachable,
        compilation.native_overrides.as_ref(),
    );
    #[cfg(target_arch = "wasm32")]
    let ir = {
        let vm_env = vm_native_env();
        combined_modules_from(&explicit_ir, &reachable, Some(&vm_env))
    };
    let root_layer = MemoryName::new("Host", "live");
    let has_root = ir.iter().any(|m| {
        m.name == root_layer.module
            && m.items.iter().any(
                |i| matches!(&i.kind, ItemKind::Value { name, .. } if *name == root_layer.name),
            )
    });
    let root = has_root.then_some(root_layer);
    let roots: Vec<&MemoryName> = entries.iter().chain(&root).collect();
    let policy = perceus::AggregatePolicy {
        specialize_record_reads: release,
        ..Default::default()
    };
    let module_dirs: BTreeMap<String, String> = modules
        .iter()
        .filter_map(|m| {
            m.path
                .parent()
                .map(|p| (m.name.clone(), p.display().to_string()))
        })
        .collect();
    let typed = perceus::lower_roots_typed(
        ir.iter().map(AsRef::as_ref),
        declarations.iter().map(AsRef::as_ref),
        &roots,
        module_dirs,
        policy,
        target_profile,
    )?;
    Ok(LoweredTypedProgram { typed, root })
}
