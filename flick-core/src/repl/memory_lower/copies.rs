//! The modules of a release build that are not the ones it was given: optimized
//! ones, and those with functions copied for their instances.

use std::borrow::Cow;

#[cfg(not(target_arch = "wasm32"))]
use crate::build;
use crate::ir::Module;
#[cfg(not(target_arch = "wasm32"))]
use crate::ir::memory::Name as MemoryName;
#[cfg(not(target_arch = "wasm32"))]
use crate::opt::perceus;
use crate::parallel::drop_apart;
#[cfg(not(target_arch = "wasm32"))]
use crate::parallel::parallel;
use crate::project::Compiled;

/// The code of `modules`, which a release build optimizes first.
pub(super) fn explicit_modules(modules: &[Compiled], release: bool) -> Vec<Cow<'_, Module>> {
    #[cfg(not(target_arch = "wasm32"))]
    if release {
        let all: Vec<usize> = (0..modules.len()).collect();
        return parallel(&all, |i| {
            Cow::Owned(build::optimized(modules, &modules[i], false))
        });
    }
    let _ = release;
    modules.iter().map(|m| Cow::Borrowed(&*m.ir)).collect()
}

/// Ends the modules that are not borrowed where nobody waits for it.
pub(super) fn drop_copies(modules: Vec<Cow<Module>>) {
    let copies = modules.into_iter().filter_map(|module| match module {
        Cow::Owned(module) => Some(module),
        Cow::Borrowed(_) => None,
    });
    drop_apart(copies.collect::<Vec<_>>());
}

/// `ir` with copies of the generic functions for the instances they are called
/// with. A program that needs too many copies keeps passing the instances.
#[cfg(not(target_arch = "wasm32"))]
pub(super) fn specialized<'a>(
    ir: &'a [Cow<Module>],
    roots: &[&MemoryName],
) -> Vec<Cow<'a, Module>> {
    let modules: Vec<&Module> = ir.iter().map(AsRef::as_ref).collect();
    perceus::specialize_for_vm(&modules, roots)
        .unwrap_or_else(|_| modules.into_iter().map(Cow::Borrowed).collect())
}
