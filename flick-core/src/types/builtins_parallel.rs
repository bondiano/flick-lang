//! Checks every built-in module on the available cores once their
//! interfaces are known: a module needs only the interfaces of the ones
//! before it, so its check waits for no other.

use std::num::NonZero;
use std::thread;

use super::lazy::{Known, check_builtin_step};
use super::{ALLOWED, builtin_sources};
use crate::diagnostics::Diagnostic;
use crate::iface::Interface;
use crate::parallel::parallel;
use crate::resolve::Module;
use crate::types::{BuiltinCheckMode, NativeOverrideEnv, Typing};

/// Chunks of modules per core: a thread learns the interfaces before the
/// first module of a chunk once, then adds each one it passes, and a few
/// chunks per core even out modules of uneven size.
const CHUNKS_PER_CORE: usize = 4;

/// The cores the checks spread over.
pub(super) fn cores() -> usize {
    thread::available_parallelism().map_or(1, NonZero::get)
}

/// A built-in module checked in full against the interfaces before it.
pub struct Checked<R> {
    /// What `each` made of the module, its typing and `diagnostics`.
    pub value: R,
    /// The interface this check found.
    pub interface: Interface,
    /// What the check said, apart from the warnings a built-in module may have.
    pub diagnostics: Vec<Diagnostic>,
}

/// Checks each built-in module at `places`, which go up, in full against
/// `interfaces`, those of the modules before it, and gives the checks in the
/// same order.
pub fn check_after<R: Send>(
    interfaces: &'static [Interface],
    places: &[usize],
    stages_by_class: bool,
    skip_ir_types: bool,
    each: &(dyn Fn(&Module, &Typing, &[Diagnostic]) -> R + Sync),
) -> Vec<Checked<R>> {
    let modules = builtin_sources();
    assert_eq!(
        modules.len(),
        interfaces.len(),
        "an interface for each built-in module"
    );
    let chunk = places.len().div_ceil(cores() * CHUNKS_PER_CORE).max(1);
    let chunks: Vec<&[usize]> = places.chunks(chunk).collect();
    let all: Vec<usize> = (0..chunks.len()).collect();
    let chunks = parallel(&all, |n| {
        let mut learned = None;
        (chunks[n].iter())
            .map(|&i| {
                let known = Known::of(interfaces, i, learned.take());
                let (name, text) = modules[i];
                let mut made = None;
                let interface = check_builtin_step(
                    name,
                    text,
                    modules,
                    &interfaces[..i],
                    &known.builtins,
                    stages_by_class,
                    skip_ir_types,
                    true,
                    BuiltinCheckMode::Full,
                    NativeOverrideEnv::builtins(),
                    &mut |module, typing, mut diagnostics| {
                        diagnostics.retain(|d| !ALLOWED.contains(&d.code));
                        made = Some((each(module, typing, &diagnostics), diagnostics));
                    },
                );
                learned = Some(known);
                let (value, diagnostics) = made.expect("a built-in check finishes");
                Checked {
                    value,
                    interface,
                    diagnostics,
                }
            })
            .collect::<Vec<_>>()
    });
    chunks.into_iter().flatten().collect()
}
