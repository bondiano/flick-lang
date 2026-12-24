//! Counted memory-IR lowering for in-process VM execution, delegating to
//! [`flick_core::repl::memory_lower`].

use flick_core::ir::memory::Name as MemoryName;
use flick_core::opt::perceus::LowerError;
use flick_core::project::Compilation;
pub(crate) use flick_core::repl::LoweredProgram;
use flick_core::repl::{lower_compilation, lower_compilation_for_vm_run};

/// Lowers `entries` (plus `Host.live` when present) from `compilation` to
/// `flick_ir::memory::Program`.
pub(crate) fn lower(
    compilation: &Compilation,
    entries: &[MemoryName],
    release: bool,
) -> Result<LoweredProgram, LowerError> {
    lower_compilation(compilation, entries, release)
}

/// Lowers `entries` for `flick run --target vm`, bridging `flick:*` stdlib
/// foreign modules when needed and optionally preserving all module globals
/// for `--attach`.
pub(crate) fn lower_for_run(
    compilation: &Compilation,
    entries: &[MemoryName],
    release: bool,
    include_all_module_globals: bool,
) -> Result<LoweredProgram, LowerError> {
    lower_compilation_for_vm_run(compilation, entries, release, include_all_module_globals)
}
