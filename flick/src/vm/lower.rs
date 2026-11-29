//! Counted memory-IR lowering for in-process VM execution, delegating to
//! [`flick_core::repl::memory_lower`].

use flick_core::ir::memory::Name as MemoryName;
use flick_core::project::Compilation;
pub(crate) use flick_core::repl::LoweredProgram;
use flick_core::repl::lower_compilation;

/// Lowers `entries` (plus `Host.live` when present) from `compilation` to
/// `flick_ir::memory::Program`.
pub(crate) fn lower(
    compilation: &Compilation,
    entries: &[MemoryName],
    release: bool,
) -> Result<LoweredProgram, String> {
    lower_compilation(compilation, entries, release)
}
