//! Counted `Flick.Debug` (`todo`, `echo`, `let assert`) implementations.

use flick_core::ir::memory::DebugIntrinsic;

use super::{Error, Fuel, Heap, Value, VmHooks, charge};

pub(super) fn run(
    heap: &mut Heap,
    op: DebugIntrinsic,
    args: &[Value],
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    charge(fuel, 1)?;
    match op {
        DebugIntrinsic::Todo => {
            let msg = heap.string(&args[0])?.to_owned();
            Err(Error::Todo(msg))
        }
        DebugIntrinsic::Echo => {
            // Without a console this path only returns the value; the tiers
            // run `echo` through `echo` below, which writes it.
            let _ = heap.string(&args[0])?;
            heap.dup(&args[1])
        }
        DebugIntrinsic::Assert => {
            let msg = heap.string(&args[0])?.to_owned();
            let rendered = super::json_ops::stringify_value(heap, &args[1], fuel)?;
            Err(Error::Assert(format!("{msg}: {rendered}")))
        }
    }
}

/// `echo`: writes its place and the value as JSON to stderr, as the JS and Go
/// runtimes do, and returns the value.
pub(crate) fn echo(
    heap: &mut Heap,
    args: &[Value],
    hooks: &mut dyn VmHooks,
) -> Result<Value, Error> {
    heap.admit_values(args)?;
    charge(hooks, 1)?;
    let place = heap.string(&args[0])?.to_owned();
    let rendered = super::json_ops::stringify_value(heap, &args[1], hooks)?;
    hooks.write_stderr(&format!("{place} {rendered}\n"));
    heap.dup(&args[1])
}
