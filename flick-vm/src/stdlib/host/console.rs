//! Host console output primitives (`stdout_line`, `stderr_line`, `stdout_write`).

use crate::reference::{Error, Heap, Value};
use crate::stdlib::hooks::VmHooks;

pub(super) fn stderr_line(
    heap: &Heap,
    value: &Value,
    hooks: &mut dyn VmHooks,
) -> Result<Value, Error> {
    let mut text = heap.string_lossy(value)?;
    text.push('\n');
    hooks.write_stderr(&text);
    Ok(Value::Unit)
}

pub(super) fn stdout_write(
    heap: &Heap,
    value: &Value,
    hooks: &mut dyn VmHooks,
) -> Result<Value, Error> {
    let text = heap.string_lossy(value)?;
    hooks.write_stdout(&text);
    Ok(Value::Unit)
}
