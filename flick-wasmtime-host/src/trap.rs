//! User-facing trap and resource-budget error classification.

use wasmtime::{Error, Trap};

/// Classifies a Wasmtime execution error into a concise host diagnostic message.
pub fn describe_trap(error: &Error) -> String {
    match error.downcast_ref::<Trap>() {
        Some(Trap::OutOfFuel) => return "ran out of its fuel".to_owned(),
        Some(Trap::AllocationTooLarge) => return "ran out of its memory".to_owned(),
        Some(Trap::StackOverflow) => return "ran out of its stack".to_owned(),
        _ => {}
    }
    let debug = format!("{error:?}");
    if debug.contains("component memory budget exceeded")
        || debug.contains("forcing trap when growing memory")
        || debug.contains("component table size overflow")
        || debug.contains("forcing trap when growing table")
    {
        "ran out of its memory".to_owned()
    } else if debug.contains("component call cancelled") {
        "component call cancelled".to_owned()
    } else if debug.contains("fuel allocated for hostcalls has been exhausted") {
        "exceeded its output limit".to_owned()
    } else {
        format!("trapped: {error}")
    }
}
