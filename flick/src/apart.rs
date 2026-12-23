//! Work nobody waits for.

use std::thread;

/// Drops `value` on another thread: the trees and IR of a compilation are
/// some hundred thousand allocations, and a command ends without them.
pub(crate) fn drop_apart<T: Send + 'static>(value: T) {
    // a thread that cannot start drops the value here
    let _ = thread::Builder::new()
        .name("drop".into())
        .spawn(move || drop(value));
}
