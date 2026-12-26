//! The interfaces of the built-in modules, saved beside this module when it
//! is built: checking those modules is nearly all of what a first session
//! takes, and reading what the check found takes a small part of it.

use flick_core::iface::{IFACE_VERSION, Interface};
use flick_core::types::{builtin_sources, builtins, install_builtins_of_both};
use wasm_bindgen::prelude::*;

const OPEN: &str = r#"{"seal":""#;
const LIST: &str = r#"","interfaces":"#;
const CLOSE: &str = "}\n";

/// What `interfaces` were made of and by, and their own text: 64-bit FNV-1a.
/// It tells another build or a damaged file, not a forged one.
fn seal(interfaces: &str) -> String {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    let mut add = |bytes: &[u8]| {
        for byte in bytes {
            hash = (hash ^ u64::from(*byte)).wrapping_mul(0x0100_0000_01b3);
        }
    };
    add(env!("CARGO_PKG_VERSION").as_bytes());
    add(&IFACE_VERSION.to_le_bytes());
    for (name, text) in builtin_sources() {
        add(name.as_bytes());
        add(text.as_bytes());
    }
    add(interfaces.as_bytes());
    format!("{hash:016x}")
}

/// The checked interfaces of the built-in modules, for
/// [`install_builtin_interfaces`] of the same build.
#[wasm_bindgen]
#[must_use]
pub fn builtin_interfaces() -> String {
    let interfaces = serde_json::to_string(builtins()).expect("checked interfaces are closed");
    format!("{OPEN}{}{LIST}{interfaces}{CLOSE}", seal(&interfaces))
}

/// Uses `saved` instead of checking the built-in modules. False when they are
/// checked already, or when `saved` is not what [`builtin_interfaces`] of this
/// build gives: they are checked on first use then.
#[wasm_bindgen]
#[must_use]
pub fn install_builtin_interfaces(saved: &[u8]) -> bool {
    read(saved).is_some_and(install_builtins_of_both)
}

fn read(saved: &[u8]) -> Option<Vec<Interface>> {
    let (sealed, interfaces) = str::from_utf8(saved)
        .ok()?
        .strip_prefix(OPEN)?
        .strip_suffix(CLOSE)?
        .split_once(LIST)?;
    if sealed != seal(interfaces) {
        return None;
    }
    serde_json::from_str(interfaces).ok()
}

#[cfg(test)]
#[path = "builtins_tests.rs"]
mod tests;
