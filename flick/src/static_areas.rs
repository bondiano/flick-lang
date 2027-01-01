//! What the `Static.area` values of a program take.

use std::collections::BTreeMap;

#[cfg(any(feature = "vm", feature = "wasm-backends"))]
mod declared;
#[cfg(any(feature = "vm", feature = "wasm-backends"))]
pub use declared::declared;

/// An area by `Module.name`, with its bytes: `None` when its type does not
/// say them.
pub type StaticArea = (String, Option<u64>);

/// The name of a library among the entries: what its exports reach.
pub const LIBRARY: &str = "";

/// The areas each entry of a build reserves, by the name of the entry.
pub type StaticAreas = BTreeMap<String, Vec<StaticArea>>;

/// The bytes of all `areas`, when each is known.
pub fn total(areas: &[StaticArea]) -> Option<u64> {
    areas.iter().map(|(_, bytes)| *bytes).sum()
}

/// `areas` as the source of their total.
pub fn listed(areas: &[StaticArea]) -> String {
    if areas.is_empty() {
        return "the program has no `Static.area`".into();
    }
    let each = areas.iter().map(|(name, bytes)| {
        let bytes = bytes.map_or_else(|| "?".into(), |n| n.to_string());
        format!("`{name}` {bytes}")
    });
    each.collect::<Vec<_>>().join(", ")
}
