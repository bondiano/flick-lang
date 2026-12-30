//! What the `Static.area` values of a program take, read from their types.

use std::collections::BTreeMap;

use flick_core::project::Compiled;
use flick_core::types::lang::Lang;
use flick_core::types::{Index, Type};

/// An area by `Module.name`, with its bytes: `None` when its type does not
/// say them.
pub type StaticArea = (String, Option<u64>);

/// The areas each entry of a build reserves, by the name of the entry.
pub type StaticAreas = BTreeMap<String, Vec<StaticArea>>;

/// What a reservation takes beside its elements: the record of the pool and
/// that of its one slot, on every target.
const RECORDS: u64 = 2 * 16;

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

/// The areas `modules` declare, by module and name, with the bytes of each.
pub fn declared(
    modules: &[Compiled],
) -> impl Iterator<Item = ((String, String), Option<u64>)> + '_ {
    modules.iter().flat_map(|module| {
        (module.declarations.exports.iter()).filter_map(|export| {
            let bytes = area(export.scheme.as_ref()?)?;
            Some(((module.name.clone(), export.entity.name.clone()), bytes))
        })
    })
}

/// The bytes of a value of the type `Static.Area m n a`; `None` for any other
/// type.
#[expect(
    clippy::option_option,
    reason = "another type, or an area of unknown size"
)]
fn area(ty: &Type) -> Option<Option<u64>> {
    let (head, element) = applied(ty)?;
    let (head, count) = applied(head)?;
    let (head, _) = applied(head)?;
    if !matches!(head, Type::Con { module, name } if &**module == "Static" && &**name == "Area") {
        return None;
    }
    let bytes = || {
        let Type::Index(index) = count else {
            return None;
        };
        let Index::Int(count) = **index else {
            return None;
        };
        let payload = u64::try_from(count).ok()?.checked_mul(width(element)?)?;
        payload.checked_add(RECORDS)
    };
    Some(bytes())
}

fn applied(ty: &Type) -> Option<(&Type, &Type)> {
    match ty {
        Type::App { head, arg } => Some((head, arg)),
        _ => None,
    }
}

/// The bytes of an element of the type `ty`, one of `Arena.Element`.
fn width(ty: &Type) -> Option<u64> {
    let widths = [
        (Lang::UInt8, 1),
        (Lang::UInt16, 2),
        (Lang::UInt32, 4),
        (Lang::Int, 4),
        (Lang::Int64, 8),
        (Lang::Float32, 4),
        (Lang::Float, 8),
    ];
    (widths.into_iter())
        .find(|(item, _)| ty.is_lang(*item))
        .map(|(_, bytes)| bytes)
}

#[cfg(all(test, feature = "vm"))]
mod tests {
    use flick_core::types::lang::Lang;
    use flick_vm::image::static_area_bytes;

    use super::*;

    #[test]
    fn an_area_takes_what_the_vm_reserves_for_it() {
        let elements = [
            Lang::UInt8,
            Lang::UInt16,
            Lang::UInt32,
            Lang::Int,
            Lang::Int64,
            Lang::Float32,
            Lang::Float,
        ];
        for (code, element) in elements.into_iter().enumerate() {
            let size = width(&Type::lang(element)).expect("an element");
            let reserved = static_area_bytes(code, 5).expect("a small area");
            assert_eq!(5 * size + RECORDS, reserved as u64);
        }
    }
}
