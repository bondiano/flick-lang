//! What the `Static.area` values of a program take, read from their types.

use flick_core::ir::memory::{Name, Program};
use flick_core::project::Compiled;
use flick_core::types::lang::Lang;
use flick_core::types::{Index, Type};
use flick_vm::image::static_area_bytes;

/// The static areas `program` holds, with the bytes of each: `None` when its
/// type does not say them.
pub(super) fn of(program: &Program, modules: &[Compiled]) -> Vec<(Name, Option<u64>)> {
    let areas = program.globals.iter().filter_map(|global| {
        let module = (modules.iter()).find(|module| module.name == global.name.module)?;
        let value = (module.declarations.exports.iter())
            .find(|export| export.entity.name == global.name.name)?;
        Some((global.name.clone(), area(value.scheme.as_ref()?)?))
    });
    areas.collect()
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
        let bytes = static_area_bytes(code(element)?, usize::try_from(count).ok()?)?;
        u64::try_from(bytes).ok()
    };
    Some(bytes())
}

fn applied(ty: &Type) -> Option<(&Type, &Type)> {
    match ty {
        Type::App { head, arg } => Some((head, arg)),
        _ => None,
    }
}

/// The element code of `Arena.Element` for the type `ty`.
fn code(ty: &Type) -> Option<usize> {
    [
        Lang::UInt8,
        Lang::UInt16,
        Lang::UInt32,
        Lang::Int,
        Lang::Int64,
        Lang::Float32,
        Lang::Float,
    ]
    .into_iter()
    .position(|item| ty.is_lang(item))
}
