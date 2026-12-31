//! Wasmtime dispatch for the optional `flick:backend/units@0.1.0`.

use wasmtime::Engine;
use wasmtime::component::{Component, Linker};

use super::component::{State, bindings as core_bindings};

#[allow(clippy::all, clippy::pedantic)]
pub mod bindings {
    wasmtime::component::bindgen!({
        world: "unit-emission",
        path: "wit",
        imports: { default: trappable },
        with: {
            "flick:backend/types@0.1.0": super::core_bindings::flick::backend::types,
            "flick:backend/inputs@0.1.0": super::core_bindings::flick::backend::inputs,
            "flick:command/types@0.1.0": super::core_bindings::flick::command::types,
        },
    });
}

/// The component linked for `world unit-emission`, if it exports `units`.
pub(super) fn link(
    engine: &Engine,
    component: &Component,
    linker: &Linker<State>,
) -> Result<Option<bindings::UnitEmissionPre<State>>, String> {
    let expected = format!("flick:backend/units@{}", crate::VERSION);
    let exported = (component.component_type().exports(engine)).any(|(name, _)| name == expected);
    if !exported {
        return Ok(None);
    }
    (linker.instantiate_pre(component))
        .and_then(bindings::UnitEmissionPre::new)
        .map(Some)
        .map_err(|e| e.to_string())
}
