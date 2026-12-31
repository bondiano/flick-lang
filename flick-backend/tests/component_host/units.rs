//! The optional `flick:backend/units@0.1.0` of a real component.

use super::{component, engine};
use flick_backend::host::runtime::Cancellation;
use flick_backend::host::{Budget, WasmBackend};
use flick_backend::units::UNITS_CAPABILITY;
use flick_backend::{Backend, Capability};
use flick_test_backend::Literal;

#[test]
#[ignore = "build the real component fixture with `just wasm-backends`"]
fn a_component_that_promises_units_has_to_export_them() {
    let (pin, bytes) = component();
    let mut descriptor = Literal.describe();
    descriptor.capabilities.push(Capability {
        name: format!("{UNITS_CAPABILITY}debug"),
        version: "0.1.0".into(),
    });
    let loaded = WasmBackend::load_with_descriptor(
        engine(),
        pin,
        &bytes,
        Some(descriptor),
        Budget::default(),
        Cancellation::new(engine()),
    );
    let refused = loaded.err().expect("the fixture exports no units");
    assert!(
        refused.contains("flick.units.debug") && refused.contains("flick:backend/units@0.1.0"),
        "{refused}"
    );
}
