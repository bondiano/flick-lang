//! Emission in units (`flick:backend/units@0.1.0`): a backend that exports it
//! tells what the others need to know of each module, plans the emission from
//! that and emits one module at a time, so a host keeps every answer by what
//! its call was given and calls again only for what an edit changed.

use crate::{Backend, BuildRequest, Diagnostic, Inputs, Severity};

/// Capability prefix (version `0.1.0`): the backend emits a build of the
/// profile that follows, `debug` or `release`, in units.
pub const UNITS_CAPABILITY: &str = "flick.units.";

// The records of the optional world, over the types of `crate::bindings`.
#[allow(clippy::all, clippy::pedantic, missing_docs)]
#[doc(hidden)]
pub mod bindings {
    wit_bindgen::generate!({
        world: "unit-emission",
        path: "wit",
        generate_unused_types: true,
        with: {
            "flick:backend/types@0.1.0": crate::bindings::flick::backend::types,
            "flick:backend/inputs@0.1.0": crate::bindings::flick::backend::inputs,
            "flick:command/types@0.1.0": crate::bindings::flick::command::types,
        },
        additional_derives: [serde::Serialize, serde::Deserialize, PartialEq, Eq],
        pub_export_macro: true,
        export_macro_name: "export_unit_world",
        default_bindings_module: "flick_backend::units::bindings",
    });
}

pub use bindings::exports::flick::backend::units::{
    Conclusion, EmissionPlan, EmittedUnit, ModuleOutline, ModuleSummary, Offer, PlannedUnit,
    Remainder, UnitReport,
};

/// The input an emission reads the offer `name` of `module` as.
#[must_use]
pub fn offer_input(module: &str, name: &str) -> String {
    format!("{OFFER}{module}:{name}")
}

/// The module and the name of the offer the input `id` is, if it is one.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn offer_of(id: &str) -> Option<(&str, &str)> {
    id.strip_prefix(OFFER)?.split_once(':')
}

const OFFER: &str = "offer:";

/// The operations of `flick:backend/units@0.1.0`. An answer depends on nothing
/// but what the call was given.
pub trait BackendUnits: Backend {
    /// Checks the only module of `request`, its `module_root`, and tells what
    /// the others need to know of it.
    fn summarize(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
    ) -> Result<ModuleOutline, Vec<Diagnostic>>;

    /// Plans the emission of the modules of `request`, whose program has
    /// none, from their summaries in the same order. Its inputs are those no
    /// module names; the request of a module has them too.
    fn plan(
        &self,
        request: &BuildRequest,
        summaries: &[ModuleSummary],
        inputs: &mut dyn Inputs,
    ) -> Result<EmissionPlan, Vec<Diagnostic>>;

    /// Emits the only module of `request`, its `module_root`. It reads what
    /// other modules offer as the inputs [`offer_input`] names.
    fn emit(
        &self,
        request: &BuildRequest,
        facts: &[u8],
        inputs: &mut dyn Inputs,
    ) -> Result<EmittedUnit, Vec<Diagnostic>>;

    /// Makes the remainder of a plan that asked for it with
    /// [`Remainder::Closing`], or plans more units. A backend that never asks
    /// has nothing to add.
    fn conclude(
        &self,
        request: &BuildRequest,
        _facts: &[u8],
        _reports: &[UnitReport],
        _inputs: &mut dyn Inputs,
    ) -> Result<Conclusion, Vec<Diagnostic>> {
        let id = &request.backend.identity.id;
        Err(vec![Diagnostic {
            code: "P013".into(),
            severity: Severity::Error,
            message: format!("backend `{id}` plans no closing call"),
            span: None,
            notes: vec![],
        }])
    }
}

/// Exports `flick:backend/units@0.1.0` through the [`BackendUnits`] value
/// `$backend`, reading side inputs through `$inputs`.
#[macro_export]
macro_rules! export_units {
    ($component:ident, $backend:expr, $inputs:expr) => {
        impl $crate::units::bindings::exports::flick::backend::units::Guest for $component {
            fn summarize(
                request: $crate::BuildRequest,
            ) -> ::std::result::Result<
                $crate::units::ModuleOutline,
                ::std::vec::Vec<$crate::Diagnostic>,
            > {
                $crate::units::BackendUnits::summarize(&$backend, &request, &mut $inputs)
            }
            fn plan(
                request: $crate::BuildRequest,
                summaries: ::std::vec::Vec<$crate::units::ModuleSummary>,
            ) -> ::std::result::Result<
                $crate::units::EmissionPlan,
                ::std::vec::Vec<$crate::Diagnostic>,
            > {
                $crate::units::BackendUnits::plan(&$backend, &request, &summaries, &mut $inputs)
            }
            fn emit(
                request: $crate::BuildRequest,
                facts: ::std::vec::Vec<u8>,
            ) -> ::std::result::Result<
                $crate::units::EmittedUnit,
                ::std::vec::Vec<$crate::Diagnostic>,
            > {
                $crate::units::BackendUnits::emit(&$backend, &request, &facts, &mut $inputs)
            }
            fn conclude(
                request: $crate::BuildRequest,
                facts: ::std::vec::Vec<u8>,
                reports: ::std::vec::Vec<$crate::units::UnitReport>,
            ) -> ::std::result::Result<
                $crate::units::Conclusion,
                ::std::vec::Vec<$crate::Diagnostic>,
            > {
                $crate::units::BackendUnits::conclude(
                    &$backend,
                    &request,
                    &facts,
                    &reports,
                    &mut $inputs,
                )
            }
        }
        $crate::units::bindings::export_unit_world!($component);
    };
}
