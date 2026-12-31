//! The state machines of the module, as the statechart view of the
//! playground draws them.

use flick_core::project;
use serde_json::json;
use wasm_bindgen::prelude::*;

use crate::Session;
use crate::session_support::{has_errors, path};

#[wasm_bindgen]
impl Session {
    /// The machines of the text analysed last: `{ "errors", "machines" }`,
    /// each machine with the graph and the digest that `flick inspect --emit
    /// machine` writes for it. A text with errors has no machines, and
    /// `errors` tells it from one that declares none.
    pub fn machines(&self) -> String {
        let emitted = self.emitted_mut();
        let modules = &emitted.analysis.compilation.modules;
        let viewed = modules.iter().find(|m| m.path == path());
        let machines = viewed.map_or_else(Vec::new, |module| {
            project::drawings(modules, &emitted.sources, &module.name)
        });
        json!({ "errors": has_errors(&emitted.analysis.diagnostics), "machines": machines })
            .to_string()
    }
}

#[cfg(test)]
#[path = "machines_tests.rs"]
mod tests;
