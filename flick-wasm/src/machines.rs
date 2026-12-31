//! The state machines of the module, as the statechart view of the
//! playground draws them.

use flick_core::project;
use serde_json::json;
use wasm_bindgen::prelude::*;

use crate::Session;
use crate::session_support::path;

#[wasm_bindgen]
impl Session {
    /// The machines of the text analysed last: `{ "errors", "elsewhere",
    /// "machines" }`, each machine with the graph and the digest that `flick
    /// inspect --emit machine` writes for it. A program with errors has no
    /// machines, and `errors` tells it from one that declares none.
    pub fn machines(&self) -> String {
        let emitted = self.emitted_mut();
        let mut modules = emitted.analysis.modules.iter();
        let viewed = modules.find(|m| m.path == path()).map(|m| m.file);
        json!(project::drawings(
            &emitted.analysis,
            &emitted.sources,
            viewed
        ))
        .to_string()
    }
}

#[cfg(test)]
#[path = "machines_tests.rs"]
mod tests;
