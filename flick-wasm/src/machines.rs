//! The state machines of the module, as the statechart view of the
//! playground draws them, and the runs that a person leads there.

use flick_core::project::{self, Analysis};
use flick_core::source::FileId;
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
        let viewed = viewed(&emitted.analysis);
        json!(project::drawings(
            &emitted.analysis,
            &emitted.sources,
            viewed
        ))
        .to_string()
    }

    /// Runs one of these machines with the choices of a person. Nothing that
    /// the program does is done.
    pub fn simulate(&self, led: &str) -> Result<String, JsError> {
        let led = serde_json::from_str(led)?;
        let emitted = self.emitted_mut();
        let viewed = viewed(&emitted.analysis);
        let replayed = project::replayed(&emitted.analysis, &emitted.sources, viewed, &led);
        Ok(json!(replayed).to_string())
    }
}

fn viewed(analysis: &Analysis) -> Option<FileId> {
    let mut modules = analysis.modules.iter();
    modules.find(|m| m.path == path()).map(|m| m.file)
}

#[cfg(test)]
#[path = "machines_tests.rs"]
mod tests;
