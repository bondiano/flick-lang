//! Formatting for the playground: the layout of a module, and with a
//! session its canonical function forms first, as `flick fmt` writes them.

use flick_core::fmt;
use flick_core::fmt::canonical;
use flick_core::project::{FormatPlugins, Host as _};
use flick_core::source::SourceMap;
use serde_json::json;
use wasm_bindgen::prelude::wasm_bindgen;

use super::{Demo, Session, json_events, path, positions};

#[wasm_bindgen]
impl Session {
    /// `{ "text" }`, `source` in its canonical function forms (the shorter
    /// forms the analysis verifies, analysed again until none is left, as
    /// `flick fmt` writes them) and laid out, or `{ "diagnostics" }` when it
    /// does not parse.
    pub fn format(&mut self, source: &str) -> String {
        let canonical = canonical::canonical(source, |text| {
            self.analyse(text);
            Some((self.analysis.diagnostics.clone(), self.file()?))
        })
        // each pass made only verified forms, so the text reached is kept
        .unwrap_or_else(|reached| reached);
        let host = Demo::new(&canonical, &self.packages, &self.virtual_pkgs);
        let mut sources = SourceMap::default();
        let file = sources.add(host.display(&path()), &canonical);
        let mut format_plugins = FormatPlugins::new(&host, &mut sources, None);
        let plugins = format_plugins.of(&canonical, file);
        match fmt::format_with(&canonical, file, &|head| plugins.get(head).cloned()) {
            Ok(text) => json!({ "text": text }),
            Err(diagnostics) => {
                let mut events =
                    serde_json::to_value(json_events(&sources, &diagnostics).collect::<Vec<_>>())
                        .expect("diagnostic events serialize");
                positions(&canonical, &mut events);
                json!({ "diagnostics": events })
            }
        }
        .to_string()
    }
}

/// `{ "text" }`, the module `source` formatted, or `{ "diagnostics" }` when it
/// does not parse.
#[wasm_bindgen]
pub fn format(source: &str) -> String {
    let mut sources = SourceMap::default();
    let file = sources.add(Demo::bare("", &[]).display(&path()), source);
    match fmt::format(source, file) {
        Ok(text) => json!({ "text": text }),
        Err(diagnostics) => {
            let mut events =
                serde_json::to_value(json_events(&sources, &diagnostics).collect::<Vec<_>>())
                    .expect("diagnostic events serialize");
            positions(source, &mut events);
            json!({ "diagnostics": events })
        }
    }
    .to_string()
}
