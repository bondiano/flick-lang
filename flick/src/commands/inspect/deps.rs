//! `flick inspect --emit deps`: what the last check of a module read and what
//! read it. It looks at what that check left and runs nothing.

use flick_core::diagnostics::codes;
use flick_core::diagnostics::render::SCHEMA_VERSION;
use flick_core::project::{self, Dependencies};
use flick_core::source::SourceMap;
use serde::Serialize;

use super::{failure, print_representation};
use crate::args::InspectArguments;
use crate::command::Outcome;
use crate::commands::check::select;
use crate::package_cache;
use crate::sources::FsHost;

#[derive(Serialize)]
#[serde(rename_all = "kebab-case")]
struct Shown {
    schema_version: u32,
    #[serde(flatten)]
    dependencies: Dependencies,
}

pub(super) fn inspect(options: &InspectArguments, explicit: Option<&str>) -> Outcome {
    let host = FsHost::without_backends();
    let mut sources = SourceMap::default();
    let project = match select(&host, &mut sources, explicit, &[]) {
        Ok((project, _)) => project.expect("a project, without paths"),
        Err(diagnostic) => {
            return Outcome {
                sources,
                diagnostics: vec![diagnostic],
            };
        }
    };
    let module = &options.module;
    let found = package_cache::last_graph(&project.root)
        .and_then(|graph| project::dependencies(&graph, module));
    let Some(dependencies) = found else {
        let message = format!("no saved check of `{module}`: run `flick check` first");
        return failure(sources, codes::P018, message);
    };
    let shown = Shown {
        schema_version: SCHEMA_VERSION,
        dependencies,
    };
    match serde_json::to_string_pretty(&shown) {
        Ok(text) => print_representation(&text),
        Err(error) => return failure(sources, codes::P010, error.to_string()),
    }
    Outcome::default()
}
