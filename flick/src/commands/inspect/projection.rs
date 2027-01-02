//! Editor projection helpers factored out of `flick/src/commands/inspect.rs`.

use flick_core::iface::Interface;
use flick_core::project::{self, Analysis, Analyzed, Host, Project};
use flick_core::projection::{self, Projected};
use flick_core::source::SourceMap;
use flick_core::types::builtins;

use crate::commands::check::select;
use crate::sources::FsHost;

/// The editor projection of `module` and its span maps, as JSON.
pub(super) fn projected(explicit: Option<&str>, module: &str) -> Result<Option<String>, String> {
    let host = FsHost::without_backends();
    let mut sources = SourceMap::default();
    let Ok((project, roots)) = select(&host, &mut sources, explicit, &[]) else {
        return Ok(None);
    };
    let analysis = project::analyze(&host, &mut sources, project.as_ref(), &roots);
    let Some(analyzed) = analysis.module(module) else {
        return Ok(None);
    };
    let text = &sources.get(analyzed.file).text;
    let specifier = |m: &str| projection::relative(module, m);
    let projected = projection_of(
        &host,
        &analysis,
        project.as_ref(),
        analyzed,
        text,
        &specifier,
    )?;
    Ok(serde_json::to_string_pretty(&projected).ok())
}

/// The projection of `module` of `analysis`, in `project`:
/// the modules it refers to by their interfaces, its imports at
/// `specifier`'s paths.
pub fn projection_of(
    host: &impl Host,
    analysis: &Analysis,
    project: Option<&Project>,
    module: &Analyzed,
    text: &str,
    specifier: &dyn Fn(&str) -> String,
) -> Result<Projected, String> {
    let fingerprint = project::analysis_fingerprint(&analysis.compilation)?;
    let lookup = |m: &str| interface_of(analysis, m);
    let package = |m: &str| match analysis.by_id(m) {
        Some(found) if found.package.is_some() => found.package.clone(),
        Some(_) => project.and_then(|p| project::project_name(host, p)),
        None => None,
    };
    Ok(projection::project(
        module,
        text,
        &fingerprint,
        &lookup,
        &package,
        specifier,
    ))
}

/// The interface of the module of the id `module`: the analysis's own, a loaded package's, or a built-in.
pub fn interface_of(analysis: &Analysis, module: &str) -> Option<Interface> {
    (analysis.by_id(module).map(|a| &a.interface))
        .or_else(|| analysis.packages.get(module).map(|(i, _)| i))
        .map(|interface| interface.as_ref().clone())
        .or_else(|| builtins().iter().find(|i| i.module == module).cloned())
}
