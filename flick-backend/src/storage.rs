//! Component entry points can be invoked without the native driver.
//! Recompute the request from reached operations in both check and generate.

use std::collections::BTreeMap;

use crate::{BuildRequest, Diagnostic, ModuleRole, Severity, Span};
use flick_ir::{Module, Program, STORAGE_CAPABILITY_VERSION, Span as Site};

fn reached<'a>(request: &BuildRequest, program: &'a Program) -> Vec<&'a Module> {
    let roots = program
        .lang
        .iter()
        .map(|lang| lang.module.as_str())
        .chain(
            request
                .modules
                .iter()
                .filter(|m| m.role == ModuleRole::Own)
                .map(|m| m.name.as_str()),
        )
        .chain(request.entries.iter().map(|e| e.symbol.module.as_str()))
        .chain(request.exports.iter().map(|e| e.symbol.module.as_str()))
        .chain(request.test_roots.iter().map(|root| root.module.as_str()))
        .chain(
            request
                .root_handlers
                .iter()
                .flat_map(|root| [root.handler.module.as_str(), root.service.module.as_str()]),
        );
    let modules: Vec<_> = program.modules.iter().collect();
    let used = Program::reached_from(&modules, roots);
    modules
        .into_iter()
        .zip(used)
        .filter_map(|(module, live)| live.then_some(module))
        .collect()
}

/// Like `Program::storage_requirements`, including the explicit entry points
/// and service handlers of this backend request. Keep the first use site.
pub fn storage_requirements(
    request: &BuildRequest,
    program: &Program,
) -> BTreeMap<&'static str, Site> {
    let mut requirements = BTreeMap::new();
    for module in reached(request, program) {
        module.each_storage_requirement(|name, site| {
            requirements.entry(name).or_insert(site);
        });
    }
    requirements
}

fn declared(request: &BuildRequest, name: &str) -> bool {
    request
        .target
        .required_capabilities
        .iter()
        .any(|cap| cap.name == name && cap.version == STORAGE_CAPABILITY_VERSION)
}

pub(crate) fn undeclared(request: &BuildRequest, program: &Program) -> Option<String> {
    for (name, span) in storage_requirements(request, program) {
        if !declared(request, name) {
            return Some(format!(
                "IR uses undeclared storage capability `{name}` at {}:{}..{}",
                span.file.index(),
                span.start,
                span.end
            ));
        }
    }
    None
}

fn unsupported(name: &str, site: Option<Site>) -> Vec<Diagnostic> {
    vec![Diagnostic {
        code: "P012".into(),
        severity: Severity::Error,
        message: format!("unsupported or undeclared storage capability `{name}`"),
        span: site.map(|span| Span {
            file: span.file.index(),
            start: span.start,
            end: span.end,
        }),
        notes: Vec::new(),
    }]
}

/// Validate the private instruction subset implemented by a component.
/// Device, placement and allocation requests are never inferred from ordinary
/// local storage. An advertised class does not authorize an arbitrary operation.
pub fn check_storage(
    request: &BuildRequest,
    program: &Program,
    supported: &[&str],
) -> Result<(), Vec<Diagnostic>> {
    for module in reached(request, program) {
        let mut missing = None;
        module.each_storage_requirement(|name, span| {
            if !declared(request, name) || !supported.contains(&name) {
                missing.get_or_insert((name, span));
            }
        });
        module.each_unsupported_private_storage(|name, span| {
            missing.get_or_insert((name, span));
        });
        if let Some((name, span)) = missing {
            return Err(unsupported(name, Some(span)));
        }
    }
    // A caller can also omit an instruction while retaining its requirement
    // in the header, or supply two different versions of the same capability.
    for cap in &request.target.required_capabilities {
        if (cap.name.starts_with("storage.")
            || cap.name.starts_with("memory.")
            || cap.name.starts_with("ownership."))
            && (!supported.contains(&cap.name.as_str())
                || cap.version != STORAGE_CAPABILITY_VERSION)
        {
            return Err(unsupported(&cap.name, None));
        }
    }
    Ok(())
}
