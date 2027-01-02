use flick_backend::{
    Capability, Descriptor, location_requirements_view, storage_requirements_view,
};
use flick_core::build::{unconfirmed_host_stack, unconfirmed_no_alloc};
use flick_core::diagnostics::{Diagnostic, codes};
use flick_core::source::Span;
use flick_ir::{HOST_STACK_CAPABILITY, NO_ALLOC_CAPABILITY, STORAGE_CAPABILITY_VERSION};

use super::Prepared;

/// Report the original site while the frontend still has the source mapping.
/// Handler and export roots are known only after preparing the environment.
/// An arena location the backend cannot allocate in is refused here, before
/// the backend runs, at the site of its witness.
pub(super) fn prepare(data: &mut Prepared, descriptor: &Descriptor) {
    let advertised = |name: &str| {
        descriptor
            .capabilities
            .iter()
            .any(|cap| cap.name == name && cap.version == STORAGE_CAPABILITY_VERSION)
    };
    let wasm_native = data.request.backend.identity.id == "flick/native"
        && data
            .request
            .target
            .environment
            .platform
            .starts_with("wasm32");
    for (name, site) in location_requirements_view(&data.request, &data.program.as_view()) {
        // the native backend has a linear memory in one of its environments
        let elsewhere = name == "memory.linear"
            && data.request.backend.identity.id == "flick/native"
            && !wasm_native;
        if !advertised(name) || elsewhere {
            let span = Span::new(data.files[site.file.index() as usize], site.start, site.end);
            data.diagnostics.push(Diagnostic::error(
                codes::T133,
                format!(
                    "the `{}` backend cannot allocate an arena here: it lacks capability `{name}`",
                    data.request.backend.identity.id
                ),
                span,
            ));
        }
    }
    let requirements = storage_requirements_view(&data.request, &data.program.as_view());
    let missing_host_stack = (requirements.get(HOST_STACK_CAPABILITY).copied())
        .filter(|_| !advertised(HOST_STACK_CAPABILITY) || wasm_native);
    for (name, site) in requirements {
        data.request.target.required_capabilities.push(Capability {
            name: name.into(),
            version: STORAGE_CAPABILITY_VERSION.into(),
        });
        let supports_cap = advertised(name)
            && !(wasm_native && matches!(name, HOST_STACK_CAPABILITY | "memory.alignment"));
        if !supports_cap {
            let span = Span::new(data.files[site.file.index() as usize], site.start, site.end);
            // a host stack buffer also demands its alignment and no allocation
            if name != HOST_STACK_CAPABILITY && missing_host_stack == Some(site) {
                continue;
            }
            if name == NO_ALLOC_CAPABILITY {
                // the preflight of JavaScript has already refused every site
                if !data.diagnostics.iter().any(|d| d.code == codes::T145) {
                    let backend = &data.request.backend.identity.id;
                    let refusal = unconfirmed_no_alloc(backend, span);
                    data.diagnostics.push(refusal);
                }
                continue;
            }
            if name == HOST_STACK_CAPABILITY {
                if !data.diagnostics.iter().any(|d| d.code == codes::T150) {
                    let backend = &data.request.backend.identity.id;
                    data.diagnostics.push(unconfirmed_host_stack(backend, span));
                }
                continue;
            }
            data.diagnostics.push(Diagnostic::error(
                codes::P013,
                format!("backend lacks required capability `{name}`"),
                span,
            ));
        }
    }
}
