use flick_backend::{
    Capability, Descriptor, location_requirements_view, storage_requirements_view,
};
use flick_core::build::unconfirmed_no_alloc;
use flick_core::diagnostics::{Diagnostic, codes};
use flick_core::source::Span;
use flick_ir::{NO_ALLOC_CAPABILITY, STORAGE_CAPABILITY_VERSION};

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
    for (name, site) in location_requirements_view(&data.request, &data.program.as_view()) {
        if !advertised(name) {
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
    for (name, site) in requirements {
        data.request.target.required_capabilities.push(Capability {
            name: name.into(),
            version: STORAGE_CAPABILITY_VERSION.into(),
        });
        if !descriptor
            .capabilities
            .iter()
            .any(|cap| cap.name == name && cap.version == STORAGE_CAPABILITY_VERSION)
        {
            let span = Span::new(data.files[site.file.index() as usize], site.start, site.end);
            if name == NO_ALLOC_CAPABILITY {
                // the preflight of JavaScript has already refused every site
                if !data.diagnostics.iter().any(|d| d.code == codes::T145) {
                    let backend = &data.request.backend.identity.id;
                    let refusal = unconfirmed_no_alloc(backend, span);
                    data.diagnostics.push(refusal);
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
