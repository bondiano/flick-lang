use flick_backend::{Capability, Descriptor, storage_requirements_view};
use flick_core::diagnostics::{Diagnostic, codes};
use flick_core::source::Span;
use flick_ir::STORAGE_CAPABILITY_VERSION;

use super::Prepared;

/// Report the original site while the frontend still has the source mapping.
/// Handler and export roots are known only after preparing the environment.
pub(super) fn prepare(data: &mut Prepared, descriptor: &Descriptor) {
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
            data.diagnostics.push(Diagnostic::error(
                codes::P013,
                format!("backend lacks required capability `{name}`"),
                span,
            ));
        }
    }
}
