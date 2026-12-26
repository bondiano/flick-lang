//! Only verified locked libraries and a backend that speaks this template format
//! receive pages. The guest cannot supply a path or choose another package's action.
use flick_backend::host::runtime::Cancellation;
use flick_backend::{Artifact, ArtifactKind, Descriptor, Failure, InputKind, sha256};
use flick_backend_support::specialize::templates::{
    ARTIFACT_PREFIX, CAPABILITY, INPUT_PREFIX, MAX_TEMPLATE_BYTES,
};
use flick_core::project::{Compilation, Project, lock::LOCK_FILE, store};

use super::Prepared;
use crate::{cache::go_templates, component, fetch, toolchain};

fn supports_templates(backend_id: &str) -> bool {
    matches!(backend_id, "flick/go" | "flick/native")
}

impl Prepared {
    pub(super) fn go_templates(
        &mut self,
        project: &Project,
        compilation: &Compilation,
        descriptor: &Descriptor,
    ) {
        if !supports_templates(&self.request.backend.identity.id)
            || !descriptor
                .capabilities
                .iter()
                .any(|c| c.name == CAPABILITY && c.version == "1.0.0")
        {
            return;
        }
        let (Ok(lock), Some(store), Some(compiler)) = (
            fetch::read_lock(&project.root.join(LOCK_FILE)),
            store::store_dir(),
            toolchain::fingerprint(),
        ) else {
            return;
        };
        let mut remaining = 8 * MAX_TEMPLATE_BYTES;
        for module in &compilation.modules {
            let Some(name) = &module.package else {
                continue;
            };
            let Some(package) = lock
                .packages
                .iter()
                .find(|p| &p.name == name && module.path.starts_with(p.dir(&store)))
            else {
                continue;
            };
            let target = &self.request.target;
            let mut context = Vec::new();
            ciborium::into_writer(
                &(
                    "go-specialization-page-v1",
                    &compiler,
                    &self.request.backend,
                    &target.ir_version,
                    &target.runtime_abis,
                    &target.environment,
                    &target.tags,
                    &target.profile,
                    &target.options,
                    &package.name,
                    &package.version,
                    &package.source,
                    &package.checksum,
                    &module.name,
                ),
                &mut context,
            )
            .expect("template namespace serializes");
            let action = sha256(&context);
            if remaining < MAX_TEMPLATE_BYTES {
                break;
            }
            let bytes = go_templates::load(&action).unwrap_or_default();
            remaining -= bytes.len();
            self.input(
                format!("{INPUT_PREFIX}{action}/{}", module.name),
                InputKind::Resource,
                bytes,
            );
        }
    }

    /// Optional pages share the component's input, memory, output and file limits.
    /// Retry the verified component once without those pages, before any tool runs.
    pub(in crate::backends) fn with_optional_go_templates<T>(
        &mut self,
        mut generate: impl FnMut(&mut Self) -> Result<T, Failure>,
    ) -> Result<T, Failure> {
        let result = generate(self);
        let resource_failure = match &result {
            Err(Failure::Protocol(_)) => true,
            Err(Failure::Rejected(ds)) => ds.iter().any(|d| d.code == "P013"),
            _ => false,
        };
        if !resource_failure || !supports_templates(&self.request.backend.identity.id) {
            return result;
        }
        let count = self.request.inputs.len();
        self.request.inputs.retain(|i| {
            if i.kind == InputKind::Resource && i.id.starts_with(INPUT_PREFIX) {
                self.bytes.remove(&i.id);
                false
            } else {
                true
            }
        });
        if count == self.request.inputs.len()
            || component::cancellation().is_ok_and(Cancellation::is_cancelled)
        {
            return result;
        }
        generate(self)
    }

    pub(in crate::backends) fn go_template_action<'a, 'b>(
        &'a self,
        artifact: &'b Artifact,
    ) -> Option<(&'b str, &'a str)> {
        if !supports_templates(&self.request.backend.identity.id)
            || artifact.kind != ArtifactKind::Metadata
        {
            return None;
        }
        let module = artifact.id.strip_prefix(ARTIFACT_PREFIX)?;
        self.request
            .inputs
            .iter()
            .filter(|i| i.kind == InputKind::Resource)
            .find_map(|i| {
                let (action, allowed) = i.id.strip_prefix(INPUT_PREFIX)?.split_once('/')?;
                (allowed == module).then_some((module, action))
            })
    }
}
