//! Plugin-projected `TargetFacts` attachment shared between full build
//! requests (`request.rs`) and early target validation (`check_target.rs`).

use std::collections::BTreeMap;

use flick_backend::{Abi, Descriptor, Input, InputKind, Projection};
use flick_core::project::Compilation;

/// Attaches plugin-projected `TargetFacts` for every module accepted by
/// `include_module` whenever `descriptor.projections` requests an exact
/// `(schema, version)` match, deduplicating identical payloads by SHA-256.
pub(crate) fn attach_plugin_projections_into(
    compilation: &Compilation,
    include_module: impl Fn(&str) -> bool,
    descriptor: &Descriptor,
    projections: &mut Vec<Projection>,
    inputs: &mut Vec<Input>,
    bytes: &mut BTreeMap<String, Vec<u8>>,
) {
    if descriptor.projections.is_empty() {
        return;
    }
    for module in &compilation.modules {
        if module.projections.is_empty() || !include_module(&module.name) {
            continue;
        }
        for fact in &module.projections {
            if !descriptor
                .projections
                .iter()
                .any(|p| p.name == fact.schema && p.version == fact.version)
            {
                continue;
            }
            if projections
                .iter()
                .any(|p| p.module == module.name && p.schema.name == fact.schema)
            {
                continue;
            }
            let sha256 = flick_backend::sha256(&fact.payload);
            let id = format!("projection/{}/{}/{sha256}", fact.schema, fact.version);
            if !bytes.contains_key(&id) {
                inputs.push(Input {
                    id: id.clone(),
                    kind: InputKind::TargetFacts,
                    sha256,
                    size: u64::try_from(fact.payload.len()).expect("host input fits u64"),
                });
                bytes.insert(id.clone(), fact.payload.clone());
            }
            projections.push(Projection {
                module: module.name.clone(),
                schema: Abi {
                    name: fact.schema.clone(),
                    version: fact.version.clone(),
                },
                input: id,
            });
        }
    }
}
