//! Interface side-input verification mode (`case == "interfaces"`) for the
//! literal fixture backend.
//!
//! Reads every module's declared `ModuleInput.interface` via `inputs.read`,
//! checks its byte length and SHA-256 digest against the manifest, validates
//! the JSON `.iface` envelope, and writes `interfaces-report.json`.

use std::collections::BTreeMap;

use flick_backend::{
    Abi, Artifact, ArtifactKind, Backend, BuildRequest, BuildResult, Descriptor, Diagnostic,
    INTERFACE_PROJECTION, INTERFACE_PROJECTION_VERSION, Input, InputKind, Inputs, ModuleInput,
    ModuleRole, TargetSupport, sha256,
};
use serde_json::{Map, Value, json};

use super::{Literal, diagnostic};

/// Variant of [`Literal`] that declares `flick.interface@0.1.0` in its
/// descriptor so tests cover both backends that opt into module interface
/// inputs and backends that do not.
#[derive(Default)]
pub struct LiteralWithInterfaces;

impl Backend for LiteralWithInterfaces {
    fn describe(&self) -> Descriptor {
        let mut descriptor = Literal.describe();
        descriptor.identity.id = "test/literal-interfaces".into();
        descriptor.projections.push(Abi {
            name: INTERFACE_PROJECTION.into(),
            version: INTERFACE_PROJECTION_VERSION.into(),
        });
        descriptor
    }

    fn check_target(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
    ) -> Result<TargetSupport, Vec<Diagnostic>> {
        Literal.check_target(request, inputs)
    }

    fn generate(
        &self,
        request: &BuildRequest,
        inputs: &mut dyn Inputs,
    ) -> Result<BuildResult, Vec<Diagnostic>> {
        Literal.generate(request, inputs)
    }
}

fn verify_module_interface(
    module: &ModuleInput,
    id: &str,
    manifest: &BTreeMap<&str, &Input>,
    inputs: &mut dyn Inputs,
) -> Result<Value, Vec<Diagnostic>> {
    let declared = manifest.get(id).copied().ok_or_else(|| {
        diagnostic(
            &format!(
                "module `{}` references undeclared interface `{id}`",
                module.name
            ),
            None,
        )
    })?;
    if declared.kind != InputKind::Interface {
        return Err(diagnostic(
            &format!(
                "input `{id}` for `{}` is not an interface input",
                module.name
            ),
            None,
        ));
    }
    let bytes = inputs.read(id).map_err(|err| {
        diagnostic(
            &format!(
                "failed to read interface `{id}` for `{}`: {err:?}",
                module.name
            ),
            None,
        )
    })?;
    if u64::try_from(bytes.len()).ok() != Some(declared.size) {
        return Err(diagnostic(
            &format!("interface `{id}` size mismatch for `{}`", module.name),
            None,
        ));
    }
    let digest = sha256(&bytes);
    if digest != declared.sha256 {
        return Err(diagnostic(
            &format!("interface `{id}` digest mismatch for `{}`", module.name),
            None,
        ));
    }
    let parsed: Value = serde_json::from_slice(&bytes).map_err(|err| {
        diagnostic(
            &format!(
                "interface `{id}` is not valid JSON for `{}`: {err}",
                module.name
            ),
            None,
        )
    })?;
    if parsed.get("module").and_then(Value::as_str) != Some(module.name.as_str()) {
        return Err(diagnostic(
            &format!(
                "interface `{id}` describes wrong module for `{}`",
                module.name
            ),
            None,
        ));
    }
    let iface_version = parsed
        .get("iface-version")
        .and_then(Value::as_u64)
        .ok_or_else(|| {
            diagnostic(
                &format!(
                    "interface `{id}` lacks numeric iface-version for `{}`",
                    module.name
                ),
                None,
            )
        })?;
    Ok(json!({
        "input": id,
        "sha256": digest,
        "size": declared.size,
        "iface_version": iface_version,
    }))
}

pub(super) fn report_artifact(
    request: &BuildRequest,
    inputs: &mut dyn Inputs,
) -> Result<Artifact, Vec<Diagnostic>> {
    let manifest: BTreeMap<&str, &Input> = request
        .inputs
        .iter()
        .map(|input| (input.id.as_str(), input))
        .collect();
    let interface_input_count = request
        .inputs
        .iter()
        .filter(|input| input.kind == InputKind::Interface)
        .count();

    let mut own_modules = Map::new();
    let mut sample_builtins = Map::new();
    let mut modules_with_interface = 0usize;
    let mut builtin_with_interface_count = 0usize;
    let mut builtin_without_interface_count = 0usize;

    for module in &request.modules {
        let entry = if let Some(id) = &module.interface {
            let entry = verify_module_interface(module, id, &manifest, inputs)?;
            modules_with_interface += 1;
            if module.role == ModuleRole::Builtin {
                builtin_with_interface_count += 1;
            }
            entry
        } else {
            if module.role == ModuleRole::Builtin {
                builtin_without_interface_count += 1;
            }
            Value::Null
        };

        if module.role == ModuleRole::Own {
            own_modules.insert(module.name.clone(), entry);
        } else if module.role == ModuleRole::Builtin
            && matches!(module.name.as_str(), "Prelude" | "List" | "Option")
        {
            sample_builtins.insert(module.name.clone(), entry);
        }
    }

    let report = json!({
        "interface_input_count": interface_input_count,
        "module_count": request.modules.len(),
        "modules_with_interface": modules_with_interface,
        "builtin_with_interface_count": builtin_with_interface_count,
        "builtin_without_interface_count": builtin_without_interface_count,
        "own_modules": own_modules,
        "sample_builtins": sample_builtins,
    });
    let bytes = serde_json::to_vec_pretty(&report)
        .map_err(|e| diagnostic(&format!("interfaces report json failed: {e}"), None))?;
    Ok(Artifact {
        id: "interfaces-report".into(),
        path: "interfaces-report.json".into(),
        kind: ArtifactKind::Metadata,
        bytes,
    })
}
