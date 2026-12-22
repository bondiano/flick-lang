//! Validation of serialized storage-capability contracts in `.iface` files (`#1282`).

use std::collections::BTreeSet;

use crate::types::{
    Form, TypeDef, is_storage_capability_name, kind_supports_capability, variance_param_kinds,
};

/// Validates every [`CapabilityContract`] attached to `definition`.
///
/// Rejects unknown or duplicate capability classes, contracts attached to
/// transparent/non-contract forms, out-of-range or duplicate parameter indices
/// in `when`, parameters whose kind cannot carry storage capabilities, and
/// unknown requirement classes.
pub(super) fn validate_capabilities(
    module: &str,
    name: &str,
    definition: &TypeDef,
) -> Result<(), String> {
    if definition.capabilities.is_empty() {
        return Ok(());
    }
    if !matches!(definition.form, Form::Nominal { .. } | Form::Error) && definition.native.is_none()
    {
        return Err(format!(
            "unexpected storage capability contract on {module}.{name}: only opaque/nominal, error, or `@native` types publish capability contracts"
        ));
    }
    let param_kinds = variance_param_kinds(&definition.kind);
    let mut seen_classes = BTreeSet::new();
    for contract in &definition.capabilities {
        if !is_storage_capability_name(&contract.class) {
            return Err(format!(
                "unknown storage capability `{}` on {module}.{name}: expected `send`, `share`, or `deep_immutable`",
                contract.class
            ));
        }
        if !seen_classes.insert(contract.class.as_str()) {
            return Err(format!(
                "duplicate storage capability `{}` on {module}.{name}",
                contract.class
            ));
        }
        let mut seen_params = BTreeSet::new();
        for (index, required) in &contract.when {
            if !is_storage_capability_name(required) {
                return Err(format!(
                    "unknown storage capability requirement `{required}` in `{}` contract on {module}.{name}",
                    contract.class
                ));
            }
            if !seen_params.insert(*index) {
                return Err(format!(
                    "duplicate parameter index {index} in `{}` contract on {module}.{name}",
                    contract.class
                ));
            }
            let Some(kind) = param_kinds.get(*index) else {
                return Err(format!(
                    "parameter index {index} out of range (arity {}) in `{}` contract on {module}.{name}",
                    param_kinds.len(),
                    contract.class
                ));
            };
            if !kind_supports_capability(kind) {
                return Err(format!(
                    "parameter {index} of kind `{kind}` cannot carry storage capability `{required}` in `{}` contract on {module}.{name}",
                    contract.class
                ));
            }
        }
    }
    Ok(())
}
