use flick_ir::ProgramView;

use super::{Failure, Generated, preflight_handshake, snapshot};
use crate::request::{measure_size, validate_request_program_sized, validate_request_sized};
use crate::validate::diagnostics;
use crate::{
    Backend, BuildRequest, DeclaredInputs, Descriptor, Diagnostic, Policy, validate_result,
};

pub(super) fn generate_wasm(
    backend: &dyn Backend,
    request: &BuildRequest,
    policy: &Policy,
    mut read: impl FnMut(&str) -> Option<Vec<u8>>,
    verify_determinism: bool,
) -> Result<Generated, Failure> {
    let protocol = Failure::Protocol;
    let (descriptor, request_bytes) = preflight_handshake(backend, request, policy, true)?;
    let mut inputs = snapshot(backend, request, request_bytes, &mut read)?;
    let validated = validate_request_sized(request, &mut inputs, policy.limits);
    backend.check_cancelled().map_err(Failure::Rejected)?;
    validated.map_err(protocol)?;
    execute_validated_wasm(
        backend,
        request,
        &descriptor,
        policy,
        &mut inputs,
        verify_determinism,
    )
}

pub(super) fn generate_program_wasm(
    backend: &dyn Backend,
    request: &mut BuildRequest,
    program: &ProgramView<'_>,
    policy: &Policy,
    mut read: impl FnMut(&str) -> Option<Vec<u8>>,
    verify_determinism: bool,
) -> Result<Generated, Failure> {
    let protocol = Failure::Protocol;
    let (descriptor, _) = preflight_handshake(backend, request, policy, false)?;
    let mut inputs = snapshot(backend, request, None, &mut read)?;
    let validated = validate_request_program_sized(request, program, &mut inputs, policy.limits);
    backend.check_cancelled().map_err(Failure::Rejected)?;
    validated.map_err(protocol)?;
    request.program = program.to_cbor();
    backend.check_cancelled().map_err(Failure::Rejected)?;
    let request_bytes = measure_size(request, policy.limits).map_err(protocol)?;
    inputs.set_verified_request_size(request, request_bytes);
    execute_validated_wasm(
        backend,
        request,
        &descriptor,
        policy,
        &mut inputs,
        verify_determinism,
    )
}

fn execute_validated_wasm(
    backend: &dyn Backend,
    request: &BuildRequest,
    descriptor: &Descriptor,
    policy: &Policy,
    inputs: &mut DeclaredInputs,
    verify_determinism: bool,
) -> Result<Generated, Failure> {
    let protocol = Failure::Protocol;
    let refused = |found: Vec<Diagnostic>, inputs: &mut DeclaredInputs| match diagnostics(
        request,
        &found,
        inputs,
        policy.limits,
    ) {
        Ok(()) if !found.is_empty() => Failure::Rejected(found),
        Ok(()) => protocol("backend refused a request without a diagnostic".into()),
        Err(why) => protocol(why),
    };
    let support = backend
        .check_target(request, inputs)
        .map_err(|d| refused(d, inputs))?;
    if request
        .target
        .required_capabilities
        .iter()
        .any(|c| !support.capabilities.contains(c))
        || support
            .capabilities
            .iter()
            .any(|c| !descriptor.capabilities.contains(c))
    {
        return Err(protocol(
            "target preflight returned inconsistent capabilities".into(),
        ));
    }
    let result = backend
        .generate(request, inputs)
        .map_err(|d| refused(d, inputs))?;
    if result
        .diagnostics
        .iter()
        .any(|d| d.severity == crate::Severity::Error)
    {
        diagnostics(request, &result.diagnostics, inputs, policy.limits).map_err(protocol)?;
        return Err(Failure::Rejected(result.diagnostics));
    }
    let order = validate_result(request, &result, policy, inputs).map_err(protocol)?;
    if verify_determinism {
        let repeated = backend
            .generate(request, inputs)
            .map_err(|d| refused(d, inputs))?;
        validate_result(request, &repeated, policy, inputs).map_err(protocol)?;
        if result != repeated {
            return Err(Failure::Unstable);
        }
    }
    Ok(Generated {
        result,
        order,
        replayed: verify_determinism,
    })
}
