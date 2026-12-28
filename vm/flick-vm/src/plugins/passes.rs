//! Preparation passes: bytecode to bytecode, as CBOR of the prepared image.
//! A pass runs twice on the same input and must return the same bytes;
//! what it returns must decode and pass the bytecode verifier.

use flick_core::ir::cbor;

use crate::engine::Prepared;
use crate::sandbox::verify_bytecode;

use super::{Linked, PluginError};

/// The CBOR a pass receives: the prepared image, its instructions named
/// as the VM's bytecode names them. The form follows the VM's revision.
///
/// # Errors
/// When the image cannot be written, which a valid image never is.
pub fn encode_bytecode(prepared: &Prepared) -> Result<Vec<u8>, String> {
    let mut out = Vec::new();
    ciborium::into_writer(prepared, &mut out).map_err(|e| e.to_string())?;
    Ok(out)
}

/// Reads what [`encode_bytecode`] writes.
///
/// # Errors
/// When `bytes` are no prepared image.
pub fn decode_bytecode(bytes: &[u8]) -> Result<Prepared, String> {
    crate::ensure_host_installed();
    let mut prepared: Prepared = cbor::read(&mut &*bytes).map_err(|e| e.to_string())?;
    prepared.recompute_block_lengths();
    Ok(prepared)
}

/// Runs every pass of `plugins`, in the order the plugins were loaded.
pub(crate) fn apply_passes(prepared: Prepared, plugins: &Linked) -> Result<Prepared, PluginError> {
    let mut current = prepared;
    for loaded in &plugins.0.loaded {
        let plugin = &loaded.descriptor.id;
        for pass in &loaded.descriptor.passes {
            let invalid = |reason: String| PluginError::InvalidPass {
                plugin: plugin.clone(),
                pass: pass.clone(),
                reason,
            };
            let input = encode_bytecode(&current).map_err(invalid)?;
            let run = || {
                loaded
                    .host
                    .run_pass(pass, &input)
                    .map_err(|reason| PluginError::Failed {
                        plugin: plugin.clone(),
                        call: format!("run-pass {pass}"),
                        reason,
                    })
            };
            let first = run()?;
            if run()? != first {
                return Err(PluginError::NondeterministicPass {
                    plugin: plugin.clone(),
                    pass: pass.clone(),
                });
            }
            let output = decode_bytecode(&first).map_err(invalid)?;
            // the layouts come from the validated program, not from a pass
            if output.c_structs != current.c_structs {
                return Err(invalid("it changed the C struct layouts".to_owned()));
            }
            verify_bytecode(&output).map_err(|e| invalid(e.to_string()))?;
            current = output;
        }
    }
    Ok(current)
}
