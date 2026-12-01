//! Safe-point hot-swap handling, sandbox scoping, and global metadata collection for attach.

use std::collections::{BTreeMap, BTreeSet};
use std::mem;

use flick_core::iface::{Interface, Namespace};
use flick_core::ir::memory::{Name, Program};
use flick_core::repl::{Session as ReplSession, TypePrintContext};
use flick_core::types::{Type, show_signature};
use serde_json::Value;

use crate::image::{compiler_hash, memory_ir_hash};
use crate::sandbox::SandboxConfig;
use crate::session::{StateCellSpec, VmSession};

use super::config::{AttachDiagnosticEvent, AttachDiagnosticSink, DEFAULT_ATTACH_FUEL};
use super::handler::{ERR_EXECUTION, ERR_INVALID_PARAMS};
use super::wire::{
    AttachGlobalInfo, AttachHotSwapRequest, AttachHotSwapResponse, AttachMigrationBatchPayload,
    AttachSwapPayload, decode_cbor_b64, hash_to_hex, prepare_client_bytecode,
};

pub(super) fn handle_hot_swap(
    session: &mut VmSession,
    params: &Value,
    attach_sandbox: &SandboxConfig,
    diagnostics: &dyn AttachDiagnosticSink,
) -> Result<Value, (i64, String)> {
    let req: AttachHotSwapRequest =
        serde_json::from_value(params.clone()).map_err(|e| (ERR_INVALID_PARAMS, e.to_string()))?;
    verify_hashes(&req.compiler_hash, &req.memory_ir_hash)?;
    let known_set: BTreeSet<Name> = collect_known_globals(session).into_iter().collect();

    let (swap_req, old_schemes) = match &req.swap_b64 {
        Some(b64) => {
            let payload: AttachSwapPayload =
                decode_cbor_b64(b64, "hotSwap.swap").map_err(|e| (ERR_INVALID_PARAMS, e))?;
            for (target, _, _) in &payload.targets {
                prepare_client_bytecode(&payload.incoming, target, &known_set)
                    .map_err(|e| (ERR_INVALID_PARAMS, e))?;
            }
            let (sr, olds) = payload.into_request();
            (Some(sr), olds)
        }
        None => (None, Vec::new()),
    };

    let (mig_batch, cell_specs) = match &req.migration_b64 {
        Some(b64) => {
            let payload: AttachMigrationBatchPayload =
                decode_cbor_b64(b64, "hotSwap.migration").map_err(|e| (ERR_INVALID_PARAMS, e))?;
            for step in &payload.migrations {
                prepare_client_bytecode(&step.migrate_program, &step.migrate_entry, &known_set)
                    .map_err(|e| (ERR_INVALID_PARAMS, e))?;
            }
            let (batch, specs) = payload.into_batch();
            (Some(batch), specs)
        }
        None => (None, Vec::new()),
    };

    for (name, old_scheme) in old_schemes {
        if session.binding_scheme(&name).is_none() {
            session.register_binding_scheme(name, old_scheme);
        }
    }
    for (cell_name, old_ty, is_ref) in cell_specs {
        if session.state_cell_type(&cell_name).is_none() {
            session
                .declare_state_cell(StateCellSpec {
                    name: cell_name,
                    ty: old_ty,
                    is_ref,
                })
                .map_err(|e| (ERR_EXECUTION, e.to_string()))?;
        }
    }

    let report = with_attach_sandbox(session, attach_sandbox, |sess| {
        sess.swap_with_migration(swap_req, mig_batch.as_ref())
    })
    .map_err(|e| (ERR_EXECUTION, e.to_string()))?;

    if let Some(iface_b64) = &req.commit_interface_b64 {
        let iface: Interface = decode_cbor_b64(iface_b64, "hotSwap.commit_iface")
            .map_err(|e| (ERR_INVALID_PARAMS, e))?;
        session.register_module_interface(iface);
    }
    if let Some((prog_b64, from, to, scheme_b64)) = &req.alias_global {
        let alias_prog: Program =
            decode_cbor_b64(prog_b64, "hotSwap.alias_prog").map_err(|e| (ERR_INVALID_PARAMS, e))?;
        let new_scheme = match scheme_b64 {
            Some(s) => Some(
                decode_cbor_b64::<Type>(s, "hotSwap.alias_scheme")
                    .map_err(|e| (ERR_INVALID_PARAMS, e))?,
            ),
            None => None,
        };
        session
            .alias_migrated_global(&alias_prog, from, to, new_scheme)
            .map_err(|e| (ERR_EXECUTION, e.to_string()))?;
    }

    let mut logged_bindings = report.swapped_bindings.clone();
    for m in &report.migrated_cells {
        if !logged_bindings.contains(&m.cell) {
            logged_bindings.push(m.cell.clone());
        }
    }
    if !logged_bindings.is_empty() {
        diagnostics.on_event(&AttachDiagnosticEvent::HotSwapCommitted {
            bindings: logged_bindings,
        });
    }

    let resp = AttachHotSwapResponse {
        swapped_bindings: report.swapped_bindings,
        invalidated_bindings: report.invalidated_bindings,
        migrated_cells: report
            .migrated_cells
            .into_iter()
            .map(|c| (c.cell, c.version))
            .collect(),
        bytecode_verified: report.bytecode_verified,
        known_globals: collect_known_globals(session),
    };
    serde_json::to_value(resp).map_err(|e| (ERR_EXECUTION, e.to_string()))
}

pub(super) fn verify_hashes(client_compiler: &str, client_ir: &str) -> Result<(), (i64, String)> {
    let expected_compiler = hash_to_hex(&compiler_hash());
    if client_compiler != expected_compiler {
        return Err((
            ERR_INVALID_PARAMS,
            format!(
                "compiler hash mismatch: client `{client_compiler}`, server `{expected_compiler}`"
            ),
        ));
    }
    let expected_ir = hash_to_hex(&memory_ir_hash());
    if client_ir != expected_ir {
        return Err((
            ERR_INVALID_PARAMS,
            format!("memory-IR hash mismatch: client `{client_ir}`, server `{expected_ir}`"),
        ));
    }
    Ok(())
}

pub(super) fn with_attach_sandbox<R>(
    session: &mut VmSession,
    attach_sandbox: &SandboxConfig,
    f: impl FnOnce(&mut VmSession) -> R,
) -> R {
    let mut effective = attach_sandbox.clone();
    if effective.limits.fuel.is_none() {
        effective.limits.fuel = Some(DEFAULT_ATTACH_FUEL);
    }
    let saved_sandbox = mem::replace(&mut session.sandbox, effective.clone());
    let saved_fuel = mem::replace(
        &mut session.fuel,
        effective.limits.fuel.unwrap_or(DEFAULT_ATTACH_FUEL),
    );
    let out = f(session);
    session.sandbox = saved_sandbox;
    session.fuel = saved_fuel;
    out
}

pub(super) fn register_phrase_metadata(session: &mut VmSession, interface: Interface) {
    let mod_name = interface.module.clone();
    for exp in &interface.exports {
        if exp.entity.module != mod_name || exp.entity.namespace != Namespace::Value {
            continue;
        }
        let Some(scheme) = exp.scheme.as_ref() else {
            continue;
        };
        let mem_name = Name::new(&mod_name, &exp.entity.name);
        session.register_binding_scheme(mem_name.clone(), scheme.clone());
        if let Some(inner_ty) = ReplSession::unwrap_ref_type(scheme)
            && session.has_global(&mem_name)
        {
            let _ = session.declare_state_cell(StateCellSpec {
                name: mem_name,
                ty: inner_ty,
                is_ref: true,
            });
        }
    }
    session.register_module_interface(interface);
}

pub(super) fn build_session_type_context(
    session: &VmSession,
    current_module: &str,
) -> TypePrintContext {
    let mut ifaces: Vec<&Interface> = session.modules.values().collect();
    ifaces.extend(session.module_declarations.values());
    TypePrintContext::from_interfaces(ifaces, current_module)
}

pub(super) fn collect_known_globals(session: &VmSession) -> Vec<Name> {
    let mut set: BTreeSet<Name> = session
        .program
        .program()
        .globals
        .iter()
        .map(|g| g.name.clone())
        .collect();
    set.extend(session.persistent.globals.keys().cloned());
    set.into_iter().collect()
}

pub(super) fn collect_global_infos(
    session: &VmSession,
    filter_module: Option<&str>,
) -> Vec<AttachGlobalInfo> {
    let mut by_key: BTreeMap<(String, String), AttachGlobalInfo> = BTreeMap::new();
    for g in &session.program.program().globals {
        if g.name.module.starts_with('$')
            || g.name.name.starts_with('$')
            || g.name.name.starts_with("instance ")
            || g.name.name.starts_with("__repl_")
        {
            continue;
        }
        if filter_module.is_some_and(|m| m != g.name.module) {
            continue;
        }
        let sig = session.binding_scheme(&g.name).map(show_signature);
        let initialized = session.persistent.globals.contains_key(&g.name);
        by_key.insert(
            (g.name.module.clone(), g.name.name.clone()),
            AttachGlobalInfo {
                module: g.name.module.clone(),
                name: g.name.name.clone(),
                signature: sig,
                initialized,
            },
        );
    }
    for (mod_name, decls) in session
        .module_declarations
        .iter()
        .chain(session.modules.iter())
    {
        if mod_name.starts_with('$') || filter_module.is_some_and(|m| m != mod_name) {
            continue;
        }
        for exp in &decls.exports {
            if exp.entity.module != *mod_name
                || exp.entity.namespace != Namespace::Value
                || exp.entity.name.starts_with('$')
                || exp.entity.name.starts_with("__repl_")
            {
                continue;
            }
            let key = (mod_name.clone(), exp.entity.name.clone());
            by_key.entry(key).or_insert_with(|| {
                let name = Name::new(mod_name, &exp.entity.name);
                AttachGlobalInfo {
                    module: mod_name.clone(),
                    name: exp.entity.name.clone(),
                    signature: exp.scheme.as_ref().map(show_signature),
                    initialized: session.persistent.globals.contains_key(&name),
                }
            });
        }
    }
    by_key.into_values().collect()
}
