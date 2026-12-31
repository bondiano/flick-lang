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
use crate::session::{StateCellSpec, SwapReport, VmSession};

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
            let mut payload: AttachSwapPayload =
                decode_cbor_b64(b64, "hotSwap.swap").map_err(|e| (ERR_INVALID_PARAMS, e))?;
            mark_client_files(&mut payload.incoming);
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
            let mut payload: AttachMigrationBatchPayload =
                decode_cbor_b64(b64, "hotSwap.migration").map_err(|e| (ERR_INVALID_PARAMS, e))?;
            for step in &mut payload.migrations {
                mark_client_files(&mut step.migrate_program);
                prepare_client_bytecode(&step.migrate_program, &step.migrate_entry, &known_set)
                    .map_err(|e| (ERR_INVALID_PARAMS, e))?;
            }
            let (batch, specs) = payload.into_batch();
            (Some(batch), specs)
        }
        None => (None, Vec::new()),
    };

    let interface = req
        .commit_interface_b64
        .as_deref()
        .map(|encoded| decode_cbor_b64::<Interface>(encoded, "hotSwap.commit_iface"))
        .transpose()
        .map_err(|e| (ERR_INVALID_PARAMS, e))?;
    if let Some((prog_b64, from, to, scheme_b64)) = &req.alias_global {
        // A swap can invalidate the source value. The CLI aliases the
        // committed migration in a separate request.
        if swap_req.is_some() || mig_batch.is_some() {
            return Err((
                ERR_INVALID_PARAMS,
                "send a post-migration alias separately".to_owned(),
            ));
        }
        let mut program: Program =
            decode_cbor_b64(prog_b64, "hotSwap.alias_prog").map_err(|e| (ERR_INVALID_PARAMS, e))?;
        mark_client_files(&mut program);
        let scheme = scheme_b64
            .as_deref()
            .map(|encoded| decode_cbor_b64::<Type>(encoded, "hotSwap.alias_scheme"))
            .transpose()
            .map_err(|e| (ERR_INVALID_PARAMS, e))?;
        with_attach_sandbox(session, attach_sandbox, |sess| {
            sess.alias_migrated_global(&program, from, to, scheme)
        })
        .map_err(|e| (ERR_EXECUTION, e.to_string()))?;
    }

    // The client may supply metadata for declarations the session did not
    // know. A rejected replacement must not leave that metadata installed.
    let mut added_schemes = Vec::new();
    let mut added_cells = Vec::new();
    let report = with_attach_sandbox(session, attach_sandbox, |sess| {
        for (name, old_scheme) in old_schemes {
            if sess.binding_scheme(&name).is_none() {
                added_schemes.push(name.clone());
                sess.register_binding_scheme(name, old_scheme);
            }
        }
        for (name, ty, is_ref) in cell_specs {
            if sess.state_cell_type(&name).is_none() {
                sess.declare_state_cell(StateCellSpec {
                    name: name.clone(),
                    ty,
                    is_ref,
                })?;
                added_cells.push(name);
            }
        }
        sess.swap_with_migration(swap_req, mig_batch.as_ref())
    })
    .map_err(|e| {
        for name in added_schemes {
            session.binding_schemes.remove(&name);
        }
        for name in added_cells {
            session.state_cells.remove(&name);
        }
        (ERR_EXECUTION, e.to_string())
    })?;

    if let Some(iface) = interface {
        session.register_module_interface(iface);
    }
    swap_response(session, report, diagnostics)
}

fn swap_response(
    session: &VmSession,
    report: SwapReport,
    diagnostics: &dyn AttachDiagnosticSink,
) -> Result<Value, (i64, String)> {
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

/// Marks the files of code that a client compiled: it numbers them on its
/// own, so a stop in such code must not show a line of the program's file.
pub(super) fn mark_client_files(program: &mut Program) {
    const CLIENT: u32 = 1 << 31;
    let functions = program.debug.functions.values_mut();
    let spans = (program.op_spans.values_mut())
        .chain(functions.filter_map(|function| function.span.as_mut()));
    for span in spans {
        span.file |= CLIENT;
    }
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
    effective.capabilities = effective.capabilities.intersection(session.capabilities());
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
