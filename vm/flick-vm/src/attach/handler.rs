//! Safe-point execution of attach protocol methods (`describe`, `listGlobals`,
//! `showValue`, and `eval`) on [`crate::session::VmSession`].

use std::collections::BTreeSet;
use std::slice;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::time::{Duration, Instant};

use flick_core::iface::Interface;
use flick_core::ir::memory::{self, Name, Program};
use flick_core::repl::TypePrintContext;
use flick_core::types::Type;
use serde_json::Value;

use crate::image::{compiler_hash, memory_ir_hash};
use crate::reference::ProgramOutcome;
use crate::sandbox::{SandboxConfig, SandboxError, check_program_capabilities};
use crate::session::{EvalOutcome, PrintableEvalOutcome, VmSession};

use super::control::{Control, ERR_NO_CONTROL};
use super::handler_swap::{
    build_session_type_context, collect_global_infos, collect_known_globals, handle_hot_swap,
    mark_client_files, register_phrase_metadata, verify_hashes, with_attach_sandbox,
};
use super::server::{AttachServer, CLIENT_LEFT, QueuedAttachWork};
use super::wire::{
    AttachDescribeResult, AttachEvalKind, AttachEvalOutcomeWire, AttachEvalRequest,
    AttachEvalResponse, AttachListGlobalsParams, AttachListGlobalsResult, AttachModuleInfo,
    AttachSaveImageRequest, AttachSaveImageResponse, AttachShowValueRequest,
    AttachShowValueResponse, AttachSkippedResource, PROTOCOL_VERSION, decode_cbor_b64,
    encode_bytes_b64, encode_cbor_b64, hash_to_hex, prepare_client_bytecode,
};

pub(super) const ERR_INVALID_PARAMS: i64 = -32602;
pub(super) const ERR_EXECUTION: i64 = -32010;

/// How many requests are answered before `main` goes on, or the end of a pause
/// is looked for: a client may send them faster than that.
const REQUESTS_AT_ONCE: usize = 64;
/// How long a program that has ended waits for its controller to ask.
const LAST_ANSWER: Duration = Duration::from_millis(250);

impl VmSession {
    /// Services the queued [`AttachServer`] requests at the current VM safe
    /// point, up to a limit that leaves time for others.
    pub fn service_attach_pending(
        &mut self,
        server: &AttachServer,
        entry_module: Option<&str>,
    ) -> usize {
        self.serve_pending(server, entry_module, None)
    }

    pub(super) fn serve_pending(
        &mut self,
        server: &AttachServer,
        entry_module: Option<&str>,
        mut control: Option<&mut Control<'_>>,
    ) -> usize {
        let mut count = 0;
        while count < REQUESTS_AT_ONCE
            && !server.asked_to_end()
            && let Some(work) = server.try_recv_work()
        {
            dispatch_safe_point_work(self, &work, entry_module, server, control.as_deref_mut());
            count += 1;
        }
        count
    }

    /// Answers what is asked as the program ends. Its controller learns of the
    /// end from its next answer, and not from a connection that is cut.
    pub(super) fn serve_last(
        &mut self,
        server: &AttachServer,
        entry_module: Option<&str>,
        control: &mut Control<'_>,
    ) {
        let until = Instant::now() + LAST_ANSWER;
        while control.has_news() && Instant::now() < until {
            let left = until.saturating_duration_since(Instant::now());
            let Some(work) = server.recv_work_timeout(left) else {
                break;
            };
            dispatch_safe_point_work(self, &work, entry_module, server, Some(control));
        }
        let _ = self.serve_pending(server, entry_module, Some(control));
    }
}

pub(super) fn dispatch_safe_point_work(
    session: &mut VmSession,
    work: &QueuedAttachWork,
    entry_module: Option<&str>,
    server: &AttachServer,
    mut control: Option<&mut Control<'_>>,
) {
    let attach_sandbox = server.config().sandbox();
    let eval_interrupt = server.eval_interrupt();
    let result = match work.method.as_str() {
        CLIENT_LEFT => {
            if let Some(control) = &mut control {
                control.client_left(session);
            }
            return;
        }
        method if method.starts_with("debug/") => match &mut control {
            Some(control) => control.answer(session, method, &work.params),
            None => Err((ERR_NO_CONTROL, "no program runs here".to_owned())),
        },
        "describe" => handle_describe(session, entry_module),
        "listGlobals" => handle_list_globals(session, &work.params),
        "showValue" => handle_show_value(session, &work.params, attach_sandbox, eval_interrupt),
        "eval" => handle_eval(session, &work.params, attach_sandbox, eval_interrupt),
        "hotSwap" => {
            if let Some(control) = &mut control {
                control.code_changed();
            }
            handle_hot_swap(session, &work.params, attach_sandbox, server.diagnostics())
        }
        "saveImage" => handle_save_image(session, &work.params, entry_module),
        other => Err((ERR_INVALID_PARAMS, format!("unsupported method `{other}`"))),
    };
    // A look at the state is no work: a client may ask for it again and again.
    if work.method != "debug/state"
        && let Some(control) = &mut control
    {
        control.heard();
    }
    match result {
        Ok(val) => work.reply_ok(&val),
        Err((code, msg)) => work.reply_err(code, &msg),
    }
}

fn handle_describe(
    session: &VmSession,
    entry_module: Option<&str>,
) -> Result<Value, (i64, String)> {
    let mut modules = Vec::new();
    for (mod_name, iface) in &session.modules {
        if mod_name.starts_with('$') {
            continue;
        }
        let decls = session.module_declarations.get(mod_name).unwrap_or(iface);
        let package = session.module_packages.get(mod_name).cloned().flatten();
        let interface_b64 = encode_cbor_b64(iface).map_err(|e| (ERR_EXECUTION, e))?;
        let declarations_b64 = encode_cbor_b64(decls).map_err(|e| (ERR_EXECUTION, e))?;
        modules.push(AttachModuleInfo {
            name: mod_name.clone(),
            package,
            interface_b64,
            declarations_b64,
        });
    }
    let globals = collect_global_infos(session, None);
    let known_globals = collect_known_globals(session);
    let out = AttachDescribeResult {
        protocol: PROTOCOL_VERSION.to_owned(),
        compiler_hash: hash_to_hex(&compiler_hash()),
        memory_ir_hash: hash_to_hex(&memory_ir_hash()),
        entry_module: entry_module.map(str::to_owned),
        modules,
        globals,
        known_globals,
    };
    serde_json::to_value(out).map_err(|e| (ERR_EXECUTION, e.to_string()))
}

fn handle_list_globals(session: &VmSession, params: &Value) -> Result<Value, (i64, String)> {
    let parsed: AttachListGlobalsParams =
        serde_json::from_value(params.clone()).unwrap_or_default();
    let modules: Vec<String> = session
        .loaded_modules()
        .into_iter()
        .filter(|m| !m.starts_with('$'))
        .collect();
    let globals = collect_global_infos(session, parsed.module.as_deref());
    let out = AttachListGlobalsResult { modules, globals };
    serde_json::to_value(out).map_err(|e| (ERR_EXECUTION, e.to_string()))
}

fn handle_show_value(
    session: &mut VmSession,
    params: &Value,
    attach_sandbox: &SandboxConfig,
    eval_interrupt: &Arc<AtomicBool>,
) -> Result<Value, (i64, String)> {
    let req: AttachShowValueRequest =
        serde_json::from_value(params.clone()).map_err(|e| (ERR_INVALID_PARAMS, e.to_string()))?;
    let target = Name::new(&req.module, &req.name);
    if !session.has_global(&target) && !session.persistent.globals.contains_key(&target) {
        let resp = AttachShowValueResponse {
            found: false,
            value: None,
            scheme_b64: None,
            error: None,
        };
        return serde_json::to_value(resp).map_err(|e| (ERR_EXECUTION, e.to_string()));
    }
    if !session.persistent.globals.contains_key(&target) {
        session
            .check_services(session.program.program(), slice::from_ref(&target), None)
            .map_err(|message| (ERR_EXECUTION, message))?;
        let init_err = with_attach_sandbox(session, attach_sandbox, |sess| {
            let report = sess.run_global_for_attach(&target, Some(Arc::clone(eval_interrupt)));
            match report.outcome {
                ProgramOutcome::Returned(val) => {
                    let _ = sess.heap.drop_value(val);
                    None
                }
                other => Some(sess.describe_failed_outcome(other)),
            }
        });
        if let Some(err_msg) = init_err {
            let resp = AttachShowValueResponse {
                found: true,
                value: None,
                scheme_b64: None,
                error: Some(err_msg),
            };
            return serde_json::to_value(resp).map_err(|e| (ERR_EXECUTION, e.to_string()));
        }
    }
    let scheme = session.binding_scheme(&target).cloned();
    let ctx = build_session_type_context(session, &req.module);
    let printable = session.extract_global_printable(&target, scheme.as_ref(), &ctx, &req.limits);
    let scheme_b64 = match &scheme {
        Some(ty) => Some(encode_cbor_b64(ty).map_err(|e| (ERR_EXECUTION, e))?),
        None => None,
    };
    let resp = AttachShowValueResponse {
        found: printable.is_some(),
        value: printable,
        scheme_b64,
        error: None,
    };
    serde_json::to_value(resp).map_err(|e| (ERR_EXECUTION, e.to_string()))
}

#[allow(clippy::too_many_lines)]
fn handle_eval(
    session: &mut VmSession,
    params: &Value,
    attach_sandbox: &SandboxConfig,
    eval_interrupt: &Arc<AtomicBool>,
) -> Result<Value, (i64, String)> {
    let req: AttachEvalRequest =
        serde_json::from_value(params.clone()).map_err(|e| (ERR_INVALID_PARAMS, e.to_string()))?;
    verify_hashes(&req.compiler_hash, &req.memory_ir_hash)?;
    let mut program: Program =
        decode_cbor_b64(&req.program_b64, "eval.program").map_err(|e| (ERR_INVALID_PARAMS, e))?;
    mark_client_files(&mut program);
    let known_set: BTreeSet<Name> = collect_known_globals(session).into_iter().collect();
    memory::validate_program_with_externals(&program, &known_set)
        .map_err(|e| (ERR_INVALID_PARAMS, format!("invalid attach memory IR: {e}")))?;
    if let Err(cap_err) = check_program_capabilities(&program, None, attach_sandbox.capabilities) {
        let outcome = match cap_err {
            SandboxError::CapabilityDenied {
                capability,
                binding,
                span,
            } => AttachEvalOutcomeWire::from_eval_outcome(EvalOutcome::CapabilityDenied {
                capability,
                binding,
                span,
                stdout: String::new(),
            }),
            other => AttachEvalOutcomeWire::Fault {
                message: other.to_string(),
                stdout: String::new(),
            },
        };
        let resp = AttachEvalResponse {
            outcome,
            known_globals: collect_known_globals(session),
        };
        return serde_json::to_value(resp).map_err(|e| (ERR_EXECUTION, e.to_string()));
    }
    prepare_client_bytecode(&program, &req.entry, &known_set)
        .map_err(|e| (ERR_INVALID_PARAMS, e))?;

    let phrase_iface: Option<Interface> = match &req.interface_b64 {
        Some(b64) => {
            Some(decode_cbor_b64(b64, "eval.interface").map_err(|e| (ERR_INVALID_PARAMS, e))?)
        }
        None => None,
    };

    let root_name = session.root_layer_name.clone();
    let outcome_wire = with_attach_sandbox(session, attach_sandbox, |sess| match &req.kind {
        AttachEvalKind::Expression {
            await_task,
            show_fn,
            value_type_b64,
        } => {
            let value_ty: Option<Type> = match value_type_b64 {
                Some(b64) => match decode_cbor_b64(b64, "eval.value_type") {
                    Ok(t) => Some(t),
                    Err(e) => {
                        return AttachEvalOutcomeWire::Fault {
                            message: e,
                            stdout: String::new(),
                        };
                    }
                },
                None => None,
            };
            let show_name = show_fn.as_deref().map(|f| Name::new(&req.module, f));
            let mut type_ifaces: Vec<Interface> = sess.modules.values().cloned().collect();
            type_ifaces.extend(sess.module_declarations.values().cloned());
            if let Some(iface) = &phrase_iface {
                type_ifaces.push(iface.clone());
            }
            let type_ctx = TypePrintContext::from_interfaces(&type_ifaces, &req.module);
            let res = sess.eval_phrase_printable(
                &program,
                &req.entry,
                show_name.as_ref(),
                value_ty.as_ref(),
                &type_ctx,
                &req.limits,
                root_name.as_ref(),
                *await_task,
                Some(Arc::clone(eval_interrupt)),
            );
            match res {
                PrintableEvalOutcome::Value { value, stdout } => {
                    if let Some(iface) = phrase_iface {
                        register_phrase_metadata(sess, iface);
                    }
                    AttachEvalOutcomeWire::Value { value, stdout }
                }
                PrintableEvalOutcome::Other(other) => {
                    AttachEvalOutcomeWire::from_eval_outcome(other)
                }
            }
        }
        AttachEvalKind::Declarations { entries } => {
            let out = sess.eval_declarations(
                &program,
                &req.module,
                entries,
                root_name.as_ref(),
                Some(eval_interrupt),
            );
            if matches!(out, EvalOutcome::Declaration { .. })
                && let Some(iface) = phrase_iface
            {
                register_phrase_metadata(sess, iface);
            }
            AttachEvalOutcomeWire::from_eval_outcome(out)
        }
        AttachEvalKind::LetBang {
            rhs_entry,
            val_entry,
            binders,
            await_task,
        } => {
            let binder_names: Vec<Name> = binders.iter().map(|(n, _)| n.clone()).collect();
            let out = sess.eval_let_bang(
                &program,
                &req.module,
                rhs_entry,
                val_entry,
                &binder_names,
                root_name.as_ref(),
                *await_task,
                Some(eval_interrupt),
            );
            match out {
                EvalOutcome::Declaration { stdout } => {
                    if let Some(iface) = phrase_iface.clone() {
                        register_phrase_metadata(sess, iface);
                    }
                    let type_ctx = build_session_type_context(sess, &req.module);
                    let mut bound = Vec::new();
                    for (bname, bty_opt) in binders {
                        let ty = bty_opt
                            .as_deref()
                            .and_then(|s| decode_cbor_b64::<Type>(s, "let_bang.ty").ok());
                        if let Some(pv) = sess.extract_global_printable(
                            bname,
                            ty.as_ref(),
                            &type_ctx,
                            &req.limits,
                        ) {
                            bound.push((bname.name.clone(), pv));
                        }
                    }
                    AttachEvalOutcomeWire::LetBang { bound, stdout }
                }
                other => AttachEvalOutcomeWire::from_eval_outcome(other),
            }
        }
    });

    let resp = AttachEvalResponse {
        outcome: outcome_wire,
        known_globals: collect_known_globals(session),
    };
    serde_json::to_value(resp).map_err(|e| (ERR_EXECUTION, e.to_string()))
}

fn handle_save_image(
    session: &VmSession,
    params: &Value,
    entry_module: Option<&str>,
) -> Result<Value, (i64, String)> {
    let req: AttachSaveImageRequest = serde_json::from_value(params.clone()).unwrap_or_default();
    let entry = req
        .entry_module
        .as_deref()
        .or(entry_module)
        .map(|module| Name::new(module, "main"))
        .filter(|name| session.has_global(name));
    let (image, skipped_globals) = session
        .save_image_lossy(entry)
        .map_err(|err| (ERR_EXECUTION, format!("failed to build VM image: {err}")))?;
    let bytes = image
        .encode()
        .map_err(|err| (ERR_EXECUTION, format!("failed to encode VM image: {err}")))?;
    let mut skipped_resources: Vec<AttachSkippedResource> = skipped_globals
        .into_iter()
        .map(|(name, kind)| AttachSkippedResource {
            name: format!("{}.{}", name.module, name.name),
            kind,
            reason: "global holds a live host resource and is not serialized".to_owned(),
        })
        .collect();
    if let Some(active_main) = &session.active_main {
        for (name, kind, reason) in active_main.active_host_resources() {
            skipped_resources.push(AttachSkippedResource { name, kind, reason });
        }
    }
    let resp = AttachSaveImageResponse {
        image_b64: encode_bytes_b64(&bytes),
        module_count: image.modules().len(),
        global_count: image.initialized_global_count(),
        entry: image.entry().cloned(),
        skipped_resources,
    };
    serde_json::to_value(resp).map_err(|e| (ERR_EXECUTION, e.to_string()))
}
