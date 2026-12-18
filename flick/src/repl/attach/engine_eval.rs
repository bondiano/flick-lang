//! Phrase lowering, remote safe-point evaluation, and direct global printing for [`super::AttachReplEngine`].

use std::slice;
use std::sync::atomic::AtomicBool;

use flick_core::ir::memory::{Exit, Instruction, Name as MemoryName, Operation, Program};
use flick_core::repl::{PrintableValue, lower_compilation_against_externals};
use flick_core::types::{Type, show_type};
use flick_vm::attach::{
    AttachEvalKind, AttachEvalOutcomeWire, AttachEvalRequest, AttachShowValueRequest,
    encode_cbor_b64, hash_to_hex, prepare_client_bytecode,
};
use flick_vm::image::{compiler_hash, memory_ir_hash};

use super::AttachReplEngine;
use crate::repl::engine::EngineResponse;
use crate::repl::output::{accelerate_list_range, format_repl_value, truncate_value_output};
use crate::repl::vm_engine_compare::VmPhrasePlan;

impl AttachReplEngine {
    pub(super) fn eval_attached_expression(
        &mut self,
        plan: VmPhrasePlan,
        interrupt: &AtomicBool,
    ) -> EngineResponse {
        let entry = MemoryName::new(&plan.module, "it");
        let show_entry = plan
            .show_fn
            .as_deref()
            .map(|name| MemoryName::new(&plan.module, name));
        let mut lower_entries = vec![entry.clone()];
        if let Some(show_name) = show_entry.as_ref() {
            lower_entries.push(show_name.clone());
        }
        let extra_decls = self.extra_declarations();
        let mut lowered = match lower_compilation_against_externals(
            &plan.compilation,
            &extra_decls,
            &lower_entries,
            &self.known_globals,
            true,
        ) {
            Ok(l) => l,
            Err(err) => {
                self.session.rollback_last();
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: format!("VM lowering failed: {err}"),
                };
            }
        };
        accelerate_list_range(&mut lowered.program);

        // Direct global inspection fast-path through `"showValue"`.
        if let Some(direct_resp) =
            self.try_show_direct_global(&lowered.program, &entry, &plan, interrupt)
        {
            return direct_resp;
        }

        let verified = match prepare_client_bytecode(&lowered.program, &entry, &self.known_globals)
        {
            Ok(v) => v,
            Err(err) => {
                self.session.rollback_last();
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: err,
                };
            }
        };
        let program_b64 = match encode_cbor_b64(&lowered.program) {
            Ok(s) => s,
            Err(err) => {
                self.session.rollback_last();
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: err,
                };
            }
        };
        let iface_b64 = encode_cbor_b64(&plan.phrase_iface).ok();
        let value_type_b64 = plan
            .display_ty
            .as_ref()
            .and_then(|ty| encode_cbor_b64(ty).ok());
        let req = AttachEvalRequest {
            compiler_hash: hash_to_hex(&compiler_hash()),
            memory_ir_hash: hash_to_hex(&memory_ir_hash()),
            module: plan.module.clone(),
            entry,
            program_b64,
            bytecode_verified: verified,
            interface_b64: iface_b64,
            kind: AttachEvalKind::Expression {
                await_task: plan.is_task,
                show_fn: plan.show_fn.clone(),
                value_type_b64,
            },
            limits: self.print_options.limits,
        };
        match self.client.eval(&req, interrupt) {
            Ok(resp) => {
                self.known_globals = resp.known_globals.into_iter().collect();
                self.finish_wire_outcome(resp.outcome, plan.display_ty.as_ref(), plan.err_type)
            }
            Err(err) => {
                self.session.rollback_last();
                EngineResponse::Error {
                    stdout: String::new(),
                    message: err,
                }
            }
        }
    }

    fn try_show_direct_global(
        &mut self,
        program: &Program,
        entry: &MemoryName,
        plan: &VmPhrasePlan,
        interrupt: &AtomicBool,
    ) -> Option<EngineResponse> {
        if plan.is_task || plan.show_fn.is_some() {
            return None;
        }
        let direct_global = extract_direct_global_read(program, entry)?;
        if !self.known_globals.contains(&direct_global) {
            return None;
        }
        let show_req = AttachShowValueRequest {
            module: direct_global.module,
            name: direct_global.name,
            limits: self.print_options.limits,
        };
        match self.client.show_value(&show_req, interrupt) {
            Ok(resp) if resp.found => {
                if let Some(err_msg) = resp.error {
                    self.session.rollback_last();
                    return Some(EngineResponse::Error {
                        stdout: String::new(),
                        message: err_msg,
                    });
                }
                let value = resp.value?;
                let rendered = format_repl_value(
                    &value,
                    plan.display_ty.as_ref(),
                    &self.print_options,
                    self.max_value_bytes,
                );
                self.last_printable = Some(value);
                Some(EngineResponse::Output {
                    stdout: String::new(),
                    result: Some(rendered),
                })
            }
            Ok(_) => None,
            Err(err) => {
                self.session.rollback_last();
                Some(EngineResponse::Error {
                    stdout: String::new(),
                    message: err,
                })
            }
        }
    }

    pub(super) fn eval_attached_declarations(
        &mut self,
        plan: VmPhrasePlan,
        interrupt: &AtomicBool,
    ) -> EngineResponse {
        if plan.decl_entries.is_empty() {
            return EngineResponse::Output {
                stdout: String::new(),
                result: None,
            };
        }
        let extra_decls = self.extra_declarations();
        let mut lowered = match lower_compilation_against_externals(
            &plan.compilation,
            &extra_decls,
            &plan.decl_entries,
            &self.known_globals,
            true,
        ) {
            Ok(l) => l,
            Err(err) => {
                self.session.rollback_last();
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: format!("VM lowering failed: {err}"),
                };
            }
        };
        accelerate_list_range(&mut lowered.program);
        let first_entry = plan.decl_entries[0].clone();
        let mut verified = true;
        for decl_entry in &plan.decl_entries {
            match prepare_client_bytecode(&lowered.program, decl_entry, &self.known_globals) {
                Ok(v) => verified &= v,
                Err(err) => {
                    self.session.rollback_last();
                    return EngineResponse::Error {
                        stdout: String::new(),
                        message: err,
                    };
                }
            }
        }
        let program_b64 = match encode_cbor_b64(&lowered.program) {
            Ok(s) => s,
            Err(err) => {
                self.session.rollback_last();
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: err,
                };
            }
        };
        let req = AttachEvalRequest {
            compiler_hash: hash_to_hex(&compiler_hash()),
            memory_ir_hash: hash_to_hex(&memory_ir_hash()),
            module: plan.module.clone(),
            entry: first_entry,
            program_b64,
            bytecode_verified: verified,
            interface_b64: encode_cbor_b64(&plan.phrase_iface).ok(),
            kind: AttachEvalKind::Declarations {
                entries: plan.decl_entries,
            },
            limits: self.print_options.limits,
        };
        match self.client.eval(&req, interrupt) {
            Ok(resp) => {
                self.known_globals = resp.known_globals.into_iter().collect();
                self.finish_wire_outcome(resp.outcome, None, None)
            }
            Err(err) => {
                self.session.rollback_last();
                EngineResponse::Error {
                    stdout: String::new(),
                    message: err,
                }
            }
        }
    }

    pub(super) fn eval_attached_let_bang(
        &mut self,
        plan: VmPhrasePlan,
        interrupt: &AtomicBool,
    ) -> EngineResponse {
        let Some(lb) = &plan.let_bang else {
            return EngineResponse::Output {
                stdout: String::new(),
                result: None,
            };
        };
        let rhs_entry = MemoryName::new(&plan.module, &lb.rhs_binding);
        let val_entry = MemoryName::new(&plan.module, &lb.val_binding);
        let mut lower_entries = vec![rhs_entry.clone(), val_entry.clone()];
        let mut binders = Vec::with_capacity(plan.let_bang_binders.len());
        for b in &plan.let_bang_binders {
            let bname = MemoryName::new(&plan.module, &b.name);
            lower_entries.push(bname.clone());
            binders.push((bname, b.ty.as_ref().and_then(|t| encode_cbor_b64(t).ok())));
        }
        let extra_decls = self.extra_declarations();
        let mut lowered = match lower_compilation_against_externals(
            &plan.compilation,
            &extra_decls,
            &lower_entries,
            &self.known_globals,
            true,
        ) {
            Ok(l) => l,
            Err(err) => {
                self.session.rollback_last();
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: format!("VM lowering failed: {err}"),
                };
            }
        };
        accelerate_list_range(&mut lowered.program);
        let verified =
            match prepare_client_bytecode(&lowered.program, &rhs_entry, &self.known_globals) {
                Ok(v) => v,
                Err(err) => {
                    self.session.rollback_last();
                    return EngineResponse::Error {
                        stdout: String::new(),
                        message: err,
                    };
                }
            };
        let program_b64 = match encode_cbor_b64(&lowered.program) {
            Ok(s) => s,
            Err(err) => {
                self.session.rollback_last();
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: err,
                };
            }
        };
        let req = AttachEvalRequest {
            compiler_hash: hash_to_hex(&compiler_hash()),
            memory_ir_hash: hash_to_hex(&memory_ir_hash()),
            module: plan.module.clone(),
            entry: rhs_entry.clone(),
            program_b64,
            bytecode_verified: verified,
            interface_b64: encode_cbor_b64(&plan.phrase_iface).ok(),
            kind: AttachEvalKind::LetBang {
                rhs_entry,
                val_entry,
                binders,
                await_task: plan.is_task,
            },
            limits: self.print_options.limits,
        };
        match self.client.eval(&req, interrupt) {
            Ok(resp) => {
                self.known_globals = resp.known_globals.into_iter().collect();
                match resp.outcome {
                    AttachEvalOutcomeWire::LetBang { bound, stdout } => {
                        self.format_let_bang_bindings(bound, &plan, stdout)
                    }
                    other => self.finish_wire_outcome(other, None, plan.err_type),
                }
            }
            Err(err) => {
                self.session.rollback_last();
                EngineResponse::Error {
                    stdout: String::new(),
                    message: err,
                }
            }
        }
    }

    fn format_let_bang_bindings(
        &self,
        bound: Vec<(String, PrintableValue)>,
        plan: &VmPhrasePlan,
        stdout: String,
    ) -> EngineResponse {
        let mut lines = Vec::new();
        for (bname, bval) in bound {
            let bty = plan
                .let_bang_binders
                .iter()
                .find(|b| b.name == bname)
                .and_then(|b| b.ty.as_ref());
            let formatted =
                format_repl_value(&bval, bty, &self.print_options, self.max_value_bytes);
            lines.push(format!("{bname} = {formatted}"));
        }
        EngineResponse::Output {
            stdout,
            result: (!lines.is_empty()).then(|| lines.join("\n")),
        }
    }

    fn finish_wire_outcome(
        &mut self,
        outcome: AttachEvalOutcomeWire,
        display_ty: Option<&Type>,
        err_ty: Option<Type>,
    ) -> EngineResponse {
        match outcome {
            AttachEvalOutcomeWire::Value { value, stdout } => {
                let rendered = format_repl_value(
                    &value,
                    display_ty,
                    &self.print_options,
                    self.max_value_bytes,
                );
                self.last_printable = Some(value);
                EngineResponse::Output {
                    stdout,
                    result: Some(rendered),
                }
            }
            AttachEvalOutcomeWire::Declaration { stdout }
            | AttachEvalOutcomeWire::LetBang { stdout, .. } => EngineResponse::Output {
                stdout,
                result: None,
            },
            AttachEvalOutcomeWire::TypedError { rendered, stdout } => {
                self.session.rollback_last();
                let rendered = truncate_value_output(
                    &rendered,
                    self.max_value_bytes,
                    self.print_options.color,
                );
                let message = match err_ty {
                    Some(ty) => format!("error: {rendered} : {}", show_type(&ty)),
                    None => format!("error: {rendered}"),
                };
                EngineResponse::TypedError { stdout, message }
            }
            AttachEvalOutcomeWire::UnhandledEffect { effect, op, stdout } => {
                let is_service = self.session.is_service(&effect);
                self.session.rollback_last();
                let hint = if is_service {
                    "provide a layer locally around the expression"
                } else {
                    "install a handler locally around the expression"
                };
                EngineResponse::UnhandledEffect {
                    stdout,
                    effect: format!("{effect}.{op}"),
                    hint: hint.to_owned(),
                }
            }
            AttachEvalOutcomeWire::Interrupted { stdout } => {
                self.session.rollback_last();
                EngineResponse::Interrupted { stdout }
            }
            AttachEvalOutcomeWire::CapabilityDenied {
                capability,
                binding,
                stdout,
            } => {
                self.session.rollback_last();
                EngineResponse::Error {
                    stdout,
                    message: format!("capability `{capability}` denied for `{binding}`"),
                }
            }
            AttachEvalOutcomeWire::LimitExceeded {
                kind,
                message,
                stdout,
            } => {
                self.session.rollback_last();
                EngineResponse::Error {
                    stdout,
                    message: format!("attach resource limit ({kind}) exceeded: {message}"),
                }
            }
            AttachEvalOutcomeWire::Fault { message, stdout } => {
                self.session.rollback_last();
                EngineResponse::Error { stdout, message }
            }
        }
    }
}

fn extract_direct_global_read(program: &Program, entry: &MemoryName) -> Option<MemoryName> {
    let global = program.globals.iter().find(|g| &g.name == entry)?;
    let func = program.functions.get(&global.initializer)?;
    if !func.params.is_empty() {
        return None;
    }
    let [
        Instruction::Let {
            binding,
            value: Operation::Global(target),
        },
    ] = slice::from_ref(&func.body).first()?.instructions.as_slice()
    else {
        return None;
    };
    match func.body.exit {
        Exit::Return(ret) if ret == *binding => Some(target.clone()),
        _ => None,
    }
}
