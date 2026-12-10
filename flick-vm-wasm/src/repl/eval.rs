//! Phrase, `let!`, `:handle`, and `:provide` cooperative evaluation methods on
//! [`super::ReplVmSession`].

use std::collections::BTreeMap;

use flick_core::ir::memory::Name;
use flick_core::repl::{PrintLimits, TypePrintContext};
use flick_vm::debug::StepMode;
use flick_vm::session::{HandlerKind, PrintableEvalOutcome, ReplStepOutcome};
use serde_json::{Value, json};
use wasm_bindgen::prelude::*;

use crate::config::encode_eval_outcome;
use crate::wire::{
    NameJson, TypeDescriptorJson, apply_type_descriptor, decode_memory_program_b64,
    encode_wire_value,
};

use super::ReplVmSession;
use super::config::{
    HandlerStyleJson, StartPhraseRequest, fault_json, fault_step_json, parse_optional_name,
    start_fault_json,
};

pub(super) enum ActiveReplEval {
    Expression {
        show_fn: Option<Name>,
        type_descriptor: Option<TypeDescriptorJson>,
        limits: PrintLimits,
    },
    LetBang {
        module: String,
        val_entry: Name,
        binders: Vec<Name>,
        binder_types: BTreeMap<String, TypeDescriptorJson>,
        limits: PrintLimits,
    },
}

#[wasm_bindgen]
impl ReplVmSession {
    /// Evaluates a declaration phrase chunk (loading its memory IR and eagerly
    /// initializing its exported value globals).
    #[allow(clippy::needless_pass_by_value)]
    pub fn eval_declarations(
        &mut self,
        cbor_b64: &str,
        module: &str,
        entries_json: &str,
        root_json: Option<String>,
    ) -> String {
        let program = match decode_memory_program_b64(cbor_b64) {
            Ok(prog) => prog,
            Err(err) => return fault_json(&err),
        };
        let entries: Vec<Name> = match serde_json::from_str::<Vec<NameJson>>(entries_json) {
            Ok(list) => list.into_iter().map(NameJson::into_name).collect(),
            Err(err) => return fault_json(&format!("invalid entries JSON: {err}")),
        };
        let root = match parse_optional_name(root_json.as_deref()) {
            Ok(r) => r,
            Err(err) => return fault_json(&err),
        };
        let outcome = self
            .inner
            .eval_declarations(&program, module, &entries, root.as_ref(), None);
        encode_eval_outcome(&outcome).to_string()
    }

    /// Starts cooperative execution of an expression or `let!` phrase chunk.
    ///
    /// Returns JSON `{ "ok": true }` or `{ "ok": false, "outcome": ... }`.
    pub fn start_phrase(&mut self, cbor_b64: &str, request_json: &str) -> String {
        let req: StartPhraseRequest = match serde_json::from_str(request_json) {
            Ok(parsed) => parsed,
            Err(err) => return start_fault_json(&format!("invalid start_phrase JSON: {err}")),
        };
        let program = match decode_memory_program_b64(cbor_b64) {
            Ok(prog) => prog,
            Err(err) => return start_fault_json(&err),
        };
        let root = req.root.map(NameJson::into_name);
        let limits = req.limits.map_or_else(PrintLimits::default, Into::into);

        match req.kind.as_str() {
            "expression" => {
                let Some(entry) = req.entry.map(NameJson::into_name) else {
                    return start_fault_json("expression phrase missing `entry`");
                };
                let show_fn = req.show_entry.map(NameJson::into_name);
                match self.inner.start_eval_repl_phrase(
                    &program,
                    &entry,
                    show_fn.as_ref(),
                    root.as_ref(),
                    req.await_task,
                ) {
                    Ok(()) => {
                        if self.debugging() {
                            self.inner.debug_active_eval(StepMode::Continue);
                        }
                        self.active = Some(ActiveReplEval::Expression {
                            show_fn,
                            type_descriptor: req.type_descriptor,
                            limits,
                        });
                        json!({ "ok": true }).to_string()
                    }
                    Err(outcome) => json!({
                        "ok": false,
                        "outcome": encode_eval_outcome(&outcome),
                    })
                    .to_string(),
                }
            }
            "let_bang" => {
                let Some(plan) = req.let_bang else {
                    return start_fault_json("let_bang phrase missing `let_bang` metadata");
                };
                let rhs = plan.rhs_entry.into_name();
                let val = plan.val_entry.into_name();
                let binders: Vec<Name> = plan
                    .binder_entries
                    .into_iter()
                    .map(NameJson::into_name)
                    .collect();
                let binder_types: BTreeMap<String, TypeDescriptorJson> = plan
                    .binder_types
                    .into_iter()
                    .map(|bt| (bt.name, bt.type_descriptor))
                    .collect();
                match self.inner.start_eval_repl_let_bang(
                    &program,
                    &req.module,
                    &rhs,
                    &binders,
                    root.as_ref(),
                    req.await_task,
                ) {
                    Ok(()) => {
                        self.active = Some(ActiveReplEval::LetBang {
                            module: req.module,
                            val_entry: val,
                            binders,
                            binder_types,
                            limits,
                        });
                        json!({ "ok": true }).to_string()
                    }
                    Err(outcome) => json!({
                        "ok": false,
                        "outcome": encode_eval_outcome(&outcome),
                    })
                    .to_string(),
                }
            }
            other => start_fault_json(&format!(
                "unsupported phrase kind `{other}` (expected `expression` or `let_bang`)"
            )),
        }
    }

    /// Runs the active cooperative phrase evaluation for up to `fuel` VM steps.
    pub fn step_phrase(&mut self, fuel: u32) -> String {
        let Some(active) = self.active.take() else {
            return json!({
                "status": "faulted",
                "message": "no active REPL phrase evaluation; call start_phrase() first",
                "stdout": "",
            })
            .to_string();
        };
        match active {
            ActiveReplEval::Expression {
                show_fn,
                type_descriptor,
                limits,
            } => self.step_expression(u64::from(fuel), show_fn, type_descriptor, limits),
            ActiveReplEval::LetBang {
                module,
                val_entry,
                binders,
                binder_types,
                limits,
            } => self.step_let_bang(
                u64::from(fuel),
                module,
                val_entry,
                binders,
                binder_types,
                limits,
            ),
        }
    }

    /// Abandons the active cooperative phrase evaluation, unwinding open scopes
    /// and running LIFO finalizers cleanly while preserving the live heap.
    pub fn abandon(&mut self) -> String {
        self.active = None;
        let mut outcome = encode_eval_outcome(&self.inner.abandon());
        self.debugger.finish(&mut outcome);
        outcome.to_string()
    }

    /// Installs a session-wide `:handle` closure wrapping subsequent phrases.
    #[allow(clippy::needless_pass_by_value)]
    pub fn install_handler(
        &mut self,
        cbor_b64: &str,
        entry_json: &str,
        root_json: Option<String>,
        style_json: &str,
        handled_effects_json: &str,
    ) -> String {
        let program = match decode_memory_program_b64(cbor_b64) {
            Ok(prog) => prog,
            Err(err) => return fault_json(&err),
        };
        let entry = match serde_json::from_str::<NameJson>(entry_json) {
            Ok(n) => n.into_name(),
            Err(err) => return fault_json(&format!("invalid handler entry JSON: {err}")),
        };
        let root = match parse_optional_name(root_json.as_deref()) {
            Ok(r) => r,
            Err(err) => return fault_json(&err),
        };
        let style: HandlerStyleJson = match serde_json::from_str(style_json) {
            Ok(s) => s,
            Err(err) => return fault_json(&format!("invalid handler style JSON: {err}")),
        };
        let kind = match style.kind.as_str() {
            "thunk" => HandlerKind::Thunk {
                returns_task: style.returns_task,
            },
            "task" => HandlerKind::Task {
                returns_task: style.returns_task,
            },
            other => {
                return fault_json(&format!(
                    "unknown handler style `{other}` (expected `thunk` or `task`)"
                ));
            }
        };
        let handled_effects: Vec<String> = match serde_json::from_str(handled_effects_json) {
            Ok(list) => list,
            Err(err) => return fault_json(&format!("invalid handled_effects JSON: {err}")),
        };
        let outcome = self.inner.install_handler(
            &program,
            &entry,
            root.as_ref(),
            kind,
            handled_effects,
            None,
        );
        encode_eval_outcome(&outcome).to_string()
    }

    /// Installs a session-wide `:provide` layer on top of `Host.live`.
    #[allow(clippy::needless_pass_by_value)]
    pub fn install_layer(
        &mut self,
        cbor_b64: &str,
        entry_json: &str,
        root_json: Option<String>,
        provided_services_json: &str,
    ) -> String {
        let program = match decode_memory_program_b64(cbor_b64) {
            Ok(prog) => prog,
            Err(err) => return fault_json(&err),
        };
        let entry = match serde_json::from_str::<NameJson>(entry_json) {
            Ok(n) => n.into_name(),
            Err(err) => return fault_json(&format!("invalid layer entry JSON: {err}")),
        };
        let root = match parse_optional_name(root_json.as_deref()) {
            Ok(r) => r,
            Err(err) => return fault_json(&err),
        };
        let provided_services: Vec<String> = match serde_json::from_str(provided_services_json) {
            Ok(list) => list,
            Err(err) => return fault_json(&format!("invalid provided_services JSON: {err}")),
        };
        let outcome =
            self.inner
                .install_layer(&program, &entry, root.as_ref(), provided_services, None);
        encode_eval_outcome(&outcome).to_string()
    }

    /// Evaluates one ephemeral expression on Reference and measures exact
    /// allocations, frees, FBIP reuse, RC ops, peak live objects, and leaks
    /// without mutating committed session bindings or globals.
    pub fn measure_alloc(&mut self, cbor_b64: &str, request_json: &str) -> String {
        if self.active.is_some() {
            return start_fault_json(
                "cannot measure while another REPL phrase evaluation is active",
            );
        }
        let req: StartPhraseRequest = match serde_json::from_str(request_json) {
            Ok(parsed) => parsed,
            Err(err) => return start_fault_json(&format!("invalid measure_alloc JSON: {err}")),
        };
        let Some(entry) = req.entry.map(NameJson::into_name) else {
            return start_fault_json("measure_alloc request missing `entry`");
        };
        let program = match decode_memory_program_b64(cbor_b64) {
            Ok(prog) => prog,
            Err(err) => return start_fault_json(&err),
        };
        let root = req.root.map(NameJson::into_name);
        let limits = req.limits.map_or_else(PrintLimits::default, Into::into);
        let report = self.inner.measure_alloc(
            &program,
            &entry,
            None,
            &TypePrintContext::default(),
            &limits,
            root.as_ref(),
            req.await_task,
            None,
        );
        let stats = &report.stats;
        let stats_json = json!({
            "allocations": stats.allocations,
            "frees": stats.frees,
            "reuses": stats.reuses,
            "reuse_fallbacks": stats.reuse_fallbacks,
            "dups": stats.dups,
            "drops": stats.drops,
            "peak_live_objects": stats.peak_live_objects,
            "leaked_objects": stats.leaked_objects,
        });
        match report.outcome {
            PrintableEvalOutcome::Value { value, stdout } => {
                let masked = apply_type_descriptor(value, req.type_descriptor.as_ref());
                json!({
                    "outcome": {
                        "kind": "value",
                        "wireValue": encode_wire_value(&masked),
                        "stdout": stdout,
                    },
                    "stats": stats_json,
                    "leak_check_error": report.leak_check_error,
                })
                .to_string()
            }
            PrintableEvalOutcome::Other(other) => json!({
                "outcome": encode_eval_outcome(&other),
                "stats": stats_json,
                "leak_check_error": report.leak_check_error,
            })
            .to_string(),
        }
    }
}

impl ReplVmSession {
    fn step_expression(
        &mut self,
        fuel: u64,
        show_fn: Option<Name>,
        type_descriptor: Option<TypeDescriptorJson>,
        limits: PrintLimits,
    ) -> String {
        match self.inner.step_repl_phrase(fuel, show_fn.as_ref(), &limits) {
            ReplStepOutcome::Yielded { fuel_used } => {
                self.active = Some(ActiveReplEval::Expression {
                    show_fn,
                    type_descriptor,
                    limits,
                });
                let stop = self.inner.active_stop().cloned();
                let snapshot = stop
                    .as_ref()
                    .and_then(|_| self.inner.active_debug_snapshot(0));
                match (stop, snapshot) {
                    (Some(stop), Some(snapshot)) => {
                        let stdout = self.inner.active_stdout().unwrap_or_default();
                        self.debugger.stop(&stop, &snapshot, stdout).to_string()
                    }
                    _ => json!({ "status": "yielded", "fuelUsed": fuel_used }).to_string(),
                }
            }
            ReplStepOutcome::Value { value, stdout } => {
                let masked = apply_type_descriptor(value, type_descriptor.as_ref());
                let mut outcome = json!({
                    "kind": "value",
                    "wireValue": encode_wire_value(&masked),
                    "stdout": stdout,
                });
                self.debugger.finish(&mut outcome);
                json!({ "status": "completed", "outcome": outcome }).to_string()
            }
            ReplStepOutcome::LetBang { .. } => {
                fault_step_json("unexpected let_bang outcome for expression phrase")
            }
            ReplStepOutcome::Other(outcome) => {
                let mut outcome = encode_eval_outcome(&outcome);
                self.debugger.finish(&mut outcome);
                json!({ "status": "completed", "outcome": outcome }).to_string()
            }
        }
    }

    fn step_let_bang(
        &mut self,
        fuel: u64,
        module: String,
        val_entry: Name,
        binders: Vec<Name>,
        binder_types: BTreeMap<String, TypeDescriptorJson>,
        limits: PrintLimits,
    ) -> String {
        match self
            .inner
            .step_repl_let_bang(fuel, &module, &val_entry, &binders, &limits)
        {
            ReplStepOutcome::Yielded { fuel_used } => {
                self.active = Some(ActiveReplEval::LetBang {
                    module,
                    val_entry,
                    binders,
                    binder_types,
                    limits,
                });
                json!({ "status": "yielded", "fuelUsed": fuel_used }).to_string()
            }
            ReplStepOutcome::LetBang {
                binders: extracted,
                stdout,
            } => {
                let encoded_binders: Vec<Value> = extracted
                    .into_iter()
                    .map(|(name, value)| {
                        let masked = apply_type_descriptor(value, binder_types.get(&name));
                        json!({
                            "name": name,
                            "wireValue": encode_wire_value(&masked),
                        })
                    })
                    .collect();
                json!({
                    "status": "completed",
                    "outcome": {
                        "kind": "letBang",
                        "binders": encoded_binders,
                        "stdout": stdout,
                    },
                })
                .to_string()
            }
            ReplStepOutcome::Value { .. } => {
                fault_step_json("unexpected value outcome for let_bang phrase")
            }
            ReplStepOutcome::Other(outcome) => json!({
                "status": "completed",
                "outcome": encode_eval_outcome(&outcome),
            })
            .to_string(),
        }
    }
}
