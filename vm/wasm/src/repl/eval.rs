//! Phrase, `let!`, `:handle`, `:provide`, and `:alloc` wasm-bindgen bridges on
//! [`super::ReplVmSession`], delegating VM execution to [`flick_vm::repl_host::ReplHost`].

use std::collections::BTreeMap;

use flick_core::ir::memory::Name;
use flick_core::repl::{PrintLimits, TypePrintContext};
use flick_vm::repl_host::{MeasureRequest, ReplHostStep, StartExpression, StartLetBang};
use flick_vm::session::{HandlerKind, PrintableEvalOutcome};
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

/// Browser-only `WireValue` type-masking metadata paired with the active phrase
/// managed inside [`flick_vm::repl_host::ReplHost`].
pub(super) enum ActiveWireMeta {
    Expression(Option<TypeDescriptorJson>),
    LetBang(BTreeMap<String, TypeDescriptorJson>),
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
            .host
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
                let show_entry = req.show_entry.map(NameJson::into_name);
                match self.host.start_expression(StartExpression {
                    program: &program,
                    entry: &entry,
                    show_entry,
                    value_type: None,
                    type_ctx: TypePrintContext::default(),
                    limits,
                    root: root.as_ref(),
                    await_task: req.await_task,
                }) {
                    Ok(()) => {
                        self.active_wire = Some(ActiveWireMeta::Expression(req.type_descriptor));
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
                let val_entry = plan.val_entry.into_name();
                let binders: Vec<Name> = plan
                    .binder_entries
                    .into_iter()
                    .map(NameJson::into_name)
                    .collect();
                let mut binder_types: BTreeMap<String, TypeDescriptorJson> = BTreeMap::new();
                let types = plan.binder_types.into_iter();
                binder_types.extend(types.map(|bt| (bt.name, bt.type_descriptor)));
                match self.host.start_let_bang(StartLetBang {
                    program: &program,
                    module: req.module,
                    rhs_entry: &rhs,
                    val_entry,
                    binders,
                    root: root.as_ref(),
                    await_task: req.await_task,
                    limits,
                }) {
                    Ok(()) => {
                        self.active_wire = Some(ActiveWireMeta::LetBang(binder_types));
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
        match self.host.step_phrase(u64::from(fuel)) {
            ReplHostStep::NoActivePhrase => {
                fault_step_json("no active REPL phrase evaluation; call start_phrase() first")
            }
            ReplHostStep::Yielded { fuel_used } => {
                json!({ "status": "yielded", "fuelUsed": fuel_used }).to_string()
            }
            ReplHostStep::Stopped(stop) => json!({
                "status": "stopped",
                "report": stop.report,
                "location": stop.location,
                "step": stop.step,
                "stdout": stop.stdout,
            })
            .to_string(),
            ReplHostStep::Value { value, stdout } => {
                let descriptor = match self.active_wire.take() {
                    Some(ActiveWireMeta::Expression(desc)) => desc,
                    _ => None,
                };
                let masked = apply_type_descriptor(value, descriptor.as_ref());
                json!({
                    "status": "completed",
                    "outcome": {
                        "kind": "value",
                        "wireValue": encode_wire_value(&masked),
                        "stdout": stdout,
                    },
                })
                .to_string()
            }
            ReplHostStep::LetBang { binders, stdout } => {
                let binder_types = match self.active_wire.take() {
                    Some(ActiveWireMeta::LetBang(types)) => types,
                    _ => BTreeMap::new(),
                };
                let encoded_binders: Vec<Value> = binders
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
            ReplHostStep::Outcome(outcome) => {
                self.active_wire = None;
                json!({
                    "status": "completed",
                    "outcome": encode_eval_outcome(&outcome),
                })
                .to_string()
            }
        }
    }

    /// Abandons the active cooperative phrase evaluation, unwinding open scopes
    /// and running LIFO finalizers cleanly while preserving the live heap.
    pub fn abandon(&mut self) -> String {
        self.active_wire = None;
        let outcome = self.host.abandon();
        encode_eval_outcome(&outcome).to_string()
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
        let outcome =
            self.host
                .install_handler(&program, &entry, root.as_ref(), kind, handled_effects, None);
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
            self.host
                .install_layer(&program, &entry, root.as_ref(), provided_services, None);
        encode_eval_outcome(&outcome).to_string()
    }

    /// Evaluates one ephemeral expression on Reference and measures exact
    /// allocations, frees, FBIP reuse, RC ops, peak live objects, and leaks
    /// without mutating committed session bindings or globals.
    pub fn measure_alloc(&mut self, cbor_b64: &str, request_json: &str) -> String {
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
        let report = match self.host.measure_alloc(
            &MeasureRequest {
                program: &program,
                entry: &entry,
                value_type: None,
                type_ctx: &TypePrintContext::default(),
                limits: &limits,
                root: root.as_ref(),
                await_task: req.await_task,
            },
            None,
        ) {
            Ok(report) => report,
            Err(err) => return start_fault_json(&err),
        };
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
