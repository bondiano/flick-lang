//! The browser REPL's debugger on the compiler's side: what a command names
//! in the session, the session's sources, and phrases checked at a stop.
//! `flick-vm-wasm` runs the commands.

use std::slice;

use flick_core::ir::memory::Name as MemoryName;
use flick_core::repl::debug_command::{BreakTarget, DebugCommand, parse};
use flick_core::types::{Type, show_type};
use serde_json::json;
use wasm_bindgen::prelude::*;

use super::ReplSession;
use super::compile::{lower_vm_payload, memory_name_json, type_descriptor_json};

/// What a function type returns, under its quantifiers and bounds.
fn result_type(ty: &Type) -> Option<&Type> {
    match ty {
        Type::Fun { result, .. } => Some(result),
        Type::Forall { body, .. } | Type::Bounded { ty: body, .. } => result_type(body),
        _ => None,
    }
}

#[wasm_bindgen]
impl ReplSession {
    /// Parses `input` as a debugger command for the VM and names the module
    /// of a function `:break` names: `null` when it is another command,
    /// `{ ok: true, input }` with the command the VM runs, or `{ ok: false,
    /// message }`.
    #[must_use]
    pub fn debug_command(&self, input: &str) -> String {
        let input = input.trim();
        let (cmd, rest) = input.split_once(char::is_whitespace).unwrap_or((input, ""));
        let Some(parsed) = parse(cmd, rest) else {
            return "null".to_owned();
        };
        let resolved = parsed.and_then(|command| match command {
            DebugCommand::Break(BreakTarget::Function(name)) if !name.contains('.') => {
                let module = (self.session.value_module(&name))
                    .ok_or_else(|| format!("no function `{name}` in scope"))?;
                Ok(format!(":break {module}.{name}"))
            }
            // The browser loads no files, so no line has code.
            DebugCommand::Break(BreakTarget::Line { file, .. }) => {
                Err(format!("no loaded module was read from `{file}`"))
            }
            _ => Ok(input.to_owned()),
        });
        match resolved {
            Ok(input) => json!({ "ok": true, "input": input }),
            Err(message) => json!({ "ok": false, "message": message }),
        }
        .to_string()
    }

    /// The session's source files for the VM's debugger, which steps by
    /// their lines and shows places in them: `[{ file, path, starts,
    /// input }]`, `input` being `{ file, runs }` for a phrase's module.
    #[must_use]
    pub fn debug_sources(&self) -> String {
        let files: Vec<_> = (self.session.debug_sources())
            .map(|source| {
                let input =
                    (source.input).map(|(file, runs)| json!({ "file": file, "runs": runs }));
                json!({
                    "file": source.file,
                    "path": source.path,
                    "starts": source.starts,
                    "input": input,
                })
            })
            .collect();
        json!(files).to_string()
    }

    /// Checks `source`, a phrase at a stop as a function of the stopped
    /// frame's values, without committing it, and lowers it for the VM:
    /// `{ ok: true, vm: { entry, memory_ir_cbor_b64 }, display_type,
    /// type_descriptor }` for what it returns, or `{ ok: false, message }`.
    pub fn compile_in_frame(&mut self, source: &str) -> String {
        let checked = match self.session.check_view(source, None) {
            Ok(checked) => checked,
            Err(diagnostics) => {
                // Their places are in the function the phrase became, not in the phrase.
                let lines: Vec<String> = (diagnostics.iter())
                    .map(|d| format!("{}: {}", d.code, d.message))
                    .collect();
                return json!({ "ok": false, "message": lines.join("\n") }).to_string();
            }
        };
        let entry = MemoryName::new(&checked.module, "it");
        let cbor = match lower_vm_payload(&checked.compilation, slice::from_ref(&entry)) {
            Ok((Some(cbor), _)) => cbor,
            Ok((None, _)) => {
                return json!({ "ok": false, "message": "nothing to run" }).to_string();
            }
            Err(err) => {
                let message = format!("VM lowering failed: {err}");
                return json!({ "ok": false, "message": message }).to_string();
            }
        };
        let ctx = (self.session).type_print_context(&checked.compilation, &checked.module);
        let result = checked.value_type.as_ref().and_then(result_type);
        json!({
            "ok": true,
            "vm": { "entry": memory_name_json(&entry), "memory_ir_cbor_b64": cbor },
            "display_type": result.map(show_type),
            "type_descriptor": result.map(|ty| type_descriptor_json(ty, None, &ctx)),
        })
        .to_string()
    }
}
