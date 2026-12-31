//! The browser REPL's debugger on the compiler's side: what a command names
//! in the session, the session's sources, and phrases checked at a stop.
//! `flick-vm-wasm` runs the commands.

use std::slice;

use flick_core::ir::memory::Name as MemoryName;
use flick_core::repl::debug_command::{BreakTarget, DebugCommand, parse};
use flick_core::types::{Type, show_type};
use serde::Serialize;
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
    /// of a function or a machine `:break` names: `null` when it is another command,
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
            DebugCommand::Break(BreakTarget::Machine { module, refused }) => {
                let module = self.session.resolve_module_name(&module);
                let refused = if refused { " refused" } else { "" };
                Ok(format!(":break machine {module}{refused}"))
            }
            // The browser loads no files, so no line has code.
            DebugCommand::Break(BreakTarget::Line { file, .. }) => {
                Err(format!("no loaded module was read from `{file}`"))
            }
            _ => Ok(input.to_owned()),
        });
        match resolved {
            Ok(input) => {
                let text = serde_json::to_string(&input).unwrap_or_default();
                format!(r#"{{"ok":true,"input":{text}}}"#)
            }
            Err(message) => fail_message(&message),
        }
    }

    /// The session's source files for the VM's debugger, which steps by
    /// their lines and shows places in them: `[{ file, path, starts,
    /// input }]`, `input` being `{ file, runs }` for a phrase's module.
    #[must_use]
    pub fn debug_sources(&self) -> String {
        #[derive(Serialize)]
        struct InputObj<'a> {
            file: u32,
            runs: &'a [(u32, u32, u32)],
        }
        #[derive(Serialize)]
        struct SourceObj<'a> {
            file: u32,
            path: &'a str,
            starts: &'a [u32],
            input: Option<InputObj<'a>>,
        }
        let files: Vec<SourceObj<'_>> = (self.session.debug_sources())
            .map(|source| SourceObj {
                file: source.file,
                path: source.path,
                starts: source.starts,
                input: source.input.map(|(file, runs)| InputObj { file, runs }),
            })
            .collect();
        serde_json::to_string(&files).unwrap_or_default()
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
                return fail_message(&lines.join("\n"));
            }
        };
        let entry = MemoryName::new(&checked.module, "it");
        let cbor = match lower_vm_payload(&checked.compilation, slice::from_ref(&entry)) {
            Ok((Some(cbor), _)) => cbor,
            Ok((None, _)) => return fail_message("nothing to run"),
            Err(err) => return fail_message(&format!("VM lowering failed: {err}")),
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

#[inline(never)]
pub(super) fn fail_message(message: &str) -> String {
    let text = serde_json::to_string(message).unwrap_or_default();
    format!(r#"{{"ok":false,"message":{text}}}"#)
}
