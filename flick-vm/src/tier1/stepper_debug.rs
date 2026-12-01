//! Read-only debugger snapshots of a suspended bytecode machine.

use flick_core::ir::memory::MemorySpan;

use crate::session::render_value;
use crate::tier0::{Data, Heap, Value};

use super::disasm::collect_global_owners;
use super::disasm_instr::format_instr;
use super::machine::RegVal;
use super::stepper::SuspendedTier1;

const MAX_FRAMES: usize = 256;
const MAX_REGISTERS: usize = 256;
const INSTRUCTION_CONTEXT: usize = 128;
const MAX_PREVIEW_CHARS: usize = 120;
const MAX_OUTPUT_CHARS: usize = 8192;

/// A suspended call frame, from innermost to outermost in the call stack.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DebugFrame {
    pub function: String,
    pub next_pc: usize,
    pub span: Option<MemorySpan>,
}

/// Borrow-free view of a selected frame in a paused tier-1 evaluation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DebugSnapshot {
    pub fiber: usize,
    /// Remaining instruction budget, if the VM has a fuel limit.
    pub fuel: Option<u64>,
    pub frames: Vec<DebugFrame>,
    pub total_frames: usize,
    pub selected_frame: usize,
    /// Available bytecode around the selected frame's next instruction.
    pub instructions: Vec<(usize, String)>,
    pub registers: Vec<(usize, String)>,
    pub stdout: String,
    pub stderr: String,
}

impl SuspendedTier1 {
    pub(crate) fn debug_snapshot(
        &self,
        heap: &Heap,
        selected_frame: usize,
        limited_fuel: bool,
    ) -> DebugSnapshot {
        let owners = collect_global_owners(&self.image);
        let frames: Vec<_> = self
            .state
            .frames
            .iter()
            .rev()
            .take(MAX_FRAMES)
            .map(|frame| DebugFrame {
                function: owners.get(&frame.code).map_or_else(
                    || format!("f{}", frame.code),
                    |name| format!("{}.{}", name.module, name.name),
                ),
                next_pc: frame.pc,
                span: self.image.span(frame.code, frame.pc),
            })
            .collect();
        let selected_frame = selected_frame.min(frames.len().saturating_sub(1));
        let (instructions, registers) = self
            .state
            .frames
            .iter()
            .rev()
            .nth(selected_frame)
            .map_or_default(|frame| {
                let function = &self.image.functions[frame.code];
                let start_pc = frame.pc.saturating_sub(INSTRUCTION_CONTEXT);
                let instructions = function
                    .instructions
                    .iter()
                    .enumerate()
                    .skip(start_pc)
                    .take(INSTRUCTION_CONTEXT * 2 + 1)
                    .map(|(pc, instr)| {
                        let decoded = format_instr(&self.image, instr, &[]);
                        (pc, preview(&decoded, MAX_PREVIEW_CHARS))
                    })
                    .collect();
                let registers = self.state.registers[frame.base..frame.base + function.slots]
                    .iter()
                    .enumerate()
                    .filter_map(|(slot, reg)| Some((slot, register_preview(heap, reg.as_ref()?))))
                    .take(MAX_REGISTERS)
                    .collect();
                (instructions, registers)
            });
        DebugSnapshot {
            fiber: self.state.active_fiber,
            fuel: limited_fuel.then_some(self.state.fuel),
            frames,
            total_frames: self.state.frames.len(),
            selected_frame,
            instructions,
            registers,
            stdout: preview(&self.state.stdout, MAX_OUTPUT_CHARS),
            stderr: preview(&self.state.stderr, MAX_OUTPUT_CHARS),
        }
    }
}

fn register_preview(heap: &Heap, reg: &RegVal) -> String {
    match reg {
        RegVal::StaticClosure(code) => format!("<closure f{code}>"),
        RegVal::Value(Value::Object(token)) => {
            let Ok(object) = heap.object(token.id) else {
                return "<unavailable>".to_owned();
            };
            match &object.data {
                Data::String(text) => format!("{:?}", preview(text, MAX_PREVIEW_CHARS)),
                Data::Tagged {
                    tag,
                    ordinary_fields,
                    ..
                } => format!("{tag} ({ordinary_fields} fields)"),
                Data::Closure { code, .. } => format!("<closure IR {code}>"),
                Data::Task { code, .. } => format!("<task IR {code}>"),
                Data::Bytes(bytes) => format!("<{} bytes>", bytes.len()),
                _ => "<heap value>".to_owned(),
            }
        }
        RegVal::Value(Value::Aggregate {
            tag,
            ordinary_fields,
            ..
        }) => {
            format!("{tag} ({ordinary_fields} fields)")
        }
        RegVal::Value(value) => {
            render_value(heap, value).unwrap_or_else(|_| "<unavailable>".to_owned())
        }
    }
}

fn preview(text: &str, max_chars: usize) -> String {
    match text.char_indices().nth(max_chars) {
        Some((offset, _)) => format!("{}…", &text[..offset]),
        None => text.to_owned(),
    }
}
