//! Read-only debugger snapshots of a suspended bytecode machine.

use flick_core::ir::memory::DebugInfo;
use flick_core::repl::{PrintOptions, PrintableValue, format_printable};

use flick_vm_core::Heap;
use flick_vm_core::debug::{
    DebugContinuation, DebugFrame, DebugHandler, DebugSnapshot, DebugValue, FrameNames, StopReason,
    next_span, preview,
};
use flick_vm_core::flat::cold::ColdObject;
use flick_vm_core::flat::{
    FlatHeap, MarshalOutState, OBJ_CLOSURE, OBJ_COLD, OBJ_FLAT_LIST, OBJ_LIST, OBJ_TAGGED, TagId,
    export_value, word0_kind, word1_aux_id,
};
use flick_vm_stdlib::format::view_value;

use super::disasm::collect_global_owners;
use super::disasm_instr::format_instr;
use super::machine::{End, Frame, RegVal};
use super::opcode::Instr;
use super::stepper::SuspendedEngine;

const MAX_FRAMES: usize = 256;
const MAX_REGISTERS: usize = 256;
const INSTRUCTION_CONTEXT: usize = 128;
const MAX_PREVIEW_CHARS: usize = 120;
const MAX_OUTPUT_CHARS: usize = 8192;

impl SuspendedEngine {
    pub fn debug_snapshot(
        &self,
        _heap: &Heap,
        debug: &DebugInfo,
        selected_frame: usize,
        limited_fuel: bool,
    ) -> DebugSnapshot {
        let heap = self.flat_heap.as_ref();
        let names = FrameNames { debug };
        let owners = collect_global_owners(&self.image);
        let stop = self.debug.as_deref().and_then(|run| run.stop().cloned());
        let raised = matches!(stop, Some(StopReason::Failure { .. }));
        let total = self.state.frames.len();
        let frames: Vec<_> = (self.state.frames.iter().rev().take(MAX_FRAMES))
            .enumerate()
            .map(|(depth, frame)| {
                let label = owners
                    .get(&frame.code)
                    .map(|name| format!("{}.{}", name.module, name.name));
                self.debug_frame(heap, &names, frame, label, depth > 0 || raised)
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
                    .filter(|(_, reg)| reg.is_occupied())
                    .map(|(slot, reg)| (slot, register_preview(heap, *reg)))
                    .take(MAX_REGISTERS)
                    .collect();
                (instructions, registers)
            });
        let continuations = self
            .state
            .continuations
            .values()
            .filter_map(|slot| {
                let frames = &slot.continuation.as_ref()?.frames.frames;
                // The suspended top frame is just past its `perform`.
                let operation = frames.last().and_then(|frame| {
                    let pc = frame.pc.checked_sub(1)?;
                    match self.image.functions[frame.code].instructions.get(pc)? {
                        Instr::Perform { op_id, .. }
                        | Instr::PerformScalar { op_id, .. }
                        | Instr::PerformUnitMemo { op_id, .. } => self.image.operations.get(*op_id),
                        _ => None,
                    }
                });
                Some(DebugContinuation {
                    operation: operation.map(|op| format!("{}.{}", op.effect, op.op)),
                    perform: slot.perform_span,
                    frames: frames.len(),
                })
            })
            .collect();
        DebugSnapshot {
            fiber: self.state.active_fiber,
            fuel: limited_fuel.then_some(self.state.fuel),
            frames,
            total_frames: total,
            selected_frame,
            instructions,
            registers,
            stdout: preview(&self.state.stdout, MAX_OUTPUT_CHARS),
            stderr: preview(&self.state.stderr, MAX_OUTPUT_CHARS),
            returned: (self.debug.as_deref()).and_then(|run| run.returned().map(str::to_owned)),
            stop,
            continuations,
        }
    }

    /// The view of one frame; `past` when it is past its next instruction,
    /// as a caller is past its call and a raising frame past the raise.
    fn debug_frame(
        &self,
        heap: &FlatHeap,
        names: &FrameNames<'_>,
        frame: &Frame,
        owner: Option<String>,
        past: bool,
    ) -> DebugFrame {
        let function = &self.image.functions[frame.code];
        // A copy that preparation made is told as the function it is of.
        let source = (self.image.spec_origins.get(&frame.code)).unwrap_or(&frame.code);
        let ir_code = self.image.ir_codes[*source];
        let (label, helper) = names.function(ir_code).unwrap_or_else(|| {
            let label = owner.unwrap_or_else(|| format!("f{}", frame.code));
            (label, function.debug.helper)
        });
        let at = if past {
            frame.pc.saturating_sub(1)
        } else {
            frame.pc
        };
        let locals = function
            .debug
            .slots
            .iter()
            .enumerate()
            .filter_map(|(order, &(slot, site))| {
                let reg = self
                    .state
                    .registers
                    .get(frame.base + slot)
                    .filter(|r| r.is_occupied())?;
                let (name, ty) = names.local(ir_code, site)?;
                Some((
                    order,
                    DebugValue {
                        name: name.to_owned(),
                        ty: ty.map(str::to_owned),
                        value: value_preview(heap, *reg),
                    },
                ))
            })
            .collect();
        let handlers = match &frame.end {
            End::Handle { activation, .. } => self
                .state
                .activations
                .get(activation)
                .map(|activation| DebugHandler {
                    operations: activation
                        .operations
                        .iter()
                        .filter_map(|op| self.image.operations.get(op.key))
                        .map(|op| format!("{}.{}", op.effect, op.op))
                        .collect(),
                })
                .into_iter()
                .collect(),
            _ => Vec::new(),
        };
        DebugFrame {
            function: label,
            next_pc: frame.pc,
            span: next_span(&function.spans, at),
            helper,
            locals: FrameNames::dedup(locals),
            handlers,
            result: names.result(ir_code),
        }
    }
}

/// A named value in full Flick syntax, shortened, unlike a raw register.
pub(super) fn value_preview(heap: &FlatHeap, reg: RegVal) -> String {
    if reg.is_uninit() {
        return "<empty>".to_owned();
    }
    match reg_view(heap, reg) {
        Some(view) => {
            let text = format_printable(&view, &PrintOptions::plain());
            preview(&text, MAX_PREVIEW_CHARS)
        }
        None => register_preview(heap, reg),
    }
}

/// The [`PrintableValue`] of an occupied register, `None` when it has none.
pub(super) fn reg_view(heap: &FlatHeap, reg: RegVal) -> Option<PrintableValue> {
    let mut cold = Heap::new();
    let mut out_st = MarshalOutState::default();
    let view = export_value(heap, &mut cold, reg, &mut out_st)
        .ok()
        .and_then(|value| {
            let view = view_value(&cold, &value);
            let _ = cold.drop_value(value);
            view.ok()
        });
    let _ = cold.finish();
    view
}

fn register_preview(heap: &FlatHeap, reg: RegVal) -> String {
    if reg.is_uninit() {
        return "<empty>".to_owned();
    }
    if let Some((code, _)) = reg.as_static_closure() {
        return format!("<closure f{code}>");
    }
    if let Some(raw_tag) = reg.as_nominal_tag_id() {
        return format!("{} (0 fields)", TagId::from_raw(raw_tag).as_str());
    }
    let Ok(ptr) = heap.check_ptr(reg) else {
        return "<scalar>".to_owned();
    };
    let w0 = heap.word0(ptr);
    let w1 = heap.word1(ptr);
    match word0_kind(w0) {
        // through `tagged_info`, which reads cold payloads such as C structs
        OBJ_TAGGED | OBJ_LIST | OBJ_FLAT_LIST => heap.tagged_info(reg).map_or_else(
            |_| "<heap value>".to_owned(),
            |(tag, _, n)| format!("{} ({n} fields)", tag.as_str()),
        ),
        OBJ_CLOSURE => format!("<closure {}>", word1_aux_id(w1)),
        OBJ_COLD => match heap.cold_get(word1_aux_id(w1)) {
            Some(ColdObject::Task { code, .. }) => format!("<task IR {code}>"),
            Some(ColdObject::String { text, .. }) => {
                format!("{:?}", preview(text, MAX_PREVIEW_CHARS))
            }
            Some(ColdObject::Bytes(bytes)) => format!("<{} bytes>", bytes.len()),
            Some(ColdObject::LargeAggregate {
                tag,
                ordinary_fields,
                ..
            }) => format!("{} ({} fields)", tag.as_str(), ordinary_fields),
            _ => "<heap value>".to_owned(),
        },
        _ => "<heap value>".to_owned(),
    }
}
