//! Borrow-free views of a paused evaluation's frames, values and handlers.

use flick_core::ir::memory::{CodeId, DebugFunctionKind, DebugInfo, DebugSite, MemorySpan};

use super::{StopReason, show_type};

/// A value a frame binds to a source name.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DebugValue {
    pub name: String,
    /// The type as `IrType` displays it, `Prelude.Int`.
    pub ty: Option<String>,
    /// The value in Flick syntax, shortened when long.
    pub value: String,
}

impl DebugValue {
    /// `name = value : Type`, or without the type when it is unknown.
    #[must_use]
    pub fn describe(&self) -> String {
        match &self.ty {
            Some(ty) => format!("{} = {} : {}", self.name, self.value, show_type(ty)),
            None => format!("{} = {}", self.name, self.value),
        }
    }
}

/// An effect handler a frame runs under, with the operations it handles.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DebugHandler {
    pub operations: Vec<String>,
}

/// A continuation a `perform` captured, which a handler arm may resume.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DebugContinuation {
    /// The operation whose `perform` captured it, `Effect.op`.
    pub operation: Option<String>,
    /// Where that `perform` is.
    pub perform: Option<MemorySpan>,
    /// Its suspended frames.
    pub frames: usize,
}

/// A suspended call frame, from innermost to outermost in the call stack.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DebugFrame {
    /// The global the function belongs to, such as `Main.fact`.
    pub function: String,
    /// The next instruction, a bytecode `pc` on the Engine and a memory-IR
    /// instruction index of the current block on Reference.
    pub next_pc: usize,
    /// Where the frame is in the source.
    pub span: Option<MemorySpan>,
    /// A generated branch or match helper of `function`.
    pub helper: bool,
    pub locals: Vec<DebugValue>,
    /// The handler installed around this frame, if any.
    pub handlers: Vec<DebugHandler>,
    /// The type of what the function returns, as `IrType` displays it.
    pub result: Option<String>,
}

/// Borrow-free view of a selected frame in a paused evaluation.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct DebugSnapshot {
    pub fiber: usize,
    /// Remaining instruction budget, if the VM has a fuel limit.
    pub fuel: Option<u64>,
    pub frames: Vec<DebugFrame>,
    pub total_frames: usize,
    pub selected_frame: usize,
    /// Available bytecode around the selected frame's next instruction
    /// (the Engine only).
    pub instructions: Vec<(usize, String)>,
    pub registers: Vec<(usize, String)>,
    pub stdout: String,
    pub stderr: String,
    /// Why the evaluation is paused, when a debugger stop paused it.
    pub stop: Option<StopReason>,
    pub continuations: Vec<DebugContinuation>,
    /// After a step out, what the frame it left returned, in Flick syntax.
    pub returned: Option<String>,
}

/// Source names of frames, read from a program's [`DebugInfo`].
pub struct FrameNames<'a> {
    pub debug: &'a DebugInfo,
}

impl<'a> FrameNames<'a> {
    /// The type of what `code` returns.
    pub fn result(&self, code: CodeId) -> Option<String> {
        self.debug.functions.get(&code)?.result.clone()
    }

    /// The global a code belongs to and whether it is a helper.
    pub fn function(&self, code: CodeId) -> Option<(String, bool)> {
        self.debug.functions.get(&code).map(|function| {
            (
                format!("{}.{}", function.name.module, function.name.name),
                function.kind == DebugFunctionKind::Helper,
            )
        })
    }

    pub fn local(&self, code: CodeId, site: DebugSite) -> Option<(&'a str, Option<&'a str>)> {
        self.debug
            .locals
            .get(&(code, site))
            .map(|local| (local.name.as_str(), local.ty.as_deref()))
    }

    /// Keeps one value per name, the latest bound, sorted by name: a frame
    /// binds captures, parameters and helper arguments in no source order.
    pub fn dedup(values: Vec<(usize, DebugValue)>) -> Vec<DebugValue> {
        let mut values = values;
        for i in 1..values.len() {
            let mut j = i;
            while j > 0 && values[j - 1].0 > values[j].0 {
                values.swap(j - 1, j);
                j -= 1;
            }
        }
        let mut out: Vec<DebugValue> = Vec::with_capacity(values.len());
        for (_, value) in values {
            if let Some(same) = out.iter_mut().find(|known| known.name == value.name) {
                *same = value;
            } else {
                out.push(value);
            }
        }
        for i in 1..out.len() {
            let mut j = i;
            while j > 0 && out[j - 1].name > out[j].name {
                out.swap(j - 1, j);
                j -= 1;
            }
        }
        out
    }
}

/// `text` cut to `max_chars`, with an ellipsis when it was longer.
pub fn preview(text: &str, max_chars: usize) -> String {
    match text.char_indices().nth(max_chars) {
        Some((offset, _)) => format!("{}…", &text[..offset]),
        None => text.to_owned(),
    }
}
