//! Deterministic SSA local register & block label writer for one LLVM function.

use std::fmt::Write as _;

use super::types::LlvmType;

/// Deterministic SSA local register & block label allocator for a single LLVM function.
pub struct FuncWriter {
    pub buf: String,
    next_reg: u32,
    next_lbl: u32,
    pub current_block: String,
    pub terminated: bool,
}

impl FuncWriter {
    #[must_use]
    pub fn new() -> Self {
        Self {
            buf: String::new(),
            next_reg: 0,
            next_lbl: 0,
            current_block: "entry".into(),
            terminated: false,
        }
    }

    pub fn fresh_reg(&mut self, prefix: &str) -> String {
        let n = self.next_reg;
        self.next_reg += 1;
        format!("%{prefix}.{n}")
    }

    pub fn fresh_label(&mut self, prefix: &str) -> String {
        let n = self.next_lbl;
        self.next_lbl += 1;
        format!("{prefix}.{n}")
    }

    pub fn start_block(&mut self, label: &str) {
        let _ = writeln!(self.buf, "{label}:");
        self.current_block.clear();
        self.current_block.push_str(label);
        self.terminated = false;
    }

    pub fn emit(&mut self, line: &str) {
        if !self.terminated {
            self.buf.push_str("  ");
            self.buf.push_str(line);
            self.buf.push('\n');
        }
    }

    /// Emits an `alloca` hoisted to the top of the `entry:` block so loops never
    /// grow the native or Wasm shadow stack per iteration at `-O0`.
    pub fn emit_alloca(&mut self, reg: &str, ty: &str) {
        let inst = format!("  {reg} = alloca {ty}\n");
        if let Some(pos) = self.buf.find("entry:\n") {
            self.buf.insert_str(pos + "entry:\n".len(), &inst);
        } else {
            self.emit(&format!("{reg} = alloca {ty}"));
        }
    }

    pub fn emit_term(&mut self, line: &str) {
        if !self.terminated {
            self.buf.push_str("  ");
            self.buf.push_str(line);
            self.buf.push('\n');
            self.terminated = true;
        }
    }

    pub fn emit_ret(&mut self, ty: LlvmType, val: &str) {
        self.emit_term(&format!("ret {} {val}", ty.ir_name()));
    }
}

impl Default for FuncWriter {
    fn default() -> Self {
        Self::new()
    }
}
