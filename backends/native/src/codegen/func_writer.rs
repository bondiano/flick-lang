//! Deterministic SSA local register & block label writer for one LLVM function.

use std::fmt::{self, Write as _};

use super::types::LlvmType;

/// Deterministic SSA local register & block label allocator for a single LLVM function.
pub struct FuncWriter {
    buf: String,
    allocas: String,
    next_reg: u32,
    next_lbl: u32,
    entry_pos: Option<usize>,
    pub current_block: String,
    pub terminated: bool,
    ip_ctr_slot: Option<String>,
}

impl FuncWriter {
    #[must_use]
    pub fn new() -> Self {
        Self {
            buf: String::new(),
            allocas: String::new(),
            next_reg: 0,
            next_lbl: 0,
            entry_pos: None,
            current_block: "entry".into(),
            terminated: false,
            ip_ctr_slot: None,
        }
    }

    pub fn fresh_reg(&mut self, prefix: &str) -> String {
        let n = self.next_reg;
        self.next_reg += 1;
        let mut s = String::with_capacity(prefix.len() + 12);
        s.push('%');
        s.push_str(prefix);
        s.push('.');
        push_u32(&mut s, n);
        s
    }

    pub fn fresh_label(&mut self, prefix: &str) -> String {
        let n = self.next_lbl;
        self.next_lbl += 1;
        let mut s = String::with_capacity(prefix.len() + 11);
        s.push_str(prefix);
        s.push('.');
        push_u32(&mut s, n);
        s
    }

    pub fn start_block(&mut self, label: &str) {
        self.buf.push_str(label);
        self.buf.push_str(":\n");
        if label == "entry" && self.entry_pos.is_none() {
            self.entry_pos = Some(self.buf.len());
        }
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

    pub fn emit_str3(&mut self, a: &str, b: &str, c: &str) {
        if !self.terminated {
            self.buf.push_str("  ");
            self.buf.push_str(a);
            self.buf.push_str(b);
            self.buf.push_str(c);
            self.buf.push('\n');
        }
    }

    /// Emits an `alloca` hoisted to the top of the `entry:` block so loops never
    /// grow the native or Wasm shadow stack per iteration at `-O0`.
    pub fn emit_alloca(&mut self, reg: &str, ty: &str) {
        self.allocas.push_str("  ");
        self.allocas.push_str(reg);
        self.allocas.push_str(" = alloca ");
        self.allocas.push_str(ty);
        self.allocas.push('\n');
    }

    /// Emits an explicitly aligned `alloca` hoisted to the top of the `entry:` block.
    pub fn emit_alloca_aligned(&mut self, reg: &str, ty: &str, align: u32) {
        let _ = writeln!(self.allocas, "  {reg} = alloca {ty}, align {align}");
    }

    /// Lazily allocates and zero-initializes the per-function cooperative
    /// interruption stride counter in the `entry:` block.
    pub fn get_or_init_ip_ctr(&mut self) -> String {
        if let Some(ref slot) = self.ip_ctr_slot {
            return slot.clone();
        }
        let reg = self.fresh_reg("ip.ctr");
        let _ = writeln!(self.allocas, "  {reg} = alloca i32, align 4");
        let _ = writeln!(self.allocas, "  store i32 0, ptr {reg}, align 4");
        self.ip_ctr_slot = Some(reg.clone());
        reg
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
        if !self.terminated {
            self.buf.push_str("  ret ");
            self.buf.push_str(&ty.ir_name());
            self.buf.push(' ');
            self.buf.push_str(val);
            self.buf.push('\n');
            self.terminated = true;
        }
    }

    /// Materializes the full function body with hoisted entry-block `alloca`s.
    #[must_use]
    pub fn body_string(&self) -> String {
        if self.allocas.is_empty() {
            return self.buf.clone();
        }
        let mut out = String::with_capacity(self.buf.len() + self.allocas.len());
        let _ = write!(out, "{self}");
        out
    }

    /// Consumes this writer and returns the full function body with hoisted `alloca`s.
    #[must_use]
    pub fn into_body(self) -> String {
        if self.allocas.is_empty() {
            return self.buf;
        }
        self.body_string()
    }
}

impl fmt::Display for FuncWriter {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.allocas.is_empty() {
            return f.write_str(&self.buf);
        }
        let pos = self
            .entry_pos
            .or_else(|| self.buf.find("entry:\n").map(|p| p + "entry:\n".len()));
        if let Some(pos) = pos {
            f.write_str(&self.buf[..pos])?;
            f.write_str(&self.allocas)?;
            f.write_str(&self.buf[pos..])
        } else {
            f.write_str(&self.allocas)?;
            f.write_str(&self.buf)
        }
    }
}

impl Default for FuncWriter {
    fn default() -> Self {
        Self::new()
    }
}

fn push_u32(out: &mut String, mut n: u32) {
    if n < 10 {
        out.push(char::from(b'0' + u8::try_from(n).unwrap_or(0)));
        return;
    }
    let mut digits = [0u8; 10];
    let mut i = 10;
    while n > 0 {
        i -= 1;
        digits[i] = b'0' + u8::try_from(n % 10).unwrap_or(0);
        n /= 10;
    }
    for &b in &digits[i..] {
        out.push(char::from(b));
    }
}
