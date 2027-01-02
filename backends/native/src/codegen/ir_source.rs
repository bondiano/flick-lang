//! Source span index, source-map entries, core-Wasm import descriptors, and symbol mangling.

use std::fmt::Write as _;
use std::rc::Rc;

use flick_ir::Span;

/// Maps source spans to `(file_index, 1-based line, 1-based column)` for DWARF metadata
/// and `sourcemap.json`.
#[derive(Debug, Clone)]
pub struct SourceIndex {
    files: Rc<[SourceFileLines]>,
}

impl Default for SourceIndex {
    fn default() -> Self {
        Self {
            files: Rc::from([]),
        }
    }
}

#[derive(Debug, Clone)]
struct SourceFileLines {
    path: String,
    line_starts: Vec<u32>,
}

fn index_file_lines(path: String, text: &str) -> SourceFileLines {
    let mut line_starts = vec![0u32];
    for (idx, b) in text.bytes().enumerate() {
        if b == b'\n'
            && let Ok(next) = u32::try_from(idx + 1)
        {
            line_starts.push(next);
        }
    }
    SourceFileLines { path, line_starts }
}

impl SourceIndex {
    /// Builds a line-start index from `(file_path, source_text)` pairs in `request.sources` order.
    #[must_use]
    pub fn new(sources: &[(String, String)]) -> Self {
        let files: Vec<SourceFileLines> = sources
            .iter()
            .map(|(path, text)| index_file_lines(path.clone(), text))
            .collect();
        Self {
            files: Rc::from(files),
        }
    }

    /// Streams `(file_path, source_text)` pairs one at a time without retaining
    /// all source file contents in memory simultaneously.
    #[must_use]
    pub fn from_iter_streaming<I>(iter: I) -> Self
    where
        I: IntoIterator<Item = (String, String)>,
    {
        let files: Vec<SourceFileLines> = iter
            .into_iter()
            .map(|(path, text)| index_file_lines(path, &text))
            .collect();
        Self {
            files: Rc::from(files),
        }
    }

    /// Resolves a byte offset span to `(file_index, 1-based line, 1-based column)`.
    #[must_use]
    pub fn locate(&self, span: Span) -> Option<(usize, u32, u32)> {
        let idx = usize::try_from(span.file.index()).ok()?;
        let file = self.files.get(idx)?;
        let pos = file
            .line_starts
            .partition_point(|&start| start <= span.start)
            .saturating_sub(1);
        let line = u32::try_from(pos + 1).ok()?;
        let col = span.start.saturating_sub(file.line_starts[pos]) + 1;
        Some((idx, line, col))
    }

    #[must_use]
    pub fn file_path(&self, index: usize) -> &str {
        self.files
            .get(index)
            .map_or("<unknown>", |f| f.path.as_str())
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.files.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.files.is_empty()
    }
}

/// Source-map entry emitted alongside the LLVM IR module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceMapEntry {
    pub symbol: String,
    pub file: String,
    pub line: u32,
    pub column: u32,
}

/// Core WebAssembly import declared by an LLVM IR function (`wasm-import-module` / `wasm-import-name`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WasmImportDecl {
    pub module: String,
    pub name: String,
    pub llvm_symbol: String,
    pub params: Vec<String>,
    pub ret: String,
}

/// Mangled LLVM-safe identifier for any Flick module/symbol name.
#[must_use]
pub fn mangle_symbol(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len() + 8);
    out.push_str("flick_fn_");
    for b in raw.bytes() {
        if b.is_ascii_alphanumeric() || b == b'_' {
            out.push(char::from(b));
        } else {
            let _ = write!(out, "_{b:02x}_");
        }
    }
    out
}
