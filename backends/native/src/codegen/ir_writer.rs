//! Deterministic LLVM IR builder with DWARF line tables and UTF-16 interning.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;

use flick_ir::Span;

use super::target::TargetProfile;
use super::types::LlvmType;

pub use super::func_writer::FuncWriter;
pub use super::ir_source::{SourceIndex, SourceMapEntry, WasmImportDecl, mangle_symbol};

/// Deterministic LLVM IR module assembler.
pub struct ModuleWriter {
    pub(super) profile: TargetProfile,
    emit_debug: bool,
    pub(super) globals: String,
    pub(super) decls: BTreeMap<String, String>,
    wasm_attrs: Vec<(u32, String)>,
    wasm_import_map: BTreeMap<(String, String), String>,
    pub wasm_imports: Vec<WasmImportDecl>,
    pub wit_bridge_imports: Vec<(String, String)>,
    funcs: String,
    utf16_pool: HashMap<String, String>,
    pub(super) utf8_pool: HashMap<Vec<u8>, String>,
    pub(super) emitted_helpers: HashSet<String>,
    pub(super) svc_box_cache: HashMap<String, String>,
    pub(super) unbox_cl_cache: HashMap<String, (u32, String, String)>,
    rt_slices: u32,
    debug_subprograms: Vec<DebugSubprogram>,
    debug_locs: Vec<DebugLoc>,
    next_extra_meta: u32,
    extra_meta: Vec<(u32, String)>,
    prof_nodes: Vec<String>,
    prof_map: HashMap<String, u32>,
    pub source_map: Vec<SourceMapEntry>,
    pub sources: SourceIndex,
    pub host_stack_records: Vec<super::storage_stack::HostStackRecord>,
}

struct DebugSubprogram {
    id: u32,
    name: String,
    file_idx: usize,
    line: u32,
}

struct DebugLoc {
    id: u32,
    line: u32,
    column: u32,
    scope_id: u32,
}

impl ModuleWriter {
    #[must_use]
    pub fn new(profile: TargetProfile, emit_debug: bool) -> Self {
        Self {
            profile,
            emit_debug,
            globals: String::new(),
            decls: BTreeMap::new(),
            wasm_attrs: Vec::new(),
            wasm_import_map: BTreeMap::new(),
            wasm_imports: Vec::new(),
            wit_bridge_imports: Vec::new(),
            funcs: String::new(),
            utf16_pool: HashMap::new(),
            utf8_pool: HashMap::new(),
            emitted_helpers: HashSet::new(),
            svc_box_cache: HashMap::new(),
            unbox_cl_cache: HashMap::new(),
            rt_slices: 0,
            debug_subprograms: Vec::new(),
            debug_locs: Vec::new(),
            next_extra_meta: 1_000_000,
            extra_meta: Vec::new(),
            prof_nodes: Vec::new(),
            prof_map: HashMap::new(),
            source_map: Vec::new(),
            sources: SourceIndex::default(),
            host_stack_records: Vec::new(),
        }
    }

    /// Formats `span` as `<file>:<line>` for runtime defect diagnostics.
    #[must_use]
    pub fn format_span_location(&self, span: Span) -> Option<String> {
        let (file_idx, line, _) = self.sources.locate(span)?;
        Some(format!("{}:{line}", self.sources.file_path(file_idx)))
    }

    /// Reserves a unique non-debug LLVM metadata ID (for `!llvm.loop`, `!alias.scope`, `!noalias`).
    pub fn reserve_meta_id(&mut self) -> u32 {
        let id = self.next_extra_meta;
        self.next_extra_meta += 1;
        id
    }

    /// Defines a previously reserved metadata node `!{id} = {body}`.
    pub fn define_meta(&mut self, id: u32, body: String) {
        self.extra_meta.push((id, body));
    }

    /// Allocates and defines a new metadata node, returning its ID.
    pub fn push_meta(&mut self, body: String) -> u32 {
        let id = self.reserve_meta_id();
        self.define_meta(id, body);
        id
    }

    /// Registers a deduplicated LLVM `!prof` `function_entry_count` metadata node.
    pub fn register_prof_entry_count(&mut self, count: u64) -> u32 {
        let node = format!("!{{!\"function_entry_count\", i64 {count}}}");
        self.intern_prof_node(node)
    }

    /// Registers a deduplicated LLVM `!prof` `branch_weights` metadata node.
    pub fn register_prof_branch_weights(&mut self, weights: &[u32]) -> u32 {
        let mut node = String::from("!{!\"branch_weights\"");
        for &w in weights {
            let _ = write!(node, ", i32 {w}");
        }
        node.push('}');
        self.intern_prof_node(node)
    }

    fn intern_prof_node(&mut self, node: String) -> u32 {
        if let Some(&existing) = self.prof_map.get(&node) {
            return existing;
        }
        let id = u32::try_from(self.prof_nodes.len()).unwrap_or(0);
        self.prof_nodes.push(node.clone());
        self.prof_map.insert(node, id);
        id
    }

    /// Appends a raw module-level global variable definition.
    pub fn push_global(&mut self, def: &str) {
        self.globals.push_str(def);
        if !def.ends_with('\n') {
            self.globals.push('\n');
        }
    }

    /// Registers a function attribute group exporting the symbol under `export_name`
    /// via LLVM's `"wasm-export-name"` attribute, returning its `#id`.
    pub fn register_wasm_export_attr(&mut self, export_name: &str) -> u32 {
        let idx = u32::try_from(self.wasm_attrs.len()).unwrap_or(0);
        let body = format!("\"wasm-export-name\"=\"{}\"", escape_meta(export_name));
        self.wasm_attrs.push((idx, body));
        idx
    }

    /// Declares an explicit raw core-Wasm function import with optional `void` return
    /// using LLVM's `"wasm-import-module"` and `"wasm-import-name"` attributes.
    pub fn declare_raw_wasm_import(
        &mut self,
        sym: &str,
        import_module: &str,
        import_name: &str,
        params: &[LlvmType],
        ret: Option<LlvmType>,
    ) {
        if self.decls.contains_key(sym) {
            return;
        }
        let idx = u32::try_from(self.wasm_attrs.len()).unwrap_or(0);
        let param_ir: Vec<String> = params.iter().map(|t| t.ir_name().into_owned()).collect();
        let ret_ir = ret.map_or_else(|| "void".to_owned(), |t| t.ir_name().into_owned());
        let sig = format!("declare {ret_ir} @{sym}({}) #{idx}", param_ir.join(", "));
        self.decls.insert(sym.to_owned(), sig);
        let attr_body = format!(
            "\"wasm-import-module\"=\"{}\" \"wasm-import-name\"=\"{}\"",
            escape_meta(import_module),
            escape_meta(import_name),
        );
        self.wasm_attrs.push((idx, attr_body));
        self.wasm_imports.push(WasmImportDecl {
            module: import_module.to_owned(),
            name: import_name.to_owned(),
            llvm_symbol: sym.to_owned(),
            params: param_ir,
            ret: ret_ir,
        });
    }

    /// Registers a core WebAssembly function import via LLVM `wasm-import-module`
    /// and `wasm-import-name` attributes, returning the LLVM symbol name.
    pub fn declare_wasm_import(
        &mut self,
        import_module: &str,
        import_name: &str,
        params: &[LlvmType],
        ret: LlvmType,
    ) -> String {
        let key = (import_module.to_owned(), import_name.to_owned());
        if let Some(sym) = self.wasm_import_map.get(&key) {
            return sym.clone();
        }
        let idx = u32::try_from(self.wasm_attrs.len()).unwrap_or(0);
        let sym = format!("__flick_wit_imp_{idx}");
        self.declare_raw_wasm_import(&sym, import_module, import_name, params, Some(ret));
        self.wasm_import_map.insert(key, sym.clone());
        sym
    }

    /// Returns `true` the first time runtime extern slice `bit` is requested for this module.
    pub(super) fn mark_rt_slice(&mut self, bit: u32) -> bool {
        if self.rt_slices & bit != 0 {
            return false;
        }
        self.rt_slices |= bit;
        true
    }

    /// Declares an external function once, keyed by its LLVM symbol name.
    pub fn declare_extern(&mut self, name: &str, signature: &str) {
        if !self.decls.contains_key(name) {
            self.decls.insert(name.to_owned(), signature.to_owned());
        }
    }

    /// Interns an immutable static `flick_utf16_t` object (`FLICK_FLAG_STATIC = 1`)
    /// so string literals incur zero heap allocations and zero RC writes.
    pub fn intern_static_utf16(&mut self, text: &str, header_bytes: u32) -> String {
        if let Some(existing) = self.utf16_pool.get(text) {
            return existing.clone();
        }
        let id = self.utf16_pool.len();
        let name = format!("@.str16.{id}");
        let mut elems = String::with_capacity(text.len() * 8 + 8);
        let mut len = 0usize;
        for u in text.encode_utf16() {
            if len > 0 {
                elems.push_str(", ");
            }
            let _ = write!(elems, "i16 {u}");
            len += 1;
        }
        if len > 0 {
            elems.push_str(", ");
        }
        elems.push_str("i16 0");
        let len_u32 = u32::try_from(len).unwrap_or(u32::MAX);
        let total_size = header_bytes
            .saturating_add(8)
            .saturating_add(len_u32.saturating_add(1).saturating_mul(2));
        let align = if self.profile.pointer_bits == 32 {
            4
        } else {
            8
        };
        let _ = writeln!(
            self.globals,
            "{name} = private unnamed_addr constant {{ %flick_header, i32, i32, [{} x i16] }} {{ %flick_header {{ i32 1, i16 2, i16 1, i32 {total_size}, i32 0, ptr null }}, i32 {len_u32}, i32 0, [{} x i16] [{elems}] }}, align {align}",
            len + 1,
            len + 1
        );
        self.utf16_pool.insert(text.to_owned(), name.clone());
        name
    }

    /// Interns an immutable UTF-16 code-unit array constant and returns `(global_name, len)`.
    pub fn intern_utf16(&mut self, text: &str) -> (String, usize) {
        if let Some(existing) = self.utf16_pool.get(text) {
            return (existing.clone(), text.encode_utf16().count());
        }
        let id = self.utf16_pool.len();
        let name = format!("@.str16.{id}");
        let mut elems = String::with_capacity(text.len() * 8 + 8);
        let mut len = 0usize;
        for u in text.encode_utf16() {
            if len > 0 {
                elems.push_str(", ");
            }
            let _ = write!(elems, "i16 {u}");
            len += 1;
        }
        if len > 0 {
            elems.push_str(", ");
        }
        elems.push_str("i16 0");
        let _ = writeln!(
            self.globals,
            "{name} = private unnamed_addr constant [{} x i16] [{elems}], align 2",
            len + 1
        );
        self.utf16_pool.insert(text.to_owned(), name.clone());
        (name, len)
    }

    /// Interns an immutable UTF-8 byte array constant and returns `(global_name, len)`.
    pub fn intern_utf8(&mut self, bytes: &[u8]) -> (String, usize) {
        let len = bytes.len();
        if let Some(existing) = self.utf8_pool.get(bytes) {
            return (existing.clone(), len);
        }
        let id = self.utf8_pool.len();
        let name = format!("@.str8.{id}");
        let mut escaped = String::with_capacity(len * 2);
        for &b in bytes {
            if b.is_ascii_graphic() && b != b'\\' && b != b'"' {
                escaped.push(char::from(b));
            } else {
                let _ = write!(escaped, "\\{b:02X}");
            }
        }
        let _ = writeln!(
            self.globals,
            "{name} = private unnamed_addr constant [{len} x i8] c\"{escaped}\", align 1"
        );
        self.utf8_pool.insert(bytes.to_vec(), name.clone());
        (name, len)
    }

    /// Registers a debug subprogram for `symbol` and records its source-map entry.
    pub fn register_subprogram(
        &mut self,
        symbol: &str,
        span: Span,
        sources: &SourceIndex,
    ) -> Option<u32> {
        let (file_idx, line, col) = sources.locate(span).unwrap_or((0, 1, 1));
        self.source_map.push(SourceMapEntry {
            symbol: symbol.to_owned(),
            file: sources.file_path(file_idx).to_owned(),
            line,
            column: col,
        });
        if !self.emit_debug {
            return None;
        }
        let id = u32::try_from(self.debug_subprograms.len()).unwrap_or(0);
        self.debug_subprograms.push(DebugSubprogram {
            id,
            name: symbol.to_owned(),
            file_idx,
            line,
        });
        Some(id)
    }

    /// Allocates a `!DILocation` node id attached to a subprogram.
    pub fn register_loc(&mut self, subprogram_id: u32, line: u32, column: u32) -> u32 {
        let id = u32::try_from(self.debug_locs.len()).unwrap_or(0);
        self.debug_locs.push(DebugLoc {
            id,
            line,
            column,
            scope_id: subprogram_id,
        });
        id
    }

    /// Appends a completed function definition block to the module.
    pub fn push_function(&mut self, body: &str) {
        self.funcs.push_str(body);
        if !body.ends_with('\n') {
            self.funcs.push('\n');
        }
        self.funcs.push('\n');
    }

    /// Emits the complete textual LLVM IR module with header, aggregate types,
    /// declarations, definitions, and optional DWARF debug metadata.
    #[must_use]
    pub fn finish(
        self,
        sources: &SourceIndex,
        emit_header_type: bool,
        emit_cps_type: bool,
        agg_type_defs: &str,
    ) -> String {
        let mut out = String::with_capacity(
            self.globals.len() + self.funcs.len() + agg_type_defs.len() + 2048,
        );
        let _ = writeln!(out, "; Generated by flick/native ({})", self.profile.triple);
        let _ = writeln!(out, "target datalayout = \"{}\"", self.profile.datalayout);
        let _ = writeln!(out, "target triple = \"{}\"\n", self.profile.triple);
        if emit_header_type || emit_cps_type {
            out.push_str("%flick_header = type { i32, i16, i16, i32, i32, ptr }\n");
        }
        if emit_cps_type {
            out.push_str("%flick_cps_res = type { i32, i32, i64, ptr }\n");
            out.push_str(
                "%flick_cps_frame = type { %flick_header, ptr, ptr, ptr, ptr, i64, i64, i64, i32, i32, i32, i32, i32, i32 }\n",
            );
        }
        if !agg_type_defs.is_empty() {
            out.push_str(agg_type_defs);
        }
        if emit_header_type || emit_cps_type || !agg_type_defs.is_empty() {
            out.push('\n');
        }
        if !self.globals.is_empty() {
            out.push_str(&self.globals);
            out.push('\n');
        }
        for sig in self.decls.values() {
            out.push_str(sig);
            out.push('\n');
        }
        if !self.decls.is_empty() {
            out.push('\n');
        }
        out.push_str(&self.funcs);
        for (idx, body) in &self.wasm_attrs {
            let _ = writeln!(out, "attributes #{idx} = {{ {body} }}");
        }
        if !self.wasm_attrs.is_empty() {
            out.push('\n');
        }
        if !self.prof_nodes.is_empty() {
            for (idx, node) in self.prof_nodes.iter().enumerate() {
                let _ = writeln!(out, "!{idx} = {node}");
            }
            if self.emit_debug && !self.debug_subprograms.is_empty() {
                out.push('\n');
            }
        }
        if self.emit_debug && !self.debug_subprograms.is_empty() {
            write_debug_metadata(
                &mut out,
                sources,
                &self.debug_subprograms,
                &self.debug_locs,
                self.prof_nodes.len(),
            );
        }
        for (id, body) in &self.extra_meta {
            let _ = writeln!(out, "!{id} = {body}");
        }
        out
    }
}

fn write_debug_metadata(
    out: &mut String,
    sources: &SourceIndex,
    subprograms: &[DebugSubprogram],
    locs: &[DebugLoc],
    base: usize,
) {
    let cu_id = base;
    let flag1 = base + 1;
    let flag2 = base + 2;
    let file_base = base + 3;
    let _ = writeln!(out, "!llvm.dbg.cu = !{{!{cu_id}}}");
    let _ = writeln!(out, "!llvm.module.flags = !{{!{flag1}, !{flag2}}}");
    let _ = writeln!(
        out,
        "!{cu_id} = distinct !DICompileUnit(language: DW_LANG_C99, file: !{file_base}, producer: \"flick/native\", isOptimized: false, runtimeVersion: 0, emissionKind: LineTablesOnly)"
    );
    let _ = writeln!(out, "!{flag1} = !{{i32 2, !\"Debug Info Version\", i32 3}}");
    let _ = writeln!(out, "!{flag2} = !{{i32 7, !\"Dwarf Version\", i32 4}}");
    let max_idx = sources.len().saturating_sub(1);
    let mut used_files = BTreeSet::new();
    for sp in subprograms {
        used_files.insert(sp.file_idx.min(max_idx));
    }
    if used_files.is_empty() {
        used_files.insert(0);
    }
    let mut file_nodes = BTreeMap::new();
    for (slot, file_idx) in used_files.into_iter().enumerate() {
        let node = file_base + slot;
        file_nodes.insert(file_idx, node);
        let path = escape_meta(sources.file_path(file_idx));
        let _ = writeln!(
            out,
            "!{node} = !DIFile(filename: \"{path}\", directory: \".\")"
        );
    }
    let type_node = file_base + file_nodes.len();
    let _ = writeln!(out, "!{type_node} = !DISubroutineType(types: !{{}})");
    let sp_base = type_node + 1;
    for sp in subprograms {
        let file_node = file_nodes[&sp.file_idx.min(max_idx)];
        let name = escape_meta(&sp.name);
        let _ = writeln!(
            out,
            "!{} = distinct !DISubprogram(name: \"{name}\", scope: !{file_node}, file: !{file_node}, line: {}, type: !{type_node}, spFlags: DISPFlagDefinition, unit: !{cu_id})",
            sp_base + sp.id as usize,
            sp.line
        );
    }
    let loc_base = sp_base + subprograms.len();
    for loc in locs {
        let _ = writeln!(
            out,
            "!{} = !DILocation(line: {}, column: {}, scope: !{})",
            loc_base + loc.id as usize,
            loc.line,
            loc.column,
            sp_base + loc.scope_id as usize
        );
    }
}

fn escape_meta(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
}
