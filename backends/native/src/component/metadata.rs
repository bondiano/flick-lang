//! Serialization of `exports.json` and `sourcemap.json` backend artifacts.

use std::fmt::Write as _;

use super::policy::BuildPolicy;
use crate::codegen::EmittedModule;
use crate::codegen::cgu::cgu_manifest_json;

pub(super) fn serialize_exports(
    emitted: &EmittedModule,
    policy: &BuildPolicy,
    wasm_async_callbacks: bool,
) -> Vec<u8> {
    let entries: Vec<serde_json::Value> = emitted
        .exports
        .iter()
        .map(|e| {
            serde_json::json!({
                "export_name": e.export_name,
                "module": e.flick_module,
                "name": e.flick_name,
                "llvm_symbol": e.llvm_symbol,
                "params": e.params,
                "ret": e.ret,
            })
        })
        .collect();
    let imports: Vec<serde_json::Value> = emitted
        .wasm_imports
        .iter()
        .map(|imp| {
            serde_json::json!({
                "module": imp.module,
                "name": imp.name,
                "llvm_symbol": imp.llvm_symbol,
                "params": imp.params,
                "ret": imp.ret,
            })
        })
        .collect();
    let host_stack_buffers: Vec<serde_json::Value> = emitted
        .host_stack_records
        .iter()
        .map(|r| {
            serde_json::json!({
                "function": r.fn_name,
                "elem_width": r.elem_width,
                "elem_ir": r.elem_ir,
                "align": r.align,
                "count": r.count,
                "payload_bytes": r.payload_bytes,
                "backing_reg": r.backing_reg,
            })
        })
        .collect();
    let doc = serde_json::json!({
        "triple": emitted.profile.triple,
        "platform": emitted.profile.platform,
        "datalayout": emitted.profile.datalayout,
        "simd_feature": emitted.profile.simd.as_str(),
        "has_main_entry": emitted.has_main_entry,
        "build_policy": policy.to_json(),
        "vm_profile": emitted.vm_profile_summary,
        "cgu_plan": cgu_manifest_json(emitted.cgu_mode, &emitted.cgus),
        "pipeline_fusion": emitted.fusion_report.to_json(),
        "host_stack_buffers": host_stack_buffers,
        "wasm_cabi": emitted.runtime_usage.has_wasm_cabi(),
        "wasm_async_callbacks": wasm_async_callbacks,
        "runtime_slices": {
            "rc": emitted.runtime_usage.has_rc(),
            "utf16": emitted.runtime_usage.has_utf16(),
            "array": emitted.runtime_usage.has_array(),
            "bytes": emitted.runtime_usage.has_bytes(),
            "collections": emitted.runtime_usage.has_collections(),
            "effects": emitted.runtime_usage.has_effects(),
            "arena": emitted.runtime_usage.has_arena(),
            "numeric": emitted.runtime_usage.has_numeric(),
            "posix": emitted.runtime_usage.has_posix(),
            "par_stream": emitted.runtime_usage.has_par_stream(),
            "wasm_cabi": emitted.runtime_usage.has_wasm_cabi(),
        },
        "imports": imports,
        "exports": entries,
    });
    serde_json::to_vec_pretty(&doc).unwrap_or_default()
}

pub(super) fn serialize_sourcemap(emitted: &EmittedModule) -> Vec<u8> {
    let mut out = String::with_capacity(emitted.source_map.len() * 96 + 32);
    out.push_str("{\n  \"mappings\": [");
    for (i, e) in emitted.source_map.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "\n    {{\n      \"column\": {},\n      \"file\": ",
            e.column
        );
        push_json_str(&mut out, &e.file);
        let _ = write!(out, ",\n      \"line\": {},\n      \"symbol\": ", e.line);
        push_json_str(&mut out, &e.symbol);
        out.push_str("\n    }");
    }
    if !emitted.source_map.is_empty() {
        out.push_str("\n  ");
    }
    out.push_str("]\n}");
    out.into_bytes()
}

fn push_json_str(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}
