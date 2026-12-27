//! IR program construction, shared `.d.ts` projection, declared input hashing,
//! and base64 wire helpers for browser component builds.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

use flick_backend::{HostExport, InlineForeign, Input, InputKind, Span as BackendSpan, Symbol};
use flick_core::build::{self, Artifact as FrontendArtifact, Settings};
use flick_core::codegen;
use flick_core::codegen::ts::Typing;
use flick_core::diagnostics::Diagnostic;
use flick_core::iface::Interface;
use flick_core::ir;
use flick_core::project::Compilation;
use flick_core::sort::filled;
use flick_core::source::{FileId, SourceMap};
use flick_core::types;
use flick_ir::{Expr, ExprKind, ItemKind, Module, Program};

pub(super) fn build_program(
    sources: &mut SourceMap,
    compilation: &Compilation,
    builtin_names: &[&str],
) -> (Program, Vec<FileId>, Vec<&'static str>) {
    let files = RefCell::new(Vec::new());
    let mut pending = Vec::new();
    let mut modules: Vec<_> = compilation
        .modules
        .iter()
        .map(|m| {
            collect_module_refs(&m.ir, &mut pending);
            let mut module = (*m.ir).clone();
            if module.package.is_none() {
                module.package.clone_from(&m.package);
            }
            module
        })
        .collect();
    let mut needed = vec![false; builtin_names.len()];
    while let Some(name) = pending.pop() {
        if compilation.modules.iter().any(|m| m.name == name) {
            continue;
        }
        let Some(idx) = builtin_names.iter().position(|&n| n == name) else {
            continue;
        };
        if needed[idx] {
            continue;
        }
        needed[idx] = true;
        if let Some(builtin) = build::builtin_module_at(idx, true) {
            collect_module_refs(&builtin.module, &mut pending);
        }
    }
    let mut reachable_names = Vec::new();
    for (idx, &used) in needed.iter().enumerate() {
        if !used {
            continue;
        }
        let Some(builtin) = build::builtin_module_at(idx, true) else {
            continue;
        };
        let existing = sources
            .files()
            .position(|f| f.path == builtin.source.name && f.text == builtin.source.text);
        let file = existing.map_or_else(
            || sources.add(&builtin.source.name, &builtin.source.text),
            |i| FileId::new(u32::try_from(i).expect("source count fits u32")),
        );
        let mut module = builtin.module.clone();
        module.each_span_mut(&mut |s| s.file = file);
        reachable_names.push(types::builtin_sources()[idx].0);
        modules.push(module);
    }
    let own: Vec<&str> = compilation
        .modules
        .iter()
        .map(|m| m.name.as_str())
        .collect();
    let program = Program::new(
        &format!("flick {}", flick_core::VERSION),
        modules,
        ir::lang_items_of(&own),
        &|file| {
            files.borrow_mut().push(file);
            sources.get(file).path.clone()
        },
    );
    (program, files.into_inner(), reachable_names)
}

fn push_dict_refs(dict: &flick_ir::Dict, out: &mut Vec<String>) {
    dict.each_global(&mut |_, m, _| out.push(m.to_owned()));
}

fn collect_module_refs(module: &Module, out: &mut Vec<String>) {
    for reexport in &module.exports.reexports {
        out.push(reexport.module.clone());
    }
    for item in &module.items {
        item.each_body(&mut |expr| collect_expr_refs(expr, out));
        if let ItemKind::Instance { info, .. } = &item.kind {
            out.push(info.class.0.clone());
            for (_, dict) in &info.supers {
                push_dict_refs(dict, out);
            }
            for (_, _, dicts) in &info.defaults {
                for dict in dicts {
                    push_dict_refs(dict, out);
                }
            }
            if let Some((dicts, ctors)) = &info.derived {
                for dict in dicts {
                    push_dict_refs(dict, out);
                }
                for ctor in ctors.iter().flatten() {
                    out.push(ctor.module.clone());
                }
            }
            if let Some(generic) = &info.generic {
                for (ctor, _) in &generic.cases {
                    out.push(ctor.module.clone());
                }
                for ctor in [&generic.inl, &generic.inr, &generic.con, &generic.field] {
                    out.push(ctor.module.clone());
                }
            }
        }
    }
}

fn collect_expr_refs(expr: &Expr, out: &mut Vec<String>) {
    match &expr.kind {
        ExprKind::Global { module, .. } => out.push(module.clone()),
        ExprKind::Method { dict, .. } => push_dict_refs(dict, out),
        ExprKind::Dicts(_, dicts) => {
            for dict in dicts {
                push_dict_refs(dict, out);
            }
        }
        ExprKind::Con(ctor) => out.push(ctor.module.clone()),
        ExprKind::Perform { effect, .. } | ExprKind::ServiceTag(effect) => {
            if let Some((module, _)) = effect.rsplit_once('.') {
                out.push(module.to_owned());
            }
        }
        ExprKind::Handle(handler) => {
            for handled in &handler.effects {
                if let Some((module, _)) = handled.effect.rsplit_once('.') {
                    out.push(module.to_owned());
                }
            }
        }
        _ => {}
    }
    expr.each_child(&mut |child| collect_expr_refs(child, out));
}

pub(super) fn collect_inline_foreign(program: &Program) -> Vec<InlineForeign> {
    let mut out = Vec::new();
    for module in &program.modules {
        for preamble in &module.preambles {
            out.push(InlineForeign {
                module: module.name.clone(),
                name: None,
                code: preamble.code.clone(),
                span: BackendSpan {
                    file: preamble.span.file.index(),
                    start: preamble.span.start,
                    end: preamble.span.end,
                },
            });
        }
        for item in &module.items {
            if let flick_ir::ItemKind::Foreign(foreign) = &item.kind
                && let flick_ir::Binding::Inline(inline) = &foreign.binding
            {
                out.push(InlineForeign {
                    module: module.name.clone(),
                    name: Some(foreign.name.clone()),
                    code: inline.code.clone(),
                    span: BackendSpan {
                        file: inline.span.file.index(),
                        start: inline.span.start,
                        end: inline.span.end,
                    },
                });
            }
        }
    }
    out
}

pub(super) fn collect_own_host_exports(
    program: &Program,
    compilation: &Compilation,
) -> Vec<HostExport> {
    let own: BTreeSet<&str> = filled(
        (compilation.modules.iter())
            .filter(|m| m.package.is_none())
            .map(|m| m.name.as_str()),
    );
    let mut out = Vec::new();
    for module in &program.modules {
        if !own.contains(module.name.as_str()) {
            continue;
        }
        for export in &module.exports.host {
            out.push(HostExport {
                name: export.export_name.clone(),
                symbol: Symbol {
                    module: module.name.clone(),
                    name: export.name.clone(),
                },
                span: BackendSpan {
                    file: export.span.file.index(),
                    start: export.span.start,
                    end: export.span.end,
                },
            });
        }
    }
    out
}

pub(super) fn collect_foreign_and_dts(
    compilation: &Compilation,
    program: &Program,
    include_declarations: bool,
    settings: &Settings<'_>,
    interfaces: &BTreeMap<&str, Interface>,
    builtin_names: &[&str],
) -> (
    Vec<codegen::Resolved>,
    Vec<FrontendArtifact>,
    Vec<Diagnostic>,
) {
    let mut shared = Vec::new();
    let mut diagnostics = Vec::new();
    let mut seen = BTreeSet::new();
    let module_path = |m: &str| codegen::module_path(builtin_names, false, m);
    let resolved = RefCell::new(Vec::<codegen::Resolved>::new());
    let record_foreign = |module: &str, spec: &str| {
        let specifier = build::javascript_foreign_specifier(settings, &module_path, module, spec);
        let mut all = resolved.borrow_mut();
        if !all.iter().any(|r| r.module == module && r.spec == spec) {
            all.push(codegen::Resolved {
                module: module.into(),
                spec: spec.into(),
                specifier: specifier.clone(),
            });
        }
        specifier
    };
    for module in &program.modules {
        for item in &module.items {
            if let ItemKind::Foreign(f) = &item.kind
                && let Some(spec) = f.binding.from()
            {
                record_foreign(&module.name, spec);
            }
        }
    }
    let package = |_: &str| None;
    let interface = |m: &str| {
        interfaces.get(m).cloned().or_else(|| {
            types::builtins_of(true)
                .iter()
                .find(|i| i.module == m)
                .cloned()
        })
    };
    let typing = Typing {
        interface: &interface,
        package: &package,
        foreign: &record_foreign,
        path: &module_path,
        rt: true,
        // the playground selects every `@native` clause the JS backend has
        natives: None,
    };
    let module_names: Vec<&str> = if include_declarations {
        program.modules.iter().map(|m| m.name.as_str()).collect()
    } else {
        compilation
            .modules
            .iter()
            .map(|m| m.name.as_str())
            .collect()
    };
    for name in module_names {
        if !seen.insert(name) {
            continue;
        }
        let is_own = interfaces.contains_key(name);
        if let Some(iface) = (typing.interface)(name) {
            let (files, issues) =
                build::javascript_shared_files(name, &iface, &typing, true, false);
            shared.extend(files);
            if is_own {
                diagnostics.extend(issues);
            }
        }
    }
    (resolved.into_inner(), shared, diagnostics)
}

pub(super) fn declare_input(
    manifest: &mut Vec<Input>,
    bytes_map: &mut BTreeMap<String, Vec<u8>>,
    id: String,
    kind: InputKind,
    bytes: Vec<u8>,
) -> String {
    manifest.push(Input {
        id: id.clone(),
        kind,
        sha256: flick_backend::sha256(&bytes),
        size: u64::try_from(bytes.len()).expect("input size fits u64"),
    });
    bytes_map.insert(id.clone(), bytes);
    id
}

pub(crate) fn base64_encode(input: &[u8]) -> String {
    const TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::with_capacity(input.len().div_ceil(3) * 4);
    for chunk in input.chunks(3) {
        let b0 = u32::from(chunk[0]);
        let b1 = if chunk.len() > 1 {
            u32::from(chunk[1])
        } else {
            0
        };
        let b2 = if chunk.len() > 2 {
            u32::from(chunk[2])
        } else {
            0
        };
        let n = (b0 << 16) | (b1 << 8) | b2;
        out.push(TABLE[((n >> 18) & 0x3f) as usize] as char);
        out.push(TABLE[((n >> 12) & 0x3f) as usize] as char);
        out.push(if chunk.len() > 1 {
            TABLE[((n >> 6) & 0x3f) as usize] as char
        } else {
            '='
        });
        out.push(if chunk.len() > 2 {
            TABLE[(n & 0x3f) as usize] as char
        } else {
            '='
        });
    }
    out
}

pub(crate) fn base64_decode(input: &str) -> Result<Vec<u8>, &'static str> {
    let bytes = input.as_bytes();
    if !bytes.len().is_multiple_of(4) {
        return Err("base64 length must be a multiple of 4");
    }
    let val = |b: u8| -> Result<u8, &'static str> {
        match b {
            b'A'..=b'Z' => Ok(b - b'A'),
            b'a'..=b'z' => Ok(b - b'a' + 26),
            b'0'..=b'9' => Ok(b - b'0' + 52),
            b'+' => Ok(62),
            b'/' => Ok(63),
            _ => Err("invalid base64 character"),
        }
    };
    let mut out = Vec::with_capacity((bytes.len() / 4) * 3);
    for chunk in bytes.as_chunks::<4>().0 {
        let v0 = u32::from(val(chunk[0])?);
        let v1 = u32::from(val(chunk[1])?);
        let pad2 = chunk[2] == b'=';
        let pad3 = chunk[3] == b'=';
        if pad2 && !pad3 {
            return Err("invalid base64 padding");
        }
        let v2 = if pad2 { 0 } else { u32::from(val(chunk[2])?) };
        let v3 = if pad3 { 0 } else { u32::from(val(chunk[3])?) };
        let word = (v0 << 18) | (v1 << 12) | (v2 << 6) | v3;
        out.push(((word >> 16) & 0xff) as u8);
        if !pad2 {
            out.push(((word >> 8) & 0xff) as u8);
        }
        if !pad3 {
            out.push((word & 0xff) as u8);
        }
    }
    Ok(out)
}
