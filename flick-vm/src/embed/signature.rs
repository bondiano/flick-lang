//! Signature normalization, callable-export type decomposition, and image
//! host-binding discovery for [`super::EmbeddedVm`].

use std::collections::{BTreeMap, BTreeSet};

use flick_core::iface::{Decl, Interface, Namespace};
use flick_core::ir::memory::{
    Block, CodeId, Exit, ForeignCallSpec, Instruction, Name, Operation, Program,
};
use flick_core::types::{Type, show_type};

use super::value::normalize_type;
use crate::image::VmImage;
use crate::sandbox::is_embed_host_module;

/// Decomposed calling shape of an exported Flick function or `Eff` task.
#[derive(Debug, Clone)]
pub(crate) struct FunctionSig {
    pub(crate) params: Vec<Type>,
    pub(crate) return_type: Type,
    pub(crate) returns_eff: bool,
    pub(crate) has_constraints: bool,
}

/// Host foreign binding required by a loaded [`VmImage`].
#[derive(Debug, Clone)]
pub(crate) struct RequiredHostBinding {
    pub(crate) from: String,
    pub(crate) name: String,
    pub(crate) module: String,
    pub(crate) flick_name: String,
    pub(crate) display_type: Option<String>,
    pub(crate) return_type: Option<Type>,
    pub(crate) dicts: usize,
}

/// Compares a compiler-rendered Flick type against a host-supplied signature
/// string, normalizing whitespace, treating empty effect rows `->{}` as plain
/// `->`, and canonicalizing record field order/separators (`,` vs `;`).
#[must_use]
pub fn same_signature(program: &str, declared: &str) -> bool {
    normalize_signature(program) == normalize_signature(declared)
}

fn normalize_signature(input: &str) -> String {
    let compact: String = input
        .replace("->{}", "->")
        .split_whitespace()
        .collect::<String>()
        .replace("()", "Unit");
    normalize_record_braces(&compact)
}

fn normalize_record_braces(s: &str) -> String {
    let bytes = s.as_bytes();
    let mut out = String::with_capacity(s.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'{' {
            let preceded_by_arrow = out.ends_with("->");
            if let Some(close) = find_matching_brace(s, i) {
                let inner = &s[i + 1..close];
                if preceded_by_arrow {
                    // Effect row `->{...}`: preserve contents, normalize nested records.
                    out.push('{');
                    out.push_str(&normalize_record_braces(inner));
                    out.push('}');
                } else {
                    // Record type `{ field : Type; ... }`: normalize field separators and order.
                    out.push('{');
                    out.push_str(&normalize_record_inner(inner));
                    out.push('}');
                }
                i = close + 1;
                continue;
            }
        }
        out.push(bytes[i] as char);
        i += 1;
    }
    out
}

fn find_matching_brace(s: &str, open: usize) -> Option<usize> {
    let bytes = s.as_bytes();
    let mut depth = 0usize;
    for (idx, &b) in bytes.iter().enumerate().skip(open) {
        if b == b'{' {
            depth += 1;
        } else if b == b'}' {
            depth -= 1;
            if depth == 0 {
                return Some(idx);
            }
        }
    }
    None
}

fn normalize_record_inner(inner: &str) -> String {
    if inner.is_empty() {
        return String::new();
    }
    let (fields_part, tail_part) = split_top_level_tail(inner);
    let mut parts = split_top_level_fields(fields_part);
    for part in &mut parts {
        *part = normalize_record_braces(part);
    }
    parts.sort();
    let mut out = parts.join(";");
    if let Some(tail) = tail_part {
        if !out.is_empty() {
            out.push('|');
        }
        out.push_str(&normalize_record_braces(tail));
    }
    out
}

fn split_top_level_tail(s: &str) -> (&str, Option<&str>) {
    let mut brace = 0usize;
    let mut paren = 0usize;
    for (idx, b) in s.bytes().enumerate() {
        match b {
            b'{' => brace += 1,
            b'}' => brace = brace.saturating_sub(1),
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'|' if brace == 0 && paren == 0 => {
                return (&s[..idx], Some(&s[idx + 1..]));
            }
            _ => {}
        }
    }
    (s, None)
}

fn split_top_level_fields(s: &str) -> Vec<String> {
    let mut parts = Vec::new();
    let mut start = 0usize;
    let mut brace = 0usize;
    let mut paren = 0usize;
    for (idx, b) in s.bytes().enumerate() {
        match b {
            b'{' => brace += 1,
            b'}' => brace = brace.saturating_sub(1),
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b',' | b';' if brace == 0 && paren == 0 => {
                let piece = &s[start..idx];
                if !piece.is_empty() {
                    parts.push(piece.to_owned());
                }
                start = idx + 1;
            }
            _ => {}
        }
    }
    let last = &s[start..];
    if !last.is_empty() {
        parts.push(last.to_owned());
    }
    parts
}

/// Decomposes a closed export scheme into curried parameter types and return
/// type (unwrapping `Eff r e a` into `a`), returning `None` for non-callable values.
pub(crate) fn decompose_function_type(
    scheme: &Type,
    interfaces: &BTreeMap<String, Interface>,
) -> Option<FunctionSig> {
    let has_constraints = has_top_constraints(scheme);
    let mut cur = normalize_type(scheme, interfaces);
    let mut params = Vec::new();
    while let Type::Fun { param, result, .. } = cur {
        params.push(*param);
        cur = normalize_type(&result, interfaces);
    }
    let (return_type, returns_eff) = unwrap_eff_type(&cur, interfaces);
    if params.is_empty() && !returns_eff {
        return None;
    }
    Some(FunctionSig {
        params,
        return_type,
        returns_eff,
        has_constraints,
    })
}

fn has_top_constraints(mut ty: &Type) -> bool {
    loop {
        match ty {
            Type::Forall {
                constraints, body, ..
            } => {
                if !constraints.is_empty() {
                    return true;
                }
                ty = body;
            }
            Type::Captured { ty: inner, .. } | Type::Bounded { ty: inner, .. } => ty = inner,
            _ => return false,
        }
    }
}

fn unwrap_eff_type(ty: &Type, interfaces: &BTreeMap<String, Interface>) -> (Type, bool) {
    let norm = normalize_type(ty, interfaces);
    let (head, args) = norm.spine();
    if let Type::Con { module, name } = head
        && module == "Prelude"
        && name == "Eff"
        && args.len() == 3
    {
        return (args[2].clone(), true);
    }
    (norm, false)
}

/// Scans `image` for all `"host"` / `"host:..."` foreign calls and resolves
/// their closed Flick type schemes from the image's module interfaces and
/// private foreign-scheme metadata.
pub(crate) fn collect_image_host_bindings(
    image: &VmImage,
    existing_interfaces: &BTreeMap<String, Interface>,
) -> Vec<RequiredHostBinding> {
    let mut all_ifaces = existing_interfaces.clone();
    let mut private_schemes: BTreeMap<(String, String), Type> = BTreeMap::new();
    for rec in image.interfaces() {
        all_ifaces.insert(rec.name.clone(), rec.interface.clone());
        for (name, ty) in &rec.foreign_schemes {
            private_schemes.insert((rec.name.clone(), name.clone()), ty.clone());
        }
    }

    let program = image.program();
    let global_owners = map_codes_to_globals(program);
    let mut specs: Vec<(CodeId, &ForeignCallSpec)> = Vec::new();
    for (&code_id, func) in &program.functions {
        collect_block_foreign_calls(code_id, &func.body, &mut specs);
    }

    let mut seen: BTreeSet<(String, String, String, String)> = BTreeSet::new();
    let mut bindings = Vec::new();
    for (code_id, spec) in specs {
        let Some(from) = spec.from.as_deref() else {
            continue;
        };
        if spec.has_native_abi() || !is_embed_host_module(Some(from)) {
            continue;
        }
        let owner_name = global_owners
            .get(&code_id)
            .filter(|g| g.module == spec.module)
            .map(|g| g.name.as_str());
        let (flick_name, scheme) = lookup_binding_scheme(
            &spec.module,
            &spec.name,
            owner_name,
            &all_ifaces,
            &private_schemes,
        );
        let key = (
            from.to_owned(),
            spec.name.clone(),
            spec.module.clone(),
            flick_name.clone(),
        );
        if !seen.insert(key) {
            continue;
        }
        let display_type = scheme.as_ref().map(show_type);
        let return_type = scheme
            .as_ref()
            .map(|ty| extract_foreign_return_type(ty, &all_ifaces));
        bindings.push(RequiredHostBinding {
            from: from.to_owned(),
            name: spec.name.clone(),
            module: spec.module.clone(),
            flick_name,
            display_type,
            return_type,
            dicts: spec.dicts,
        });
    }
    bindings
}

fn extract_foreign_return_type(scheme: &Type, interfaces: &BTreeMap<String, Interface>) -> Type {
    let mut cur = normalize_type(scheme, interfaces);
    while let Type::Fun { result, .. } = cur {
        cur = normalize_type(&result, interfaces);
    }
    let (ret, _) = unwrap_eff_type(&cur, interfaces);
    ret
}

fn lookup_binding_scheme(
    module: &str,
    export_name: &str,
    owner_name: Option<&str>,
    interfaces: &BTreeMap<String, Interface>,
    private_schemes: &BTreeMap<(String, String), Type>,
) -> (String, Option<Type>) {
    if let Some(ty) = private_schemes.get(&(module.to_owned(), export_name.to_owned())) {
        return (export_name.to_owned(), Some(ty.clone()));
    }
    if let Some(iface) = interfaces.get(module)
        && let Some(export) = iface.find(Namespace::Value, export_name)
        && export.decl == Decl::Foreign
        && let Some(ty) = export.scheme.clone()
    {
        return (export_name.to_owned(), Some(ty));
    }
    if let Some(owner) = owner_name {
        if let Some(ty) = private_schemes.get(&(module.to_owned(), owner.to_owned())) {
            return (owner.to_owned(), Some(ty.clone()));
        }
        if let Some(iface) = interfaces.get(module)
            && let Some(export) = iface.find(Namespace::Value, owner)
            && export.decl == Decl::Foreign
            && let Some(ty) = export.scheme.clone()
        {
            return (owner.to_owned(), Some(ty));
        }
    }
    (export_name.to_owned(), None)
}

fn map_codes_to_globals(program: &Program) -> BTreeMap<CodeId, Name> {
    let mut owners = BTreeMap::new();
    for global in &program.globals {
        let mut work = vec![global.initializer];
        let mut visited = BTreeSet::new();
        while let Some(id) = work.pop() {
            if !visited.insert(id) {
                continue;
            }
            owners.entry(id).or_insert_with(|| global.name.clone());
            if let Some(func) = program.functions.get(&id) {
                collect_direct_child_codes(&func.body, &mut work);
            }
        }
    }
    owners
}

fn collect_direct_child_codes(block: &Block, out: &mut Vec<CodeId>) {
    for inst in &block.instructions {
        let Instruction::Let { value, .. } = inst else {
            continue;
        };
        match value {
            Operation::Closure { code, .. }
            | Operation::Task { code, .. }
            | Operation::Call { code, .. }
            | Operation::Within { code, .. }
            | Operation::WithOwnerEvidence { code, .. }
            | Operation::Loop { code, .. }
            | Operation::FunctionBoundary { code, .. }
            | Operation::GenerateStrict { code, .. }
            | Operation::GenerateLazy { code, .. } => out.push(*code),
            _ => {}
        }
    }
    if let Exit::Branch { then_, else_, .. } = &block.exit {
        collect_direct_child_codes(then_, out);
        collect_direct_child_codes(else_, out);
    }
}

fn collect_block_foreign_calls<'a>(
    code_id: CodeId,
    block: &'a Block,
    out: &mut Vec<(CodeId, &'a ForeignCallSpec)>,
) {
    for inst in &block.instructions {
        if let Instruction::Let {
            value: Operation::ForeignCall { spec, .. },
            ..
        } = inst
        {
            out.push((code_id, spec));
        }
    }
    if let Exit::Branch { then_, else_, .. } = &block.exit {
        collect_block_foreign_calls(code_id, then_, out);
        collect_block_foreign_calls(code_id, else_, out);
    }
}

/// Returns all distinct `"host"` / `"host:..."` `(from, name)` pairs reachable
/// from `entry` in `program`.
pub(crate) fn reachable_host_calls(program: &Program, entry: &Name) -> Vec<(String, String)> {
    let global_init: BTreeMap<&Name, CodeId> = program
        .globals
        .iter()
        .map(|g| (&g.name, g.initializer))
        .collect();
    let Some(&start) = global_init.get(entry) else {
        return Vec::new();
    };
    let mut visited = BTreeSet::new();
    let mut work = vec![start];
    let mut found = BTreeSet::new();
    while let Some(code_id) = work.pop() {
        if !visited.insert(code_id) {
            continue;
        }
        let Some(func) = program.functions.get(&code_id) else {
            continue;
        };
        scan_reachable_host_calls(&func.body, &global_init, &mut work, &mut found);
    }
    found.into_iter().collect()
}

fn scan_reachable_host_calls(
    block: &Block,
    global_init: &BTreeMap<&Name, CodeId>,
    work: &mut Vec<CodeId>,
    found: &mut BTreeSet<(String, String)>,
) {
    for inst in &block.instructions {
        let Instruction::Let { value, .. } = inst else {
            continue;
        };
        match value {
            Operation::ForeignCall { spec, .. }
                if !spec.has_native_abi() && is_embed_host_module(spec.from.as_deref()) =>
            {
                if let Some(from) = &spec.from {
                    found.insert((from.clone(), spec.name.clone()));
                }
            }
            Operation::Global(name) => {
                if let Some(&code) = global_init.get(name) {
                    work.push(code);
                }
            }
            Operation::Closure { code, .. }
            | Operation::Task { code, .. }
            | Operation::Call { code, .. }
            | Operation::Within { code, .. }
            | Operation::WithOwnerEvidence { code, .. }
            | Operation::Loop { code, .. }
            | Operation::FunctionBoundary { code, .. }
            | Operation::GenerateStrict { code, .. }
            | Operation::GenerateLazy { code, .. } => work.push(*code),
            _ => {}
        }
    }
    if let Exit::Branch { then_, else_, .. } = &block.exit {
        scan_reachable_host_calls(then_, global_init, work, found);
        scan_reachable_host_calls(else_, global_init, work, found);
    }
}
