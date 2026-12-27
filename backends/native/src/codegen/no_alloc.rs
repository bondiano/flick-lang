//! Static `@no_alloc` verification over emitted LLVM IR call graphs.
//!
//! Confirms that every function marked `@no_alloc` (and all functions it can
//! reach) neither invokes any allocating runtime primitive nor performs an
//! indirect closure call whose target could allocate.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use flick_backend_support::specialize::{SpecializedProgram, SymbolId};
use flick_ir::Program;

use super::CodegenError;
use super::cgu::CguUnit;
use super::tail_trampoline::FnSig;

const ALLOCATING_SYMBOLS: &[&str] = &[
    "flick_rc_alloc",
    "flick_rc_reuse",
    "flick_array_new",
    "flick_array_clone",
    "flick_array_concat",
    "flick_array_tail_slice",
    "flick_array_push_bytes",
    "flick_owned_new",
    "flick_owned_slice_view",
    "flick_owned_to_list",
    "flick_bytes_new",
    "flick_bytes_alloc_uninit",
    "flick_bytes_slice",
    "flick_bytes_encode_utf8",
    "flick_bytes_decode_utf8",
    "flick_bytes_to_list",
    "flick_bytes_from_list",
    "flick_utf16_from_units",
    "flick_utf16_from_ascii",
    "flick_utf16_concat",
    "flick_utf16_slice",
    "flick_utf16_slice_i32",
    "flick_utf16_from_i64",
    "flick_utf16_from_u64",
    "flick_cps_frame_alloc",
    "flick_scope_open",
    "flick_scope_arena_alloc",
    "flick_hamt_empty",
    "flick_hamt_empty_raw",
    "flick_hamt_insert",
    "flick_hamt_insert_raw",
    "flick_hamt_remove",
    "flick_hamt_remove_raw",
    "flick_hamt_begin_transient",
    "flick_hamt_insert_transient",
    "flick_hamt_insert_transient_raw",
    "flick_hamt_remove_transient",
    "flick_hamt_remove_transient_raw",
    "flick_hamt_freeze",
    "flick_trie_empty",
    "flick_trie_insert",
    "flick_trie_insert_raw",
    "flick_trie_remove",
    "flick_trie_begin_transient",
    "flick_trie_insert_transient",
    "flick_trie_insert_transient_raw",
    "flick_trie_remove_transient",
    "flick_trie_remove_transient_raw",
    "flick_trie_freeze",
    "flick_hashring_make",
    "flick_hashring_add",
    "flick_hashring_add_raw",
    "flick_hashring_remove",
    "flick_hashring_begin_transient",
    "flick_hashring_add_transient",
    "flick_hashring_add_transient_raw",
    "flick_hashring_remove_transient",
    "flick_hashring_remove_transient_raw",
    "flick_hashring_freeze",
    "flick_bump_arena_create",
    "flick_bump_arena_alloc",
    "flick_bump_arena_alloc_raw",
    "flick_bump_arena_utf16_from_units",
    "flick_bump_arena_utf16_from_ascii",
    "flick_bump_arena_utf16_concat",
    "flick_bump_arena_utf16_slice_i32",
    "flick_bump_arena_utf16_from_i64",
    "flick_bump_arena_bytes_new",
    "flick_bump_arena_array_new",
    "flick_utf16_promote_rc",
    "flick_bytes_promote_rc",
];

#[derive(Default)]
struct CallInfo {
    direct: BTreeSet<String>,
    has_indirect: bool,
}

/// Checks every `@no_alloc` demand in `program` against the emitted LLVM IR of `cgus`.
pub(super) fn confirm_no_alloc(
    program: &Program,
    specialized: &SpecializedProgram,
    sigs: &BTreeMap<SymbolId, FnSig>,
    cgus: &[CguUnit],
) -> Result<(), CodegenError> {
    let any_demand = program
        .modules
        .iter()
        .any(|m| !m.exports.no_alloc.is_empty());
    if !any_demand {
        return Ok(());
    }

    let graph = build_ir_call_graph(cgus);
    let mut llvm_to_flick: BTreeMap<String, String> = BTreeMap::new();
    for (sym, sig) in sigs {
        if let Some(def) = specialized.definitions.get(sym) {
            llvm_to_flick.insert(sig.llvm_name.clone(), def.source.1.clone());
            llvm_to_flick.insert(
                format!("__flick_tail_{}", sig.llvm_name),
                def.source.1.clone(),
            );
        }
    }

    for module in &program.modules {
        for demand in &module.exports.no_alloc {
            for (sym, def) in &specialized.definitions {
                if def.source.0 != module.name || def.source.1 != demand.item {
                    continue;
                }
                let Some(sig) = sigs.get(sym) else {
                    continue;
                };
                if let Some(reason) = find_allocation_path(&graph, &llvm_to_flick, &sig.llvm_name) {
                    return Err(CodegenError::at(
                        demand.span,
                        format!("`{}` is marked `@no_alloc`, but {reason}", demand.item),
                    ));
                }
            }
        }
    }
    Ok(())
}

fn build_ir_call_graph(cgus: &[CguUnit]) -> BTreeMap<String, CallInfo> {
    let mut graph: BTreeMap<String, CallInfo> = BTreeMap::new();
    for cgu in cgus {
        let mut current: Option<String> = None;
        for raw_line in cgu.llvm_ir.lines() {
            let line = raw_line.trim();
            if let Some(rest) = line.strip_prefix("define ") {
                if let Some(at) = rest.find('@') {
                    let after = &rest[at + 1..];
                    let name = extract_symbol_name(after);
                    current = Some(name.clone());
                    graph.entry(name).or_default();
                }
                continue;
            }
            if line == "}" {
                current = None;
                continue;
            }
            let Some(ref cur_fn) = current else {
                continue;
            };
            if !line.contains("call ") {
                continue;
            }
            let info = graph.entry(cur_fn.clone()).or_default();
            if let Some(target) = parse_direct_callee(line) {
                info.direct.insert(target);
            } else if is_indirect_call(line) {
                info.has_indirect = true;
            }
        }
    }
    graph
}

fn extract_symbol_name(s: &str) -> String {
    if let Some(quoted) = s.strip_prefix('"')
        && let Some(end) = quoted.find('"')
    {
        return quoted[..end].to_owned();
    }
    let end = s
        .find(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '.' && c != '$')
        .unwrap_or(s.len());
    s[..end].to_owned()
}

fn parse_direct_callee(line: &str) -> Option<String> {
    let call_idx = line.find("call ")?;
    let after_call = &line[call_idx + 5..];
    let paren = after_call.find('(')?;
    let head = after_call[..paren].trim_end();
    let at = head.rfind('@')?;
    let name = extract_symbol_name(&head[at + 1..]);
    if name.is_empty() { None } else { Some(name) }
}

fn is_indirect_call(line: &str) -> bool {
    let Some(call_idx) = line.find("call ") else {
        return false;
    };
    let after_call = &line[call_idx + 5..];
    let Some(paren) = after_call.find('(') else {
        return false;
    };
    let head = after_call[..paren].trim_end();
    head.rsplit_once(' ')
        .map_or(head, |(_, tok)| tok)
        .starts_with('%')
}

fn find_allocation_path(
    graph: &BTreeMap<String, CallInfo>,
    llvm_to_flick: &BTreeMap<String, String>,
    root: &str,
) -> Option<String> {
    let mut visited: BTreeSet<String> = BTreeSet::new();
    let mut parent: BTreeMap<String, String> = BTreeMap::new();
    let mut queue: VecDeque<String> = VecDeque::new();
    visited.insert(root.to_owned());
    queue.push_back(root.to_owned());

    while let Some(node) = queue.pop_front() {
        let Some(info) = graph.get(&node) else {
            continue;
        };
        if info.has_indirect {
            return Some(format_chain(
                &parent,
                llvm_to_flick,
                &node,
                "applies a function value, whose code may allocate",
            ));
        }
        for callee in &info.direct {
            if ALLOCATING_SYMBOLS.contains(&callee.as_str()) {
                return Some(format_chain(
                    &parent,
                    llvm_to_flick,
                    &node,
                    "allocates memory",
                ));
            }
            if visited.insert(callee.clone()) {
                parent.insert(callee.clone(), node.clone());
                queue.push_back(callee.clone());
            }
        }
    }
    None
}

fn format_chain(
    parent: &BTreeMap<String, String>,
    llvm_to_flick: &BTreeMap<String, String>,
    last: &str,
    why: &str,
) -> String {
    let mut names = Vec::new();
    let mut cur = last.to_owned();
    loop {
        if let Some(fname) = llvm_to_flick.get(&cur) {
            names.push(fname.clone());
        }
        match parent.get(&cur) {
            Some(prev) => cur = prev.clone(),
            None => break,
        }
    }
    names.reverse();
    names.dedup();
    let formatted: Vec<String> = names.iter().map(|n| format!("`{n}`")).collect();
    let which = if formatted.len() > 1 { ", which" } else { "" };
    if formatted.is_empty() {
        format!("it {why}")
    } else {
        format!("{}{which} {why}", formatted.join(" calls "))
    }
}
