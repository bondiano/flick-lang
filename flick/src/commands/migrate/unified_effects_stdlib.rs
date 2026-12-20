//! Pass 3 of `flick migrate unified-effects`: rewrite deprecated stdlib
//! `*_effect` aliases to their unified `#2283` names without touching retained
//! `*_effect` functions whose semantics genuinely differ.

use std::collections::{HashMap, HashSet};

use flick_core::resolve::import_entries;
use flick_core::source::FileId;
use flick_core::syntax;
use flick_core::syntax::cst::Node;
use flick_core::syntax::kind::SyntaxKind as K;

/// `(canonical_module, deprecated_name, unified_name)`.
const DEPRECATED_RENAMES: &[(&str, &str, &str)] = &[
    ("List", "map_effect", "map"),
    ("List", "each_effect", "each"),
    ("List", "fold_effect", "fold_left"),
    ("List.Core", "each_effect", "each"),
    ("List.Core", "fold_effect", "fold_left"),
    ("Seq", "each_effect", "each"),
    ("Seq", "fold_effect", "fold"),
    ("Collections", "each_effect", "each"),
    ("Collections", "fold_effect", "fold"),
    ("Chunk", "each_effect", "each"),
    ("Chunk.Ops", "each_effect", "each"),
    ("Codec", "transform_effect", "transform"),
    ("Codec.Derive", "record_effect", "record"),
    ("Std.Base", "field_effect", "field"),
    ("Std.Base", "on_missing_effect", "on_missing"),
    ("Effect", "match_cause_effect", "match_cause"),
    ("Effect", "match_cause_effect_eager", "match_cause_eager"),
    ("Effect.Errors", "match_cause_effect", "match_cause"),
    (
        "Effect.Errors",
        "match_cause_effect_eager",
        "match_cause_eager",
    ),
    ("Filter", "make_effect", "make"),
    ("RequestResolver", "from_effect", "from_function"),
    ("Http.Client", "map_request_effect", "map_request"),
    (
        "Http.Client",
        "map_request_input_effect",
        "map_request_input",
    ),
    ("Config", "map_effect", "map"),
    ("SubscriptionRef", "get_and_update_effect", "get_and_update"),
    (
        "SubscriptionRef",
        "get_and_update_some_effect",
        "get_and_update_some",
    ),
    ("SubscriptionRef", "modify_effect", "modify"),
    ("SubscriptionRef", "modify_some_effect", "modify_some"),
    ("SubscriptionRef", "update_effect", "update"),
    ("SubscriptionRef", "update_and_get_effect", "update_and_get"),
    ("SubscriptionRef", "update_some_effect", "update_some"),
    (
        "SubscriptionRef",
        "update_some_and_get_effect",
        "update_some_and_get",
    ),
    ("SynchronizedRef", "get_and_update_effect", "get_and_update"),
    (
        "SynchronizedRef",
        "get_and_update_some_effect",
        "get_and_update_some",
    ),
    ("SynchronizedRef", "modify_effect", "modify"),
    ("SynchronizedRef", "modify_some_effect", "modify_some"),
    ("SynchronizedRef", "update_effect", "update"),
    ("SynchronizedRef", "update_and_get_effect", "update_and_get"),
    ("SynchronizedRef", "update_some_effect", "update_some"),
    (
        "SynchronizedRef",
        "update_some_and_get_effect",
        "update_some_and_get",
    ),
    ("Stream", "map_effect", "map"),
    ("Stream", "map_chunks_effect", "map_chunks"),
    ("Stream", "filter_effect", "filter"),
    ("Stream", "filter_map_effect", "filter_map"),
    ("Stream", "take_until_effect", "take_until"),
    ("Stream", "take_while_effect", "take_while"),
    ("Stream", "drop_until_effect", "drop_until"),
    ("Stream", "drop_while_effect", "drop_while"),
    ("Stream", "map_accum_effect", "map_accum"),
    ("Stream", "map_accum_chunks_effect", "map_accum_chunks"),
    ("Stream", "scan_effect", "scan"),
    ("Stream", "changes_with_effect", "changes_with"),
    ("Stream", "throttle_effect", "throttle"),
    ("Stream", "run_fold_effect", "run_fold"),
    ("Stream", "partition_effect", "partition"),
    ("Stream.Transform", "map_effect", "map"),
    ("Stream.Transform", "map_chunks_effect", "map_chunks"),
    ("Stream.Transform", "filter_effect", "filter"),
    ("Stream.Transform", "filter_map_effect", "filter_map"),
    ("Stream.Transform", "take_until_effect", "take_until"),
    ("Stream.Transform", "take_while_effect", "take_while"),
    ("Stream.Transform", "drop_until_effect", "drop_until"),
    ("Stream.Transform", "drop_while_effect", "drop_while"),
    ("Stream.Transform", "map_accum_effect", "map_accum"),
    (
        "Stream.Transform",
        "map_accum_chunks_effect",
        "map_accum_chunks",
    ),
    ("Stream.Transform", "scan_effect", "scan"),
    ("Stream.Transform", "changes_with_effect", "changes_with"),
    ("Stream.Transform", "throttle_effect", "throttle"),
    ("Stream.Run", "run_fold_effect", "run_fold"),
    ("Stream.Combine", "partition_effect", "partition"),
    ("Channel", "map_effect", "map"),
    ("Channel", "map_done_effect", "map_done"),
    ("Channel", "filter_effect", "filter"),
    ("Channel", "filter_map_effect", "filter_map"),
    ("Channel", "filter_array_effect", "filter_array"),
    ("Channel", "filter_map_array_effect", "filter_map_array"),
    ("Channel", "scan_effect", "scan"),
    ("Channel", "run_fold_effect", "run_fold"),
    ("Channel.Transform", "map_effect", "map"),
    ("Channel.Transform", "map_done_effect", "map_done"),
    ("Channel.Transform", "filter_effect", "filter"),
    ("Channel.Transform", "filter_map_effect", "filter_map"),
    ("Channel.Transform", "filter_array_effect", "filter_array"),
    (
        "Channel.Transform",
        "filter_map_array_effect",
        "filter_map_array",
    ),
    ("Channel.Transform", "scan_effect", "scan"),
    ("Channel.Run", "run_fold_effect", "run_fold"),
    ("Sink", "map_input_effect", "map_input"),
    ("Sink", "map_input_array_effect", "map_input_array"),
    ("Sink", "map_effect_end", "map_end"),
    ("Sink", "map_effect", "map"),
    ("Sink", "reduce_while_effect", "reduce_while"),
    ("Sink", "reduce_while_array_effect", "reduce_while_array"),
    ("Sink", "reduce_effect", "reduce"),
    ("Sink", "find_effect", "find"),
    ("Sink", "take_while_effect", "take_while"),
    ("Sink", "take_while_filter_effect", "take_while_filter"),
    ("Sink", "take_until_effect", "take_until"),
];

fn lookup_rename(module: &str, name: &str) -> Option<&'static str> {
    DEPRECATED_RENAMES
        .iter()
        .find(|&&(m, old, _)| m == module && old == name)
        .map(|&(_, _, new)| new)
}

/// Rewrites deprecated stdlib `*_effect` names in `text` to their unified
/// `#2283` names, returning `(updated, renames_applied)`.
pub(super) fn rewrite_deprecated_stdlib_effects(text: &str) -> (String, usize) {
    let parsed = syntax::parse(text, FileId::default());
    let mut aliases: HashMap<String, String> = HashMap::new();
    let mut exposed: HashMap<String, &'static str> = HashMap::new();
    let mut edits: Vec<(u32, u32, String)> = Vec::new();

    // `Std.Base` prelude exports `field_effect` and `on_missing_effect` unqualified.
    exposed.insert("field_effect".to_owned(), "field");
    exposed.insert("on_missing_effect".to_owned(), "on_missing");

    let defined = collect_defined_names(&parsed.tree, text);
    for decl in parsed.tree.nodes().filter(|n| n.kind == K::ImportDecl) {
        analyze_import(decl, text, &mut aliases, &mut exposed, &mut edits);
    }

    let mut shadowed: Vec<String> = defined.into_iter().collect();
    walk_exprs(
        &parsed.tree,
        text,
        &aliases,
        &exposed,
        &mut shadowed,
        &mut edits,
    );

    if edits.is_empty() {
        return (text.to_owned(), 0);
    }
    edits.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)));
    edits.dedup();
    let mut out = text.to_owned();
    let mut count = 0;
    for &(start, end, ref rep) in edits.iter().rev() {
        let (s, e) = (start as usize, end as usize);
        if s <= e && e <= out.len() && &out[s..e] != rep.as_str() {
            out.replace_range(s..e, rep);
            count += 1;
        }
    }
    (out, count)
}

fn collect_defined_names(root: &Node, text: &str) -> HashSet<String> {
    let mut names = HashSet::new();
    for decl in root.nodes() {
        if decl.kind == K::LetDecl
            && let Some(pat) = decl.nodes().find(|n| n.kind == K::VarPat)
            && let Some(tok) = pat.child_tokens().find(|t| t.kind == K::Ident)
        {
            names.insert(tok.text(text).to_owned());
        } else if decl.kind == K::ForeignDecl
            && let Some(tok) = decl.child_tokens().find(|t| t.kind == K::Ident)
        {
            names.insert(tok.text(text).to_owned());
        }
    }
    names
}

fn analyze_import(
    decl: &Node,
    text: &str,
    aliases: &mut HashMap<String, String>,
    exposed: &mut HashMap<String, &'static str>,
    edits: &mut Vec<(u32, u32, String)>,
) {
    for entry in import_entries(decl, text) {
        let qualifier = entry.alias.unwrap_or_else(|| entry.module.clone());
        aliases.insert(qualifier, entry.module.clone());
        let Some(list) = entry.exposing else {
            continue;
        };
        if list.has_token(K::DotDot) {
            for &(m, old, new) in DEPRECATED_RENAMES {
                if m == entry.module {
                    exposed.insert(old.to_owned(), new);
                }
            }
            continue;
        }
        let existing: HashSet<&str> = list
            .nodes()
            .filter(|n| n.kind == K::ExposeItem)
            .filter_map(|n| n.child_tokens().find(|t| t.kind == K::Ident))
            .map(|t| t.text(text))
            .collect();
        for item in list.nodes().filter(|n| n.kind == K::ExposeItem) {
            if let Some(tok) = item.child_tokens().find(|t| t.kind == K::Ident)
                && let Some(new) = lookup_rename(&entry.module, tok.text(text))
            {
                exposed.insert(tok.text(text).to_owned(), new);
                if !existing.contains(new) {
                    edits.push((tok.start, tok.end, new.to_owned()));
                }
            }
        }
    }
}

fn walk_exprs(
    node: &Node,
    text: &str,
    aliases: &HashMap<String, String>,
    exposed: &HashMap<String, &'static str>,
    shadowed: &mut Vec<String>,
    edits: &mut Vec<(u32, u32, String)>,
) {
    let mark = shadowed.len();
    match node.kind {
        K::ImportDecl | K::Signature => return,
        K::NameExpr => {
            let tokens: Vec<_> = node
                .child_tokens()
                .filter(|t| matches!(t.kind, K::Con | K::Ident))
                .collect();
            if let Some((last, prefix)) = tokens.split_last()
                && last.kind == K::Ident
            {
                let name = last.text(text);
                if !prefix.is_empty() {
                    let qual: String = prefix
                        .iter()
                        .map(|t| t.text(text))
                        .collect::<Vec<_>>()
                        .join(".");
                    if let Some(module) = aliases.get(&qual)
                        && let Some(new) = lookup_rename(module, name)
                    {
                        edits.push((last.start, last.end, new.to_owned()));
                    }
                } else if !shadowed.iter().any(|s| s == name)
                    && let Some(&new) = exposed.get(name)
                {
                    edits.push((last.start, last.end, new.to_owned()));
                }
            }
            return;
        }
        K::LetDecl => {
            for params in node.nodes().filter(|n| n.kind == K::Params) {
                collect_pat_binders(params, text, shadowed);
            }
            for child in node.nodes() {
                walk_exprs(child, text, aliases, exposed, shadowed, edits);
            }
            shadowed.truncate(mark);
            return;
        }
        K::FunExpr | K::MatchArm => {
            for child in node.nodes() {
                if matches!(
                    child.kind,
                    K::VarPat | K::TuplePat | K::RecordPat | K::ConPat | K::ListPat | K::AsPat
                ) {
                    collect_pat_binders(child, text, shadowed);
                } else {
                    walk_exprs(child, text, aliases, exposed, shadowed, edits);
                }
            }
            shadowed.truncate(mark);
            return;
        }
        K::Block => {
            for child in node.nodes() {
                walk_exprs(child, text, aliases, exposed, shadowed, edits);
                if child.kind == K::LetDecl {
                    for pat in child.nodes() {
                        if pat.kind != K::Params && pat.kind != K::Block {
                            collect_pat_binders(pat, text, shadowed);
                        }
                    }
                }
            }
            shadowed.truncate(mark);
            return;
        }
        _ => {}
    }
    for child in node.nodes() {
        walk_exprs(child, text, aliases, exposed, shadowed, edits);
    }
    shadowed.truncate(mark);
}

fn collect_pat_binders(node: &Node, text: &str, out: &mut Vec<String>) {
    if node.kind == K::VarPat
        && let Some(tok) = node.child_tokens().find(|t| t.kind == K::Ident)
    {
        out.push(tok.text(text).to_owned());
    }
    for child in node.nodes() {
        collect_pat_binders(child, text, out);
    }
}
