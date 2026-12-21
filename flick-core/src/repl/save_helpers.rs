//! Pure syntax-splitting and external-module-collection helpers for REPL `:save`
//! and `:load` (`#1022`).

use std::collections::BTreeSet;

use crate::source::FileId;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::parse;
use crate::types::{Elem, Fun, Index, Type};

/// Splits a `.fl` file into top-level import and declaration phrases for `:load`,
/// stripping any leading `module ...` header and grouping each `Signature` with
/// the immediately following `LetDecl` or `ForeignDecl`.
pub fn split_fl_declarations(source: &str) -> Result<Vec<String>, String> {
    let parsed = parse(source, FileId::new(0));
    let mut items: Vec<String> = Vec::new();
    let mut pending_sig: Option<String> = None;

    for node in parsed.tree.nodes() {
        match node.kind {
            K::Signature => {
                if let Some(prev) = pending_sig.take() {
                    items.push(prev);
                }
                pending_sig = Some(slice_node(source, node).trim().to_owned());
            }
            K::LetDecl | K::ForeignDecl => {
                let text = slice_node(source, node).trim();
                if let Some(sig) = pending_sig.take() {
                    items.push(format!("{sig}\n{text}"));
                } else if !text.is_empty() {
                    items.push(text.to_owned());
                }
            }
            K::ImportDecl
            | K::ForeignGroup
            | K::TypeDecl
            | K::ErrorDecl
            | K::ClassDecl
            | K::InstanceDecl
            | K::ServiceDecl => {
                if let Some(prev) = pending_sig.take() {
                    items.push(prev);
                }
                let text = slice_node(source, node).trim();
                if !text.is_empty() {
                    items.push(text.to_owned());
                }
            }
            _ => {}
        }
    }
    if let Some(prev) = pending_sig.take() {
        items.push(prev);
    }
    if items.is_empty() && !source.trim().is_empty() {
        return Err("file contained no top-level declarations or imports".to_owned());
    }
    Ok(items)
}

pub(super) fn slice_node<'a>(source: &'a str, node: &Node) -> &'a str {
    let tokens = node.tokens();
    let (Some(first), Some(last)) = (tokens.first(), tokens.last()) else {
        return "";
    };
    let start = (first.start as usize).min(source.len());
    let end = (last.end as usize).min(source.len());
    &source[start..end]
}

pub(super) fn collect_external_type_modules(ty: &Type, out: &mut BTreeSet<String>) {
    match ty {
        Type::Con { module, .. } => record_external_module(module, out),
        Type::Index(index) => {
            if let Index::Apply {
                fun: Fun::Let { module, .. },
                ..
            } = &**index
            {
                record_external_module(module, out);
            }
            index.for_each_type(&mut |t| collect_external_type_modules(t, out));
        }
        Type::App { head, arg } => {
            collect_external_type_modules(head, out);
            collect_external_type_modules(arg, out);
        }
        Type::Union(a, b) => {
            collect_external_type_modules(a, out);
            collect_external_type_modules(b, out);
        }
        Type::Fun {
            param,
            effects,
            result,
            ..
        } => {
            collect_external_type_modules(param, out);
            collect_external_type_modules(result, out);
            if let Some(eff) = effects {
                collect_external_type_modules(&eff.services, out);
                collect_external_type_modules(&eff.errors, out);
            }
        }
        Type::Erased(inner) => collect_external_type_modules(inner, out),
        Type::Tuple(items) => {
            for item in items {
                collect_external_type_modules(item, out);
            }
        }
        Type::Record(row) | Type::Row(row) => {
            for (elem, fty) in &row.entries {
                collect_elem_module(elem, out);
                collect_external_type_modules(fty, out);
            }
            if let Some(t) = &row.tail {
                collect_external_type_modules(t, out);
            }
        }
        Type::Forall {
            constraints, body, ..
        } => {
            for c in constraints {
                collect_external_type_modules(c, out);
            }
            collect_external_type_modules(body, out);
        }
        Type::Exists { contract, body, .. } => {
            collect_external_type_modules(contract, out);
            collect_external_type_modules(body, out);
        }
        Type::Captured { ty, captures, .. } | Type::Bounded { ty, captures } => {
            collect_external_type_modules(ty, out);
            collect_external_type_modules(captures, out);
        }
        Type::Without { row, gone } => {
            collect_external_type_modules(row, out);
            for elem in gone {
                collect_elem_module(elem, out);
            }
        }
        Type::Var(_) | Type::Symbol(_) | Type::Skolem(_) | Type::Meta(_) | Type::Error => {}
    }
}

fn collect_elem_module(elem: &Elem, out: &mut BTreeSet<String>) {
    match elem {
        Elem::Named(full) => {
            if let Some((module, _)) = full.rsplit_once('.') {
                record_external_module(module, out);
            }
        }
        Elem::Provided(inner) => collect_elem_module(inner, out),
        Elem::Capture(_)
        | Elem::Error(_)
        | Elem::Service(_)
        | Elem::Live
        | Elem::Owner
        | Elem::ProvidedAny => {}
    }
}

fn record_external_module(module: &str, out: &mut BTreeSet<String>) {
    if !module.is_empty() && module != "Prelude" && !module.starts_with("Repl.") {
        out.insert(module.to_owned());
    }
}
