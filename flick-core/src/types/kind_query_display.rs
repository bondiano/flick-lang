use crate::iface::Namespace;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::env::{Form, Found};
use crate::types::ty::{Index, Row, Type};
use crate::types::type_let::EvalStats;
use crate::types::{Checker, Kind, lang};

use super::{TypeQueryReport, TypeQueryStatus, collect_kind_vars, format_kind_scheme};

const MAX_DISPLAY_ITEMS: usize = 24;
const MAX_DISPLAY_SYMBOL_CHARS: usize = 96;
const MAX_DISPLAY_NODES: usize = 128;
const MAX_DISPLAY_CHARS: usize = 400;

fn plain_report(kind: Kind) -> TypeQueryReport {
    let kind_display = format_kind_scheme(&kind);
    TypeQueryReport {
        kind,
        kind_display,
        status: TypeQueryStatus::Plain,
        stats: EvalStats::default(),
        costs: None,
    }
}

pub(super) fn inspect_bare_name(checker: &mut Checker<'_>, node: &Node) -> Option<TypeQueryReport> {
    if node.kind != K::NameType || node.has_token(K::NoneKw) || node.has_token(K::String) {
        return None;
    }
    let mut parts = Vec::new();
    for tok in node.child_tokens().filter(|t| t.kind != K::Dot) {
        if parts.is_empty() && tok.kind != K::Con {
            return None;
        }
        parts.push(tok.text(checker.text));
    }
    let (name, qualifier) = parts.split_last()?;
    let qualifier = qualifier.join(".");

    if qualifier.is_empty()
        && matches!(checker.env.find(Namespace::Type, name), Found::Missing)
        && let Some(builtin_kind) = Kind::builtin(name)
    {
        return Some(TypeQueryReport {
            kind_display: format!("kind {builtin_kind}"),
            kind: builtin_kind,
            status: TypeQueryStatus::Plain,
            stats: EvalStats::default(),
            costs: None,
        });
    }

    let checkpoint = checker.kinds.checkpoint();
    let diag_len = checker.diagnostics.len();
    let looked_up = checker.find_type(node, &qualifier, name);
    if looked_up.is_none() {
        checker.diagnostics.truncate(diag_len);
        checker.kinds.rollback(checkpoint);
        return None;
    }
    checker.kinds.commit(checkpoint);
    let (module, def) = looked_up?;

    match &def.form {
        Form::Kind {
            params,
            members,
            member: None,
        } => {
            let mut kind = def.kind.clone();
            for (p, _) in params.iter().rev() {
                kind = Kind::arrow(Kind::Var(p.clone()), kind);
            }
            let mut kind_display = format!("kind {name}");
            for (p, _) in params {
                kind_display.push(' ');
                kind_display.push_str(p);
            }
            if !members.is_empty() {
                kind_display.push_str(" = ");
                kind_display.push_str(&members.join(" | "));
            }
            Some(TypeQueryReport {
                kind,
                kind_display,
                status: TypeQueryStatus::Plain,
                stats: EvalStats::default(),
                costs: None,
            })
        }
        Form::TypeLet { params, body, .. } => {
            let arity = body.as_ref().map_or(params.len(), |b| b.params.len());
            (arity > 0).then(|| plain_report(def.kind))
        }
        _ if lang::table().row_operation(&module, name).is_some() => {
            Some(plain_report(def.kind.as_functions()))
        }
        _ => {
            let mut vars = Vec::new();
            collect_kind_vars(&def.kind, &mut vars);
            (!vars.is_empty()).then(|| plain_report(def.kind))
        }
    }
}

pub(super) fn format_interactive_type(
    checker: &Checker<'_>,
    ty: &Type,
    kind: &Kind,
) -> (String, bool) {
    let mut truncated = false;
    let mut remaining = MAX_DISPLAY_NODES;
    let shortened = truncate_type(ty, &mut remaining, &mut truncated);
    let mut shown = checker.show_written(&shortened);
    if *kind == Kind::ErrorRow
        && (matches!(&shortened, Type::Row(r) if !r.entries.is_empty() || r.tail.is_some())
            || matches!(&shortened, Type::Without { .. }))
        && shown.starts_with('{')
        && !shown.starts_with("{;")
    {
        shown.insert_str(1, "; ");
    }
    if let Some((idx, _)) = shown.char_indices().nth(MAX_DISPLAY_CHARS) {
        shown.truncate(idx);
        truncated = true;
    }
    if truncated {
        shown.push_str(" … (display truncated)");
    }
    (shown, truncated)
}

fn truncate_slice(items: &[Type], remaining: &mut usize, truncated: &mut bool) -> Vec<Type> {
    let take = items.len().min(MAX_DISPLAY_ITEMS);
    let mut out = Vec::with_capacity(take + usize::from(items.len() > MAX_DISPLAY_ITEMS));
    for t in &items[..take] {
        out.push(truncate_type(t, remaining, truncated));
    }
    if items.len() > MAX_DISPLAY_ITEMS {
        *truncated = true;
        out.push(Type::Var("…".to_owned()));
    }
    out
}

fn truncate_row(row: &Row, remaining: &mut usize, truncated: &mut bool) -> Row {
    *truncated = true;
    let mut r = row.clone();
    r.entries.truncate(MAX_DISPLAY_ITEMS);
    r.tail = Some(Box::new(Type::Var("…".to_owned())));
    for (_, ty) in &mut r.entries {
        *ty = truncate_type(ty, remaining, truncated);
    }
    r
}

fn truncate_type(ty: &Type, remaining: &mut usize, truncated: &mut bool) -> Type {
    if *remaining == 0 {
        *truncated = true;
        return Type::Var("…".to_owned());
    }
    *remaining -= 1;
    match ty {
        Type::Symbol(s) => {
            if let Some((idx, _)) = s.char_indices().nth(MAX_DISPLAY_SYMBOL_CHARS) {
                *truncated = true;
                let mut prefix = s[..idx].to_owned();
                prefix.push('…');
                Type::Symbol(prefix)
            } else {
                Type::Symbol(s.clone())
            }
        }
        Type::Tuple(items) => Type::Tuple(truncate_slice(items, remaining, truncated)),
        Type::Row(row) if row.entries.len() > MAX_DISPLAY_ITEMS => {
            Type::Row(truncate_row(row, remaining, truncated))
        }
        Type::Record(row) if row.entries.len() > MAX_DISPLAY_ITEMS => {
            Type::Record(truncate_row(row, remaining, truncated))
        }
        Type::Index(idx) if matches!(&**idx, Index::List(_)) => {
            let Index::List(items) = &**idx else {
                unreachable!()
            };
            Type::Index(Box::new(Index::List(truncate_slice(
                items, remaining, truncated,
            ))))
        }
        other => other.map_children(&mut |t| truncate_type(t, remaining, truncated)),
    }
}
