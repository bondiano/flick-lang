//! Code completion inside `sql`, `sql scope`, and `sql order` blocks.

use flick_plugin::{Block, Compiler, Completion};

use super::hover::{CLAUSES, FUNCTIONS, option, parsed, row};
use super::parse::{self, E, Query, Tok};
use super::{BlockHeader, FragmentTables, declared_fragment_tables, parse_header};
use crate::shown::Shown;

/// What an editor may insert in a query: after `alias.` the columns of
/// its table, after `params.` the parameters the signature declares,
/// where a table goes the tables the module sees; elsewhere the aliases,
/// the clause words and the SQL functions.
pub fn complete(
    block: &Block,
    offset: u32,
    member: bool,
    compiler: &mut dyn Compiler,
) -> Vec<Completion> {
    let item = |label: &str, detail: Option<&str>| Completion {
        label: label.to_owned(),
        detail: detail.map(str::to_owned),
        documentation: None,
        snippet: None,
    };
    let toks = parse::tokens(block, block.body().rest());
    let before = toks.iter().rev().find(|t| t.span.end <= offset);
    // a query being written does not parse yet: its aliases are its words
    if parsed(block).is_some_and(|q| in_capture(&q, offset))
        || before.is_some_and(|t| t.text == "$")
    {
        return Vec::new();
    }
    let mut named = header_aliases(block);
    named.extend(written_aliases(&toks));
    if member {
        let Some(word) = before.filter(|t| t.span.end == offset) else {
            return Vec::new();
        };
        let binder = match parse_header(block).ok() {
            Some(BlockHeader::Query(Some(b))) => Some(b.text),
            _ => None,
        };
        if binder.as_deref() == Some(word.text.as_str()) {
            let declared = super::declared_types(block).unwrap_or_default();
            return declared.iter().map(|(l, t)| item(l, Some(t))).collect();
        }
        let Some((_, table, nullable)) = named.iter().rev().find(|(a, _, _)| *a == word.text)
        else {
            return Vec::new();
        };
        let cols = published(table, compiler).unwrap_or_default();
        return (cols.iter())
            .map(|(l, t)| {
                let t = if *nullable && !t.starts_with("Option ") {
                    option(t)
                } else {
                    t.clone()
                };
                item(l, Some(&t))
            })
            .collect();
    }
    // where a table goes, the tables the module sees
    let table = matches!(
        before.map(|t| t.text.as_str()),
        Some("in" | "insert_into" | "update" | "delete_from")
    );
    if table {
        return (compiler.published_names().iter())
            .map(|n| item(n, Some("sql table")))
            .collect();
    }
    let mut out: Vec<Completion> = Vec::new();
    for (alias, table, nullable) in &named {
        if !out.iter().any(|c| c.label == *alias) {
            let detail = published(table, compiler).map(|cols| row(&cols, *nullable));
            out.push(item(alias, detail.as_deref()));
        }
    }
    out.extend(CLAUSES.iter().map(|(w, d)| item(w, Some(d))));
    out.extend(FUNCTIONS.iter().map(|(w, d)| item(w, Some(d))));
    out
}

/// The aliases declared in the header or signature of a `sql scope` / `sql order`.
fn header_aliases(block: &Block) -> Vec<(String, String, bool)> {
    let Ok(BlockHeader::Fragment(kind, tables)) = parse_header(block) else {
        return Vec::new();
    };
    match tables {
        FragmentTables::Explicit(bindings) => bindings
            .into_iter()
            .map(|(alias, path, _)| {
                let table = path
                    .iter()
                    .map(|w| w.text.as_str())
                    .collect::<Vec<_>>()
                    .join(".");
                (alias.text, table, false)
            })
            .collect(),
        FragmentTables::FromSignature => declared_fragment_tables(block, kind)
            .unwrap_or_default()
            .into_iter()
            .map(|(alias, table)| (alias, table, false))
            .collect(),
        FragmentTables::Poly(_) => Vec::new(),
    }
}

/// The aliases the words of a query introduce: `from x in T`, `join x in
/// T`, `left_join x in T`, the table of a statement, and `excluded` inside
/// `insert_into … on_conflict … do_update`.
fn written_aliases(toks: &[Tok]) -> Vec<(String, String, bool)> {
    let path_at = |i: usize| {
        let mut words = Vec::new();
        let mut j = i;
        while let Some(t) = toks.get(j) {
            if !matches!(
                t.kind,
                flick_plugin::TokenKind::Ident | flick_plugin::TokenKind::Con
            ) {
                break;
            }
            words.push(t.text.as_str());
            if toks.get(j + 1).is_some_and(|d| d.text == ".") {
                j += 2;
            } else {
                break;
            }
        }
        words
    };
    let mut out = Vec::new();
    let has_do_update = toks.iter().any(|t| t.text == "do_update");
    for (i, t) in toks.iter().enumerate() {
        match t.text.as_str() {
            "from" | "join" | "left_join" | "join_some" => {
                let alias = toks
                    .get(i + 1)
                    .filter(|a| a.kind == flick_plugin::TokenKind::Ident);
                let inn = toks.get(i + 2).is_some_and(|n| n.text == "in");
                if let (Some(alias), true) = (alias, inn) {
                    let table = path_at(i + 3);
                    if !table.is_empty() {
                        out.push((alias.text.clone(), table.join("."), t.text == "left_join"));
                    }
                }
            }
            "insert_into" => {
                let table = path_at(i + 1);
                if let Some(last) = table.last() {
                    let joined = table.join(".");
                    out.push(((*last).to_owned(), joined.clone(), false));
                    if has_do_update {
                        out.push(("excluded".to_owned(), joined, false));
                    }
                }
            }
            "update" | "delete_from" => {
                let table = path_at(i + 1);
                if let Some(last) = table.last() {
                    out.push(((*last).to_owned(), table.join("."), false));
                }
            }
            _ => {}
        }
    }
    out
}

/// The columns of `table`, as its plugin published them.
fn published(table: &str, compiler: &mut dyn Compiler) -> Option<Vec<(String, String)>> {
    let data = compiler.published(table)?;
    let shown: Shown = Shown::from_bytes(&data)?;
    Some(
        (shown.columns.iter())
            .map(|c| {
                let ty = if c.nullable {
                    option(&c.ty)
                } else {
                    c.ty.clone()
                };
                (c.name.clone(), ty)
            })
            .collect(),
    )
}

/// Whether `offset` is in the code of a capture of `q`.
fn in_capture(q: &Query, offset: u32) -> bool {
    fn walk(e: &E, offset: u32) -> bool {
        match e {
            E::Capture { inner, .. } => inner.start <= offset && offset <= inner.end,
            E::FnCall { inner, args, .. } => {
                (inner.start <= offset && offset <= inner.end)
                    || args.iter().any(|a| walk(a, offset))
            }
            E::Sub(q) => in_capture(q, offset),
            E::Paren(inner, _) | E::Not(inner, _) | E::Neg(inner, _) => walk(inner, offset),
            E::Binary(_, l, r, _) => walk(l, offset) || walk(r, offset),
            E::Apply(_, args, _) => args.iter().any(|a| walk(a, offset)),
            E::Record(fields, _) => fields.iter().any(|(_, v)| walk(v, offset)),
            E::Case {
                branches, else_, ..
            } => {
                branches
                    .iter()
                    .any(|(c, v)| walk(c, offset) || walk(v, offset))
                    || else_.as_deref().is_some_and(|el| walk(el, offset))
            }
            E::Filter { agg, cond, .. } => walk(agg, offset) || walk(cond, offset),
            E::Over { func, spec, .. } => {
                walk(func, offset)
                    || spec.partition_by.iter().any(|p| walk(p, offset))
                    || spec.order_by.iter().any(|o| walk(o, offset))
            }
            E::Cte { body, .. } => walk(body, offset),
            E::Path(..) | E::Literal(_) | E::Unit(_) => false,
        }
    }
    (q.clauses.iter()).any(|c| c.items.iter().any(|e| walk(e, offset)))
}
