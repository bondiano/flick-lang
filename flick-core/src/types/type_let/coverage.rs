//! Whether the patterns of a type-level `match` cover their kind. A kind
//! with a finite set of constructors (the members of a `kind`, `0` and
//! `Succ` of `Nat`, `[]` and `Cons` of a list, a tuple) is covered when each
//! constructor is, field by field; numbers of `Int`, characters, symbols,
//! types and functions need a pattern that matches anything.

use std::{iter, slice};

use crate::types::Checker;
use crate::types::env::Form;
use crate::types::kinds::Kind;
use crate::types::ty::{Ctor, Pat};

/// One row of patterns, a column for each value matched.
type Row = Vec<Pat>;

impl Checker<'_> {
    /// An index of kind `kind` that none of `pats` matches, written as a
    /// pattern, if there is one.
    pub(super) fn uncovered(&mut self, pats: &[Pat], kind: &Kind) -> Option<String> {
        let rows = pats.iter().map(|p| vec![p.clone()]).collect();
        self.index_missing(rows, slice::from_ref(kind))
            .map(|mut w| w.remove(0))
    }

    /// Values, one for each column, that no row matches.
    fn index_missing(&mut self, rows: Vec<Row>, kinds: &[Kind]) -> Option<Vec<String>> {
        let Some((first, rest)) = kinds.split_first() else {
            return rows.is_empty().then(Vec::new);
        };
        if rows.is_empty() {
            return Some(vec!["_".to_owned(); kinds.len()]);
        }
        let rows = expand_or(rows);
        let present: Vec<&Ctor> = rows
            .iter()
            .filter_map(|r| match &r[0] {
                Pat::Con(c, _) => Some(c),
                _ => None,
            })
            .collect();
        let signature = self.index_signature(first);
        if let Some(all) = &signature
            && all.iter().all(|(c, _)| present.contains(&c))
        {
            for (ctor, fields) in all {
                let specialized = rows
                    .iter()
                    .filter_map(|r| specialize(r, ctor, fields.len()))
                    .collect();
                let columns: Vec<Kind> = fields.iter().chain(rest).cloned().collect();
                if let Some(mut found) = self.index_missing(specialized, &columns) {
                    let args: Vec<String> = found.drain(..fields.len()).collect();
                    found.insert(0, show(ctor, &args));
                    return Some(found);
                }
            }
            return None;
        }
        // a constructor no row names, or any value when there are infinitely many
        let default: Vec<Row> = rows
            .iter()
            .filter(|r| matches!(r[0], Pat::Any | Pat::Var))
            .map(|r| r[1..].to_vec())
            .collect();
        let mut found = self.index_missing(default, rest)?;
        let head = signature
            .iter()
            .flatten()
            .find(|(c, _)| !present.contains(&c))
            .map_or_else(
                || "_".to_owned(),
                |(c, fields)| show(c, &vec!["_".to_owned(); fields.len()]),
            );
        found.insert(0, head);
        Some(found)
    }

    /// Every constructor of `kind`, with the kinds of its fields, or `None`
    /// when they are infinitely many.
    fn index_signature(&mut self, kind: &Kind) -> Option<Vec<(Ctor, Vec<Kind>)>> {
        let kind = self.kinds.resolve(kind);
        Some(match &kind {
            Kind::Nat => vec![(Ctor::Zero, Vec::new()), (Ctor::Succ, vec![Kind::Nat])],
            Kind::List(element) => vec![
                (Ctor::Nil, Vec::new()),
                (Ctor::Cons, vec![(**element).clone(), kind.clone()]),
            ],
            Kind::Tuple(parts) => vec![(Ctor::Tuple(parts.len()), parts.clone())],
            Kind::Named { .. } | Kind::App(..) => {
                let Kind::Named { module, name } = kind.spine().0.clone() else {
                    return None;
                };
                let Some(Form::Kind { members, .. }) =
                    self.env.type_def(&module, &name).map(|d| d.form.clone())
                else {
                    return None;
                };
                members
                    .into_iter()
                    .map(|member| {
                        let fields = self.member_fields(&module, &member, &kind);
                        (
                            Ctor::Member {
                                module: module.clone(),
                                name: member,
                            },
                            fields,
                        )
                    })
                    .collect()
            }
            _ => return None,
        })
    }

    /// The kinds of the fields of a member of `kind`.
    fn member_fields(&mut self, module: &str, member: &str, kind: &Kind) -> Vec<Kind> {
        let declared = match self.env.type_def(module, member) {
            Some(def) => match &def.form {
                Form::Kind {
                    member: Some(own), ..
                } => own.clone(),
                _ => def.kind.clone(),
            },
            None => return Vec::new(),
        };
        let mut rest = self.kinds.instantiate(&declared);
        let mut fields = Vec::new();
        while let Kind::Arrow(from, to) | Kind::Fun(from, to) = self.kinds.resolve(&rest) {
            fields.push(*from);
            rest = *to;
        }
        let _ = self.kinds.unify(&rest, kind);
        fields
    }
}

/// The rows an or-pattern in the first column stands for.
fn expand_or(rows: Vec<Row>) -> Vec<Row> {
    let mut out = Vec::new();
    for row in rows {
        if let Pat::Or(alternatives) = &row[0] {
            let alternatives = alternatives
                .iter()
                .map(|alt| {
                    iter::once(alt.clone())
                        .chain(row[1..].iter().cloned())
                        .collect()
                })
                .collect();
            out.extend(expand_or(alternatives));
        } else {
            out.push(row);
        }
    }
    out
}

/// The row for values built with `ctor`, its fields as columns of their
/// own; `None` when the row's first pattern is another constructor.
fn specialize(row: &Row, ctor: &Ctor, arity: usize) -> Option<Row> {
    let fields = match &row[0] {
        Pat::Any | Pat::Var => vec![Pat::Any; arity],
        Pat::Con(c, fields) if c == ctor => fields.clone(),
        _ => return None,
    };
    Some(fields.into_iter().chain(row[1..].iter().cloned()).collect())
}

/// A value built with `ctor` from `args`, as a pattern would spell it.
fn show(ctor: &Ctor, args: &[String]) -> String {
    let atom = |a: &String| {
        if a.contains(' ') && !a.starts_with(['[', '(']) {
            format!("({a})")
        } else {
            a.clone()
        }
    };
    let applied = |name: &str| {
        iter::once(name.to_owned())
            .chain(args.iter().map(atom))
            .collect::<Vec<_>>()
            .join(" ")
    };
    match ctor {
        Ctor::Member { name, .. } | Ctor::Type { name, .. } => applied(name),
        Ctor::Zero => "0".to_owned(),
        Ctor::Succ => applied("Succ"),
        Ctor::Nil => "[]".to_owned(),
        Ctor::Cons => format!("[{}, ...{}]", args[0], args[1]),
        Ctor::Tuple(_) => format!("({})", args.join(", ")),
        Ctor::Lit(lit) => lit.to_string(),
        Ctor::Let { .. } => "_".to_owned(),
    }
}
