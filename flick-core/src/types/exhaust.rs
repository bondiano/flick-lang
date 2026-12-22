//! Exhaustiveness and redundancy of patterns, by the usefulness algorithm of
//! Maranget ("Warnings for pattern matching", 2007): a pattern is useful after
//! some rows when a value matches it but none of the rows. A `match` must
//! leave no value unmatched (the diagnostic shows one); an arm that is not
//! useful can never run. Guarded arms cover nothing, since the guard may fail.
//! Each column has the type of its values, when known: a constructor of a
//! GADT that builds no value of that type is not among its constructors.

mod fixes;
mod matrix;
#[cfg(test)]
mod tests;

use std::{iter, slice};

pub(super) use matrix::arity;
use matrix::{
    VariantRows, covers, distinct_heads, expand, labels, list_ctors, rebuild, rebuild_record,
    record_args, specialize, specialize_record,
};

use super::Checker;
use super::env::Form;
use super::gadt::columns::{Columns, Coverage};
use super::patterns::{Ctor, Pat};
use super::ty::Type;
use crate::diagnostics;
use crate::diagnostics::codes;
use crate::iface::{Entity, Namespace};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::patterns::clause_arity;

/// Limit the search for nested and open-ended witnesses independently of
/// the number of missing top-level variants.
const MISSING_SHOWN: usize = 8;

impl Checker<'_> {
    pub fn exhaustive(&mut self, node: &Node, arms: &[(Pat, bool, Span)], ty: &Type) {
        let rows: Vec<Vec<Pat>> = arms
            .iter()
            .filter(|(_, guarded, _)| !guarded)
            .map(|(pat, _, _)| vec![pat.clone()])
            .collect();
        let variants = VariantRows::new(&rows);
        let mut count = 0;
        let tys = slice::from_ref(ty);
        for (pat, guarded, span) in arms {
            let prior = &rows[..count];
            let matching: Option<Vec<Vec<Pat>>> = match (variants.as_ref(), pat) {
                (Some(index), Pat::Ctor(ctor @ Ctor::Variant { .. }, _)) => {
                    Some(index.matching(prior, ctor).cloned().collect())
                }
                _ => None,
            };
            let prior = matching.as_deref().unwrap_or(prior);
            if self
                .useful_at(prior, slice::from_ref(pat), tys, &Coverage::new(self))
                .is_none()
            {
                let message = if self
                    .useful_at(&[], slice::from_ref(pat), tys, &Coverage::new(self))
                    .is_none()
                {
                    "this arm is never reached: no value of the matched type is built so"
                } else {
                    "this arm is never reached: the arms above match every value it matches"
                };
                self.warning(codes::T010, *span, message);
            }
            if !guarded {
                count += 1;
            }
        }
        let clause = node.kind == K::ClauseFunExpr;
        let arity = if clause { clause_arity(node) } else { 1 };
        let Some(witness) = self.useful_at(&rows, &[Pat::Wild], tys, &Coverage::new(self)) else {
            return;
        };
        let first = self.show_arm(&witness[0], arity);
        let start = node.range().0;
        let (span, subject) = if clause {
            let keyword = node
                .child_tokens()
                .next()
                .map_or_else(|| self.span(node), |t| self.token_span(t));
            (keyword, "function clauses do not cover every input")
        } else {
            // A missing subject is an empty recovery node with range 0..0.
            let end = node
                .nodes()
                .next()
                .map_or(start, |s| s.range().1.max(start));
            (
                Span::new(self.file, start, end),
                "`match` does not cover every value",
            )
        };
        let message = format!("{subject}: `{first}` is not matched");
        self.diagnostics.push(
            diagnostics::Diagnostic::error(codes::T009, message, span).with_fix(|| {
                let (missing, complete) = self.arm_patterns(rows, arms, ty, arity);
                let title = match &missing[..] {
                    _ if !complete => format!("add the first {} missing arms", missing.len()),
                    [one] => format!("add an arm `| {one} -> todo`"),
                    _ => "add the missing arms".to_owned(),
                };
                (
                    title,
                    self.missing_arms(node, &missing).into_iter().collect(),
                )
            }),
        );
    }

    fn show_arm(&self, pattern: &Pat, arity: usize) -> String {
        match pattern {
            Pat::Ctor(Ctor::Tuple(_), args) if arity > 1 => self.show_pats(args),
            Pat::Wild if arity > 1 => vec!["_"; arity].join(", "),
            p => self.show_pat(p, false),
        }
    }

    /// A handful of patterns `rows` miss, each the first one the rows before
    /// miss, and whether they are all of them.
    pub(super) fn missing_patterns(&self, rows: Vec<Vec<Pat>>) -> (Vec<String>, bool) {
        self.missing_at(rows, &[], 1)
    }

    fn missing_at(
        &self,
        mut rows: Vec<Vec<Pat>>,
        tys: &[Type],
        arity: usize,
    ) -> (Vec<String>, bool) {
        let mut missing = Vec::new();
        while let Some(mut witness) = self.useful_at(&rows, &[Pat::Wild], tys, &Coverage::new(self))
        {
            if missing.len() == MISSING_SHOWN {
                return (missing, false);
            }
            // Beyond the longest exact list, one rest pattern covers all
            // remaining lengths. Keep the concrete example in the diagnostic.
            if !tys.is_empty()
                && let Pat::Ctor(ctor @ Ctor::List(_), args) = &mut witness[0]
                && rows
                    .iter()
                    .all(|row| matches!(row[0], Pat::Ctor(Ctor::List(n), _) if n < args.len()))
            {
                *ctor = Ctor::ListRest(args.len());
            }
            missing.push(self.show_arm(&witness[0], arity));
            rows.push(witness);
        }
        (missing, true)
    }

    /// Whether `pat` matches every value of its type.
    pub fn covers_all(&self, pat: &Pat) -> bool {
        self.useful(&[vec![pat.clone()]], &[Pat::Wild]).is_none()
    }

    /// A value vector that matches `v` but no row; `None` if there is none.
    pub(super) fn useful(&self, rows: &[Vec<Pat>], v: &[Pat]) -> Option<Vec<Pat>> {
        self.useful_at(rows, v, &[], &Coverage::new(self))
    }

    /// [`Self::useful`] where the columns have the types `tys`, as far as
    /// they are known.
    pub(super) fn useful_at(
        &self,
        rows: &[Vec<Pat>],
        v: &[Pat],
        tys: &[Type],
        facts: &Coverage,
    ) -> Option<Vec<Pat>> {
        let Some((first, rest)) = v.split_first() else {
            return rows.is_empty().then(Vec::new);
        };
        let (ty, tys) = tys
            .split_first()
            .map_or((&Type::Error, &[][..]), |(t, r)| (t, r));
        let expanded = rows
            .iter()
            .any(|row| matches!(&row[0], Pat::Or(_)))
            .then(|| rows.iter().flat_map(|r| expand(r)).collect::<Vec<_>>());
        let rows = expanded.as_deref().unwrap_or(rows);
        match first {
            Pat::Or(alternatives) => alternatives.iter().find_map(|alt| {
                let v: Vec<Pat> = iter::once(alt.clone())
                    .chain(rest.iter().cloned())
                    .collect();
                let tys: Vec<Type> = iter::once(ty.clone()).chain(tys.iter().cloned()).collect();
                self.useful_at(rows, &v, &tys, facts)
            }),
            Pat::Ctor(Ctor::ListRest(m), args) => {
                let heads = rows.iter().filter_map(|r| match &r[0] {
                    Pat::Ctor(c, _) => Some(c),
                    _ => None,
                });
                let all = list_ctors(heads.chain(iter::once(&Ctor::ListRest(*m))))?;
                all.iter()
                    .filter(|(c, _)| covers(&Ctor::ListRest(*m), c))
                    .find_map(|(ctor, arity)| {
                        let specialized = specialize(rows, ctor, *arity);
                        let v: Vec<Pat> = args
                            .iter()
                            .cloned()
                            .chain(iter::repeat_n(Pat::Wild, arity - m))
                            .chain(rest.iter().cloned())
                            .collect();
                        let columns = self.columns_after(ctor, ty, *arity, tys, facts)?;
                        let witness =
                            self.useful_at(&specialized, &v, &columns.types, &columns.facts)?;
                        Some(rebuild(ctor, witness, *arity))
                    })
            }
            Pat::Ctor(ctor, args) => {
                let specialized = specialize(rows, ctor, args.len());
                let v: Vec<Pat> = args.iter().chain(rest).cloned().collect();
                let columns = self.columns_after(ctor, ty, args.len(), tys, facts)?;
                let witness = self.useful_at(&specialized, &v, &columns.types, &columns.facts)?;
                Some(rebuild(ctor, witness, args.len()))
            }
            Pat::Record(fields) => {
                let labels = labels(rows, Some(fields));
                let specialized = specialize_record(rows, &labels);
                let v: Vec<Pat> = record_args(first, &labels)
                    .into_iter()
                    .chain(rest.iter().cloned())
                    .collect();
                let tys: Vec<Type> = self
                    .record_field_types(ty, &labels)
                    .into_iter()
                    .chain(tys.iter().cloned())
                    .collect();
                let witness = self.useful_at(&specialized, &v, &tys, facts)?;
                Some(rebuild_record(&labels, witness))
            }
            Pat::Wild => self.useful_wild(rows, rest, ty, tys, facts),
        }
    }

    fn useful_wild(
        &self,
        rows: &[Vec<Pat>],
        rest: &[Pat],
        ty: &Type,
        tys: &[Type],
        facts: &Coverage,
    ) -> Option<Vec<Pat>> {
        if rows.iter().any(|row| matches!(&row[0], Pat::Record(_))) {
            let labels = labels(rows, None);
            let specialized = specialize_record(rows, &labels);
            let v: Vec<Pat> = labels
                .iter()
                .map(|_| Pat::Wild)
                .chain(rest.iter().cloned())
                .collect();
            let tys: Vec<Type> = self
                .record_field_types(ty, &labels)
                .into_iter()
                .chain(tys.iter().cloned())
                .collect();
            let witness = self.useful_at(&specialized, &v, &tys, facts)?;
            return Some(rebuild_record(&labels, witness));
        }
        let variants = VariantRows::new(rows);
        let seen = variants
            .as_ref()
            .map_or_else(|| distinct_heads(rows), |index| index.seen().to_vec());
        let all = seen.first().and_then(|c| {
            let all = list_ctors(seen.iter().copied()).or_else(|| self.constructors(c, ty))?;
            // the constructors that build values of the column's type
            Some(
                all.into_iter()
                    .filter(|(c, arity)| self.columns_after(c, ty, *arity, &[], facts).is_some())
                    .collect::<Vec<_>>(),
            )
        });
        let covered = |c: &Ctor| {
            variants.as_ref().map_or_else(
                || seen.iter().any(|s| covers(s, c)),
                |index| index.contains(c),
            )
        };
        if let Some(all) = &all
            && all.iter().all(|(c, _)| covered(c))
        {
            return all.iter().find_map(|(ctor, arity)| {
                let specialized = match &variants {
                    Some(index) => specialize(index.matching(rows, ctor), ctor, *arity),
                    None => specialize(rows, ctor, *arity),
                };
                let v: Vec<Pat> = iter::repeat_n(Pat::Wild, *arity)
                    .chain(rest.iter().cloned())
                    .collect();
                let columns = self.columns_after(ctor, ty, *arity, tys, facts)?;
                let witness = self.useful_at(&specialized, &v, &columns.types, &columns.facts)?;
                Some(rebuild(ctor, witness, *arity))
            });
        }
        let defaults: Vec<Vec<Pat>> = rows
            .iter()
            .filter(|r| r[0] == Pat::Wild)
            .map(|r| r[1..].to_vec())
            .collect();
        if let Some(all) = &all {
            // A constructor no row names is left to the rows with a wildcard,
            // under what it tells the other columns. Nearly all tell nothing,
            // so columns that came out the same are not tried again.
            let mut tried: Vec<Columns> = Vec::new();
            for (ctor, arity) in all.iter().filter(|(c, _)| !covered(c)) {
                let Some(mut columns) = self.columns_after(ctor, ty, *arity, tys, facts) else {
                    continue;
                };
                columns.types = columns.types.split_off(*arity);
                if tried.contains(&columns) {
                    continue;
                }
                if let Some(witness) =
                    self.useful_at(&defaults, rest, &columns.types, &columns.facts)
                {
                    let missing = Pat::Ctor(ctor.clone(), vec![Pat::Wild; *arity]);
                    return Some(iter::once(missing).chain(witness).collect());
                }
                tried.push(columns);
            }
            return None;
        }
        let witness = self.useful_at(&defaults, rest, tys, facts)?;
        let missing = match seen.first() {
            Some(Ctor::List(_)) => {
                let n = (0..=seen.len())
                    .find(|n| !seen.contains(&&Ctor::List(*n)))
                    .expect("one of n + 1 lengths is free");
                Pat::Ctor(Ctor::List(n), vec![Pat::Wild; n])
            }
            _ => Pat::Wild,
        };
        Some(iter::once(missing).chain(witness).collect())
    }

    /// The types of the record fields named by `labels` on `ty`, walking
    /// aliases, qualifiers, and row tails; any label not present on `ty`
    /// falls back to `Type::Error`.
    fn record_field_types(&self, ty: &Type, labels: &[String]) -> Vec<Type> {
        let mut found: Vec<Option<Type>> = vec![None; labels.len()];
        let mut remaining = labels.len();
        let mut cur = self.whnf(ty);
        while remaining > 0 {
            let (Type::Record(row) | Type::Row(row)) = cur else {
                break;
            };
            for (slot, label) in found.iter_mut().zip(labels) {
                if slot.is_none()
                    && let Some(field) = row.get(label.as_str())
                {
                    *slot = Some(field.clone());
                    remaining -= 1;
                }
            }
            match row.tail {
                Some(tail) => cur = self.whnf(&tail),
                None => break,
            }
        }
        found
            .into_iter()
            .map(|ty| ty.unwrap_or(Type::Error))
            .collect()
    }

    /// Every constructor of the type `ctor` belongs to, or of the errors of
    /// the column's type `ty`, with arities; `None` for infinitely many
    /// (lists, literals) or an unknown set.
    fn constructors(&self, ctor: &Ctor, ty: &Type) -> Option<Vec<(Ctor, usize)>> {
        match ctor {
            Ctor::Bool(_) => Some(vec![(Ctor::Bool(false), 0), (Ctor::Bool(true), 0)]),
            Ctor::Unit => Some(vec![(Ctor::Unit, 0)]),
            Ctor::Tuple(n) => Some(vec![(Ctor::Tuple(*n), *n)]),
            Ctor::List(_) | Ctor::ListRest(_) | Ctor::Literal(_) => None,
            Ctor::Variant { .. } if let Some(row) = self.errors_row(ty) => {
                self.row_constructors(&row)
            }
            Ctor::Variant { module, ty, .. } => {
                let names = match &self.env.type_def(module, ty)?.form {
                    Form::Adt { constructors, .. } => constructors.clone(),
                    Form::Error => vec![ty.clone()],
                    _ => return None,
                };
                Some(
                    names
                        .into_iter()
                        .map(|name| {
                            let entity = Entity {
                                module: module.clone(),
                                namespace: Namespace::Constructor,
                                name: name.clone(),
                            };
                            let arity = self.env.value(&entity).map_or(0, arity);
                            let ctor = Ctor::Variant {
                                module: module.clone(),
                                ty: ty.clone(),
                                name,
                            };
                            (ctor, arity)
                        })
                        .collect(),
                )
            }
        }
    }

    pub(super) fn show_pat(&self, pat: &Pat, nested: bool) -> String {
        let wrap = |s: String, args: bool| if nested && args { format!("({s})") } else { s };
        match pat {
            Pat::Wild | Pat::Or(_) => "_".to_owned(),
            Pat::Ctor(Ctor::Variant { module, name, .. }, args) => {
                let mut s = self.written_constructor(module, name);
                for arg in args {
                    s.push(' ');
                    s.push_str(&self.show_pat(arg, true));
                }
                wrap(s, !args.is_empty())
            }
            Pat::Ctor(Ctor::Bool(b), _) => b.to_string(),
            Pat::Ctor(Ctor::Unit, _) => "()".to_owned(),
            Pat::Ctor(Ctor::Literal(text), _) => text.clone(),
            Pat::Ctor(Ctor::Tuple(_), args) => format!("({})", self.show_pats(args)),
            Pat::Ctor(Ctor::List(_), args) => format!("[{}]", self.show_pats(args)),
            Pat::Ctor(Ctor::ListRest(_), args) if args.is_empty() => "[..._]".to_owned(),
            Pat::Ctor(Ctor::ListRest(_), args) => format!("[{}, ..._]", self.show_pats(args)),
            Pat::Record(fields) => {
                let shown: Vec<String> = fields
                    .iter()
                    .filter(|(_, p)| *p != Pat::Wild)
                    .map(|(l, p)| format!("{l} = {}", self.show_pat(p, false)))
                    .collect();
                if shown.is_empty() {
                    "_".to_owned()
                } else {
                    format!("{{ {} }}", shown.join("; "))
                }
            }
        }
    }

    fn show_pats(&self, pats: &[Pat]) -> String {
        pats.iter()
            .map(|p| self.show_pat(p, false))
            .collect::<Vec<_>>()
            .join(", ")
    }
}
