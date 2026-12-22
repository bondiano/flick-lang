//! Nested record update paths (`{ ...s; a.b.c = v }`) with sibling prefix
//! merging and source-order value checking.

use std::collections::HashMap;

use super::Checker;
use crate::diagnostics::suggest::closest_all;
use crate::diagnostics::{Diagnostic, codes};
use crate::source::Span;
use crate::syntax::cst::{Node, Token};
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Elem;
use crate::types::local_storage::is_storage_slot;
use crate::types::ty::{Norm, Row, Type};

/// Tracks every field path written in a record expression to detect exact
/// duplicates and overlapping parent/child updates (`FLICK-T014`).
#[derive(Default)]
pub(super) struct PathTracker {
    seen: Vec<Vec<String>>,
}

impl PathTracker {
    /// Records `path` if disjoint from earlier paths, or reports `FLICK-T014`
    /// and returns `false`.
    pub(super) fn record(
        &mut self,
        path: &[String],
        span: Span,
        checker: &mut Checker<'_>,
    ) -> bool {
        for prev in &self.seen {
            if prev.as_slice() == path {
                checker.duplicate_label(&path.join("."), span);
                return false;
            }
            if prev.starts_with(path) || path.starts_with(prev.as_slice()) {
                checker.error(
                    codes::T014,
                    span,
                    format!(
                        "conflicting record update path `{}` overlaps with `{}`",
                        path.join("."),
                        prev.join(".")
                    ),
                );
                return false;
            }
        }
        self.seen.push(path.to_vec());
        true
    }
}

/// Prefix tree of sibling updates sharing intermediate record projections.
#[derive(Default)]
struct UpdateTrie {
    leaves: Vec<(String, Type)>,
    branches: Vec<(String, UpdateTrie, Span)>,
}

impl UpdateTrie {
    fn insert(&mut self, path: &[String], ty: Type, span: Span) {
        let Some((head, tail)) = path.split_first() else {
            return;
        };
        if tail.is_empty() {
            self.leaves.push((head.clone(), ty));
            return;
        }
        if let Some((_, sub, _)) = self.branches.iter_mut().find(|(k, _, _)| k == head) {
            sub.insert(tail, ty, span);
        } else {
            let mut sub = UpdateTrie::default();
            sub.insert(tail, ty, span);
            self.branches.push((head.clone(), sub, span));
        }
    }
}

impl Checker<'_> {
    /// Checks a contiguous group of `RecordField` entries after a spread when
    /// at least one entry uses a dotted path. Value expressions are checked in
    /// exact source order; sibling paths sharing a prefix are merged into one
    /// nested overlay per intermediate record.
    pub(super) fn check_nested_field_group(
        &mut self,
        cur_ty: Type,
        group: &[(&Node, usize)],
        all_items: &[&Node],
        expected: Option<&Row>,
        seen: &mut PathTracker,
    ) -> Type {
        let mut prefix_types: HashMap<Vec<String>, Type> = HashMap::new();
        let mut prefix_ok: HashMap<Vec<String>, bool> = HashMap::new();
        let mut trie = UpdateTrie::default();

        for &(item, item_index) in group {
            let path_tokens = item.record_field_path();
            let Some(&first_tok) = path_tokens.first() else {
                continue;
            };
            let last_tok = *path_tokens.last().expect("non-empty path");
            let names: Vec<String> = path_tokens
                .iter()
                .map(|t| t.text(self.text).to_owned())
                .collect();
            let path_span = Span::new(self.file, first_tok.start, last_tok.end);
            let keep = seen.record(&names, path_span, self);
            let Some(value) = item.nodes().next() else {
                continue;
            };
            let overridden = all_items[item_index + 1..].iter().any(|later| {
                later.kind == K::RecordSpread
                    && later
                        .nodes()
                        .next()
                        .is_none_or(|operand| self.spread_may_supply(operand, &names[0]))
            });

            if names.len() == 1 {
                let name = &names[0];
                let contextual = (!overridden)
                    .then(|| expected.and_then(|row| row.get(name)))
                    .flatten()
                    .cloned();
                let ty = if let Some(exp) = contextual {
                    self.field_path.push(name.clone());
                    let actual = self.check_value(value, &exp);
                    self.field_path.pop();
                    actual
                } else {
                    self.infer(value)
                };
                #[cfg(feature = "ide")]
                self.note_field(
                    self.token_span(first_tok),
                    &Type::Record(Row::closed(vec![(Elem::Named(name.clone()), ty.clone())])),
                );
                if keep {
                    trie.insert(&names, ty, self.span(item));
                }
                continue;
            }

            let valid = self.walk_update_prefixes(
                &cur_ty,
                &path_tokens,
                &names,
                &mut prefix_types,
                &mut prefix_ok,
            );

            let contextual = (!overridden && valid)
                .then(|| self.expected_at_path(expected, &names))
                .flatten();
            let leaf_ty = if let Some(exp) = contextual {
                let mark = self.field_path.len();
                self.field_path.extend(names.iter().cloned());
                let actual = self.check_value(value, &exp);
                self.field_path.truncate(mark);
                actual
            } else {
                self.infer(value)
            };

            if valid {
                #[cfg(feature = "ide")]
                if let Some(leaf_parent) = prefix_types.get(&names[..names.len() - 1]) {
                    self.note_field(self.token_span(last_tok), leaf_parent);
                }
                if keep {
                    trie.insert(&names, leaf_ty, self.span(item));
                }
            }
        }

        let group_span = group
            .first()
            .zip(group.last())
            .map_or(Span::new(self.file, 0, 0), |(first, last)| {
                Span::new(self.file, first.0.range().0, last.0.range().1)
            });
        let mut extra_captures = Norm::default();
        let out = self.fold_update_trie(
            cur_ty,
            &mut Vec::new(),
            trie,
            &prefix_types,
            &mut extra_captures,
            group_span,
        );
        if extra_captures.entries.is_empty() && extra_captures.tails.is_empty() {
            out
        } else {
            self.data_value(&out, extra_captures)
        }
    }

    /// Walks every intermediate segment `names[0..names.len() - 1]`, caching
    /// each projected prefix type so sibling paths share one projection.
    fn walk_update_prefixes(
        &mut self,
        cur_ty: &Type,
        path_tokens: &[Token],
        names: &[String],
        prefix_types: &mut HashMap<Vec<String>, Type>,
        prefix_ok: &mut HashMap<Vec<String>, bool>,
    ) -> bool {
        for i in 0..names.len() - 1 {
            let prefix = names[..=i].to_vec();
            let parent_ty = if i == 0 {
                cur_ty.clone()
            } else {
                prefix_types
                    .get(&names[..i])
                    .cloned()
                    .unwrap_or(Type::Error)
            };
            let seg_tok = path_tokens[i];
            #[cfg(feature = "ide")]
            self.note_field(self.token_span(seg_tok), &parent_ty);

            let (proj_ty, ok) = if let Some(cached) = prefix_types.get(&prefix) {
                (
                    cached.clone(),
                    prefix_ok.get(&prefix).copied().unwrap_or(false),
                )
            } else {
                let (ty, ok) = self.project_update_segment(&parent_ty, seg_tok, &names[i + 1]);
                prefix_types.insert(prefix.clone(), ty.clone());
                prefix_ok.insert(prefix, ok);
                (ty, ok)
            };
            self.note_ir_value((seg_tok.start, seg_tok.end), &proj_ty);
            if !ok {
                return false;
            }
        }
        true
    }

    /// Projects an intermediate segment `seg_tok` of a dotted update path from
    /// `parent_ty`, verifying it exists and is a non-storage structural record.
    fn project_update_segment(
        &mut self,
        parent_ty: &Type,
        seg_tok: Token,
        next_seg: &str,
    ) -> (Type, bool) {
        let seg_name = seg_tok.text(self.text).to_owned();
        let seg_span = self.token_span(seg_tok);
        if matches!(self.store.resolve(parent_ty), Type::Error) {
            return (Type::Error, false);
        }
        if self.storage_shape(parent_ty).is_some() {
            self.error(
                codes::T003,
                seg_span,
                format!(
                    "nested record update path cannot update mutable storage field `{seg_name}`"
                ),
            );
            return (Type::Error, false);
        }
        if let Some(field_ty) = self.known_field(parent_ty, &seg_name) {
            if self.storage_shape(&field_ty).is_some() {
                self.error(
                    codes::T003,
                    seg_span,
                    format!(
                        "nested record update path cannot step into mutable storage field `{seg_name}`"
                    ),
                );
                return (Type::Error, false);
            }
            let bare = self.whnf(&field_ty);
            if !matches!(
                bare,
                Type::Record(_) | Type::Var(_) | Type::Skolem(_) | Type::Meta(_) | Type::Error
            ) {
                self.error(
                    codes::T003,
                    seg_span,
                    format!(
                        "cannot update nested field `{next_seg}`: `{seg_name}` has non-record type `{}`",
                        self.show(&field_ty)
                    ),
                );
                return (Type::Error, false);
            }
            return (field_ty, true);
        }
        // Check if `seg_name` is a storage slot inside a raw record row.
        if let Type::Record(row) = self.whnf(parent_ty)
            && row.get(&seg_name).is_some_and(is_storage_slot)
        {
            self.error(
                codes::T003,
                seg_span,
                format!(
                    "nested record update path cannot step into mutable storage field `{seg_name}`"
                ),
            );
            return (Type::Error, false);
        }
        let field = self.fresh();
        let rest = self.fresh();
        let shape = Type::Record(Row {
            entries: vec![(Elem::named(&seg_name), field.clone())],
            tail: Some(Box::new(rest)),
            ..Row::default()
        });
        if self.unify(&self.whnf(parent_ty), &shape).is_err() {
            let shown = self.show(parent_ty);
            self.diagnostics.push(
                Diagnostic::error(
                    codes::T003,
                    format!("`{shown}` has no field `{seg_name}`"),
                    seg_span,
                )
                .did_you_mean(seg_span, || {
                    let labels = self.labels(parent_ty);
                    closest_all(&seg_name, labels.iter().map(String::as_str))
                        .map(str::to_owned)
                        .collect::<Vec<_>>()
                }),
            );
            return (Type::Error, false);
        }
        (field, true)
    }

    fn expected_at_path(&self, expected: Option<&Row>, path: &[String]) -> Option<Type> {
        let mut ty = expected?.get(path.first()?)?.clone();
        for seg in &path[1..] {
            ty = self.known_field(&ty, seg).or_else(|| {
                let Type::Record(row) = self.whnf(&ty) else {
                    return None;
                };
                self.store.zonk_row(&row).get(seg).cloned()
            })?;
        }
        Some(ty)
    }

    fn fold_update_trie(
        &mut self,
        base_ty: Type,
        prefix: &mut Vec<String>,
        trie: UpdateTrie,
        prefix_types: &HashMap<Vec<String>, Type>,
        extra_captures: &mut Norm,
        span: Span,
    ) -> Type {
        let mut entries: Vec<(Elem, Type)> =
            Vec::with_capacity(trie.leaves.len() + trie.branches.len());
        for (name, ty) in trie.leaves {
            entries.push((Elem::Named(name), ty));
        }
        for (name, sub, branch_span) in trie.branches {
            prefix.push(name.clone());
            let sub_base = prefix_types
                .get(prefix.as_slice())
                .cloned()
                .unwrap_or(Type::Error);
            let updated = self.fold_update_trie(
                sub_base,
                prefix,
                sub,
                prefix_types,
                extra_captures,
                branch_span,
            );
            prefix.pop();
            entries.push((Elem::Named(name), updated));
        }
        if entries.is_empty() {
            return base_ty;
        }
        let right = Type::Record(Row::closed(entries));
        if let Some(known) = self.known_record_overlay(&base_ty, &right) {
            known
        } else {
            let (out, captures) = self.overlay_abstract(base_ty, right, span);
            extra_captures.entries.extend(captures.entries);
            extra_captures.tails.extend(captures.tails);
            out
        }
    }
}
