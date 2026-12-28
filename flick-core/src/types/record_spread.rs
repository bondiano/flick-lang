//! Right-biased composition of structural records.

use std::collections::HashSet;
use std::slice;

use super::Checker;
use super::lang::Lang;
use super::ty::{Row, Type, without};
use crate::diagnostics::codes;
use crate::iface::Namespace;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Elem;

mod nested;
use nested::PathTracker;

impl Checker<'_> {
    /// The exact result when the right-hand side has no unknown labels.
    #[inline(never)]
    pub(in crate::types) fn known_record_overlay(&self, left: &Type, right: &Type) -> Option<Type> {
        let original_right = right;
        let (left, left_captures) = self.whnf_captured(left);
        let (right, right_captures) = self.whnf_captured(right);
        let (Type::Record(left), Type::Record(right)) = (left, right) else {
            return None;
        };
        let right = self.store.zonk_row(&right);
        if right.tail.is_some() {
            if left.entries.is_empty() && left.tail.is_none() {
                return Some(original_right.clone());
            }
            return None;
        }
        let left = self.store.zonk_row(&left);
        let mut labels = Vec::with_capacity(right.entries.len());
        for (label, _) in &right.entries {
            if left.get(label).is_none() {
                labels.push(label.clone());
            }
        }
        let mut entries = Vec::with_capacity(left.entries.len() + right.entries.len());
        let mut optional = Vec::new();
        let Row {
            entries: left_entries,
            tail: left_tail,
            optional: left_optional,
            ..
        } = left;
        let Row {
            entries: right_entries,
            optional: right_optional,
            ..
        } = right;
        let left_opt = left_optional.as_deref().map_or(&[][..], Vec::as_slice);
        let right_opt = right_optional.as_deref().map_or(&[][..], Vec::as_slice);
        for (label, ty) in left_entries {
            if right_entries.iter().any(|(l, _)| l == &label) {
                continue;
            }
            if left_opt.binary_search(&label).is_ok() {
                optional.push(label.clone());
            }
            let ty = match left_captures.as_ref() {
                Some(captures) => self.data_field(&ty, captures),
                None => ty,
            };
            entries.push((label, ty));
        }
        for (label, ty) in right_entries {
            if right_opt.binary_search(&label).is_ok() {
                optional.push(label.clone());
            }
            let ty = match right_captures.as_ref() {
                Some(captures) => self.data_field(&ty, captures),
                None => ty,
            };
            entries.push((label, ty));
        }
        Row::sort_entries(&mut entries);
        let record = Type::Record(Row {
            entries,
            // An explicit left label is already outside its remaining row.
            tail: left_tail.map(|tail| {
                if labels.is_empty() {
                    tail
                } else {
                    Box::new(without(*tail, &labels))
                }
            }),
            optional: Row::box_optional(optional),
            ..Row::default()
        });
        if matches!(&record, Type::Record(row) if row.tail.is_some())
            && let Some(captures) = left_captures
        {
            return Some(Type::Bounded {
                ty: Box::new(record),
                captures: Box::new(captures),
            });
        }
        Some(record)
    }

    fn overlay_type(&mut self, left: Type, right: Type, span: Span) -> Type {
        if let Some(known) = self.known_record_overlay(&left, &right) {
            return known;
        }
        let (out, captures) = self.overlay_abstract(left, right, span);
        self.data_value(&out, captures)
    }

    pub(super) fn overlay_abstract(
        &mut self,
        left: Type,
        right: Type,
        span: Span,
    ) -> (Type, super::ty::Norm) {
        let out = self.fresh();
        let mut captures = self.captures_of(&left);
        let right_captures = self.captures_of(&right);
        captures.entries.extend(right_captures.entries);
        captures.tails.extend(right_captures.tails);
        self.want(
            Type::apps(Type::lang(Lang::Overlay), [left, right, out.clone()]),
            span,
        );
        (out, captures)
    }

    fn validate_plain_spread(&mut self, node: &Node, value: Type) -> Type {
        let bare = self.whnf(&value);
        if matches!(
            bare,
            Type::Record(_) | Type::Var(_) | Type::Skolem(_) | Type::Meta(_) | Type::Error
        ) {
            value
        } else {
            self.error(
                codes::T003,
                self.span(node),
                format!(
                    "record spread requires a structural record, found `{}`",
                    self.show(&value)
                ),
            );
            Type::Error
        }
    }

    fn spread_operand(&mut self, node: &Node) -> Type {
        let value = self.infer(node);
        if self.storage_shape(&value).is_some() {
            self.error(
                codes::T003,
                self.span(node),
                "mutable record spread requires a single leading `...source` operand",
            );
            return Type::Error;
        }
        self.validate_plain_spread(node, value)
    }

    #[inline(never)]
    pub(super) fn spread_record(&mut self, node: &Node, expected: Option<&Row>) -> Type {
        let items: Vec<&Node> = node.nodes().collect();
        let mut leading_spread: Option<Type> = None;
        if let Some(first) = items.first().copied()
            && first.kind == K::RecordSpread
            && let Some(operand) = first.nodes().next()
        {
            let value = self.infer_field_receiver(operand);
            if let Some(shape) = self.storage_shape(&value) {
                return self.finish_storage_spread(node, &items, operand, &value, &shape, None);
            }
            let value = self.instantiate_default_spread_base(operand, value, &items, expected);
            leading_spread = Some(self.validate_plain_spread(operand, value));
        }
        let mut result: Option<Type> = None;
        let mut seen = PathTracker::default();
        let mut index = 0;
        while index < items.len() {
            let item = items[index];
            if item.kind == K::RecordSpread {
                let next = if index == 0
                    && let Some(value) = leading_spread.take()
                {
                    value
                } else {
                    item.nodes()
                        .next()
                        .map_or(Type::Error, |operand| self.spread_operand(operand))
                };
                result = Some(match result {
                    Some(previous) => self.overlay_type(previous, next, self.span(item)),
                    None => next,
                });
                index += 1;
                continue;
            }
            if item.kind != K::RecordField {
                index += 1;
                continue;
            }
            let group_start = index;
            while index < items.len() && items[index].kind == K::RecordField {
                index += 1;
            }
            let group: Vec<(&Node, usize)> = items[group_start..index]
                .iter()
                .enumerate()
                .map(|(offset, &field)| (field, group_start + offset))
                .collect();
            let has_dotted = group
                .iter()
                .any(|(field, _)| field.is_dotted_record_field());
            if has_dotted && let Some(cur_ty) = result {
                result = Some(
                    self.check_nested_field_group(cur_ty, &group, &items, expected, &mut seen),
                );
                continue;
            }
            for &(field, field_index) in &group {
                if let Some(next) = self.check_plain_spread_field(
                    field,
                    &items[field_index + 1..],
                    expected,
                    &mut seen,
                ) {
                    result = Some(match result {
                        Some(previous) => self.overlay_type(previous, next, self.span(field)),
                        None => next,
                    });
                }
            }
        }
        let mut result = result.unwrap_or_else(|| Type::Record(Row::default()));
        if items.len() == 1 && items[0].kind == K::RecordSpread {
            result = self.overlay_type(Type::Record(Row::default()), result, self.span(node));
        }
        self.solve_classes(false);
        let result = self.zonk(&result);
        let result = self.fill_spread_optional_fields(node, result, expected);
        if expected.is_some() {
            result
        } else {
            let captures = self.captures_of(&result);
            self.data_value(&self.whnf(&result), captures)
        }
    }

    fn fill_spread_optional_fields(
        &mut self,
        node: &Node,
        result: Type,
        expected: Option<&Row>,
    ) -> Type {
        let Some(exp_row) = expected else {
            return result;
        };
        if !exp_row.has_optional() {
            return result;
        }
        let (Type::Record(res_row), res_captures) = self.whnf_captured(&result) else {
            return result;
        };
        if res_row.tail.is_some() {
            return result;
        }
        let mut omitted_labels = Vec::new();
        let mut omitted_entries = Vec::new();
        for (label, ty) in &exp_row.entries {
            if exp_row.is_optional(label) && res_row.get(label).is_none() {
                omitted_labels.push(label.to_string());
                omitted_entries.push((label.clone(), ty.clone()));
            }
        }
        if omitted_labels.is_empty() {
            return result;
        }
        self.typing
            .omitted_optional_fields
            .insert(node.range(), omitted_labels);
        let mut merged = res_row.entries;
        merged.extend(omitted_entries);
        let mut opt: Vec<Elem> = res_row.optional.map_or_else(Vec::new, |v| *v);
        opt.extend(exp_row.optional_slice().iter().cloned());
        Row::sort_entries(&mut merged);
        let filled = Type::Record(Row {
            entries: merged,
            tail: None,
            optional: Row::box_optional(opt),
            ..Row::default()
        });
        match res_captures {
            Some(captures) => Type::Bounded {
                ty: Box::new(filled),
                captures: Box::new(captures),
            },
            None => filled,
        }
    }

    fn check_plain_spread_field(
        &mut self,
        field: &Node,
        later_items: &[&Node],
        expected: Option<&Row>,
        seen: &mut PathTracker,
    ) -> Option<Type> {
        let path = field.record_field_path();
        let &label = path.first()?;
        if path.len() > 1 {
            let joined: Vec<&str> = path.iter().map(|t| t.text(self.text)).collect();
            let span = Span::new(
                self.file,
                label.start,
                path.last().expect("non-empty path").end,
            );
            self.error(
                codes::T003,
                span,
                format!(
                    "nested record update path `{}` requires a preceding `...base` spread",
                    joined.join(".")
                ),
            );
            if let Some(value) = field.nodes().next() {
                let _ = self.infer(value);
            }
            return None;
        }
        let name = label.text(self.text).to_owned();
        let _ = seen.record(slice::from_ref(&name), self.token_span(label), self);
        let value = field.nodes().next()?;
        let overridden = later_items.iter().any(|later| {
            later.kind == K::RecordSpread
                && later
                    .nodes()
                    .next()
                    .is_none_or(|operand| self.spread_may_supply(operand, &name))
        });
        let contextual = (!overridden)
            .then(|| expected.and_then(|row| row.get(&name)))
            .flatten();
        let ty = if let Some(expected) = contextual {
            self.field_path.push(name.clone());
            let actual = self.check_value(value, expected);
            self.field_path.pop();
            actual
        } else {
            self.infer(value)
        };
        #[cfg(feature = "ide")]
        self.note_field(
            self.token_span(label),
            &Type::Record(Row::closed(vec![(Elem::Named(name.clone()), ty.clone())])),
        );
        Some(Type::Record(Row::closed(vec![(Elem::Named(name), ty)])))
    }

    /// When a single leading spread operand has an unresolved `Default ?a`
    /// constraint (e.g. `{ ...default; host = "localhost"; port = 8080 }`)
    /// checked against a known closed record type, instantiates `?a` to the
    /// sub-record of expected fields not completely replaced by top-level
    /// field assignments.
    fn instantiate_default_spread_base(
        &mut self,
        operand: &Node,
        value: Type,
        items: &[&Node],
        expected: Option<&Row>,
    ) -> Type {
        let Some(exp_row) = expected else {
            return value;
        };
        let (bare, _) = self.whnf_captured(&value);
        if exp_row.tail.is_none()
            && !items[1..].iter().any(|item| item.kind == K::RecordSpread)
            && let Some(meta_id) = bare.inference_meta_root()
        {
            let has_default = self.classes.wanted.iter().any(|w| {
                super::classes::args_of(&w.constraint, Lang::DefaultClass).is_some_and(|args| {
                    matches!(
                        args.as_slice(),
                        [arg] if self.whnf_captured(arg).0.inference_meta_root() == Some(meta_id)
                    )
                })
            });
            if has_default {
                let mut replaced = HashSet::new();
                for &item in &items[1..] {
                    if item.kind == K::RecordField {
                        let path = item.record_field_path();
                        if path.len() == 1 {
                            replaced.insert(path[0].text(self.text));
                        }
                    }
                }
                let entries: Vec<(Elem, Type)> = exp_row
                    .entries
                    .iter()
                    .filter(|(label, _)| label.name().is_none_or(|name| !replaced.contains(name)))
                    .cloned()
                    .collect();
                let optional: Vec<Elem> = exp_row
                    .optional_slice()
                    .iter()
                    .filter(|label| label.name().is_none_or(|name| !replaced.contains(name)))
                    .cloned()
                    .collect();
                let target = Type::Record(Row {
                    entries,
                    tail: None,
                    optional: Row::box_optional(optional),
                    ..Row::default()
                });
                if self.unify(&bare, &target).is_ok() {
                    self.note_value(operand.range(), &target);
                    return self.zonk(&value);
                }
            }
        }
        value
    }

    /// Proves field absence without registering a use or inferring an operand early.
    pub(super) fn spread_may_supply(&self, node: &Node, name: &str) -> bool {
        if let Some(ty) = self.known_type(node) {
            let mut head = self.whnf(&ty);
            while let Type::Forall { body, .. } = head {
                head = self.whnf(&body);
            }
            if let Type::Record(row) = head {
                let row = self.store.zonk_row(&row);
                return row.get(name).is_some() || row.tail.is_some();
            }
        }
        if node.kind == K::ParenExpr {
            return node
                .nodes()
                .next()
                .is_none_or(|inner| self.spread_may_supply(inner, name));
        }
        if node.kind != K::RecordExpr {
            return true;
        }
        node.nodes().any(|item| match item.kind {
            K::RecordSpread => item
                .nodes()
                .next()
                .is_none_or(|inner| self.spread_may_supply(inner, name)),
            K::RecordField => item
                .record_field_label()
                .is_none_or(|label| label.text(self.text) == name),
            _ => false,
        })
    }

    /// The type of a name, or of a field of one, as it is declared, before it
    /// is inferred.
    pub(super) fn known_type(&self, node: &Node) -> Option<Type> {
        if node.kind == K::ParenExpr {
            return self.known_type(node.nodes().next()?);
        }
        if node.kind == K::FieldExpr {
            let base = self.known_type(node.nodes().next()?)?;
            let Type::Record(row) = self.whnf(&base) else {
                return None;
            };
            let label = node
                .child_tokens()
                .find(|t| matches!(t.kind, K::Ident | K::Con))?;
            return self
                .store
                .zonk_row(&row)
                .get(label.text(self.text))
                .cloned();
        }
        if node.kind != K::NameExpr {
            return None;
        }
        let mut parts = Vec::new();
        for token in node.child_tokens() {
            if token.kind != K::Dot {
                parts.push(token.text(self.text));
            }
        }
        let (&name, qualifier) = parts.split_last()?;
        if qualifier.is_empty() {
            if let Some(local) = self.cx.locals.iter().rev().find(|local| {
                local.name == name && local.generated == (node.range().0 >= self.generated)
            }) {
                return Some(local.ty.clone());
            }
            let super::env::Found::Entity(entity) = self.env.find(Namespace::Value, name) else {
                return None;
            };
            return self.env.value(&entity).cloned();
        }
        let qualifier = qualifier.join(".");
        let (_, interface) = self.env.qualified_module(&qualifier)?;
        interface?.find(Namespace::Value, name)?.scheme.clone()
    }
}
