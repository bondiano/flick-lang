//! Record expressions: literals, field access, accessors `.a.b` and
//! spreads such as `{ ...r; f = v }`.

use super::Checker;
use super::env::Form;
use super::ty::{Row, Type};
use super::typing::Range;
use crate::diagnostics::suggest::closest_all;
use crate::diagnostics::{Diagnostic, codes};
use crate::source::Span;
use crate::syntax::cst::{Node, Token};
use crate::syntax::fields;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Elem;

/// The keys of an accessor's parameter and of the value of its body, as
/// the keys of its closure's own: its first `.` and its last token, the
/// label of its last step. No expression spans a token alone, not even an
/// accessor of one step.
pub fn accessor_keys(node: &Node) -> (Range, Range) {
    let mut tokens = (node.nodes())
        .flat_map(Node::child_tokens)
        .filter(|t| !t.kind.is_trivia());
    let first = tokens.next();
    let key = |t: Option<Token>| t.map_or(node.range(), |t| (t.start, t.end));
    (key(first), key(tokens.last().or(first)))
}

impl Checker<'_> {
    /// The type of a field of a record whose fields are already known,
    /// found without copying the record type: reading every field of a wide
    /// record stays linear.
    pub(in crate::types) fn known_field(&self, record: &Type, label: &str) -> Option<Type> {
        let record = self.store.resolve(record);
        if let Type::Captured { ty, captures, .. } | Type::Bounded { ty, captures } = &record {
            return self
                .known_field(ty, label)
                .map(|field| self.data_field(&field, captures));
        }
        let (head, args) = record.spine();
        let (row, subst) = match head {
            Type::Record(row) => (row, Vec::new()),
            Type::Con { module, name } => match &self.env.type_def(module, name)?.form {
                Form::Alias {
                    params,
                    body: Type::Record(row),
                    ..
                } if params.len() == args.len() => {
                    let subst: Vec<(String, Type)> = params
                        .iter()
                        .cloned()
                        .zip(args.iter().map(|a| (*a).clone()))
                        .collect();
                    (row, subst)
                }
                _ => return None,
            },
            _ => return None,
        };
        row.get(label)
            .filter(|t| !super::local_storage::is_storage_slot(t))
            .map(|t| t.substitute(&subst))
    }

    /// The labels a record type is known to have, for "did you mean".
    pub(in crate::types) fn labels(&self, record: &Type) -> Vec<String> {
        let mut labels = Vec::new();
        let mut ty = self.whnf(record);
        while let Type::Record(row) = ty {
            labels.extend(row.entries.into_iter().map(|(l, _)| l.to_string()));
            match row.tail {
                Some(tail) => ty = self.whnf(&tail),
                None => break,
            }
        }
        labels
    }

    /// `target.label`. A path with an optional step, `user.?address.city`,
    /// is checked as a whole from its outermost step: its root once, and
    /// each step from the value before it.
    pub(super) fn field(&mut self, node: &Node, target: &Node) -> Type {
        let (root, steps) = fields::steps(node);
        if steps.iter().any(|s| fields::is_optional(s)) {
            let Some(root) = root else {
                return Type::Error;
            };
            let value = self.infer_field_receiver(root);
            return self.read_steps(value, &steps);
        }
        let record = self.infer_field_receiver(target);
        self.read_steps(record, &[node])
    }

    /// The type of the field `label` of a value of type `record`, read at
    /// `at`: a polymorphic field is instantiated there, and a missing one
    /// reported there.
    pub(super) fn field_of(
        &mut self,
        record: &Type,
        label: Token,
        at: Span,
        pure_accessor: bool,
    ) -> Type {
        let label_span = self.token_span(label);
        let label = label.text(self.text).to_owned();
        #[cfg(feature = "ide")]
        self.note_field(label_span, record);
        if let Some(storage) = self.storage_shape(record) {
            return self.read_storage_field(&storage, &label, at, label_span, pure_accessor);
        }
        // a polymorphic field (`S.Impl`, a dictionary) is used at an instance,
        // with the dictionaries of its constraints, like a name
        if let Some(field) = self.known_field(record, &label) {
            self.ownership_project_record(record, &label, at);
            return self.instantiate(&field, at);
        }
        let field = self.fresh();
        let rest = self.fresh();
        let shape = Type::Record(Row {
            entries: vec![(Elem::named(&label), field.clone())],
            tail: Some(Box::new(rest.clone())),
            ..Row::default()
        });
        if self.unify(&self.whnf(record), &shape).is_err() {
            let shown = self.show(record);
            self.diagnostics.push(
                Diagnostic::error(codes::T003, format!("`{shown}` has no field `{label}`"), at)
                    .did_you_mean(label_span, || {
                        let labels = self.labels(record);
                        closest_all(&label, labels.iter().map(String::as_str))
                            .map(str::to_owned)
                            .collect::<Vec<_>>()
                    }),
            );
            return Type::Error;
        }
        self.ownership_discard_type(&rest, at, super::ownership::DiscardReason::ProjectRecord);
        self.instantiate(&field, at)
    }

    /// `.a.b`, checked against `expected` when it is known: the function
    /// `fun r -> r.a.b` with a parameter no one can name. Each step reads
    /// the field of the value before it, the first one of the parameter.
    pub(super) fn accessor(&mut self, node: &Node, expected: Option<&Type>) -> Type {
        let steps: Vec<&Node> = (node.nodes())
            .filter(|n| n.kind == K::AccessorStep)
            .collect();
        let (param, result) = accessor_keys(node);
        let at = Span::new(self.file, result.0, result.1);
        let mut body = |c: &mut Self, stages: &super::infer::Stages, rest: Option<Type>| {
            let x = stages.first().map(|(ty, _)| ty);
            let value = x.cloned().unwrap_or(Type::Error);
            c.note_value(param, &value);
            let value = c.read_steps(value, &steps);
            match rest {
                Some(rest) => {
                    c.expect(&value, &rest, at);
                    rest
                }
                None => value,
            }
        };
        let ty = self.function_typed(&[None], &mut body, expected, node);
        // an editor shows the whole path's type there, and the first step's
        // receiver is its parameter, also while that step has no label yet
        #[cfg(feature = "ide")]
        self.note_type(self.span(node), &ty);
        ty
    }

    /// The labels of the literal `node` checked against `expected`, noted
    /// with that type as it is written, an alias too: the declaration an
    /// editor relates them to.
    #[cfg(feature = "ide")]
    pub(super) fn note_literal(&mut self, node: &Node, expected: &Type) {
        if node.kind == K::Block {
            for stmt in node.nodes() {
                if let Some((label, _)) = braced_record_entry(stmt) {
                    self.note_field(self.token_span(label), expected);
                }
            }
            return;
        }
        let items: Vec<_> = node.nodes().collect();
        for (index, field) in items
            .iter()
            .enumerate()
            .filter(|(_, n)| n.kind == K::RecordField)
        {
            if let Some(label) = field.record_field_label() {
                let name = label.text(self.text);
                if items[index + 1..].iter().any(|item| {
                    item.kind == K::RecordSpread
                        && item
                            .nodes()
                            .next()
                            .is_none_or(|operand| self.spread_may_supply(operand, name))
                }) {
                    continue;
                }
                self.note_field(self.token_span(label), expected);
            }
        }
    }

    /// A record literal; `expected` gives the types of fields it mentions.
    /// Also checks braced `if`-branch record literals (`K::Block`).
    pub(super) fn record(&mut self, node: &Node, expected: Option<&Row>) -> Type {
        if node.kind == K::RecordExpr && node.nodes().any(|child| child.kind == K::RecordSpread) {
            return self.spread_record(node, expected);
        }
        let mut entries: Vec<(Elem, Type)> = Vec::new();
        #[cfg(feature = "ide")]
        let mut labels = Vec::new();
        for child in node.nodes() {
            let (label, value) = if node.kind == K::Block {
                let Some(entry) = braced_record_entry(child) else {
                    continue;
                };
                entry
            } else if child.kind == K::ProjectionField {
                let (Some(label), Some(read)) = (child.record_field_label(), child.nodes().next())
                else {
                    continue;
                };
                (label, read)
            } else if child.kind == K::RecordField {
                let path = child.record_field_path();
                if path.len() > 1 {
                    let joined: Vec<&str> = path.iter().map(|t| t.text(self.text)).collect();
                    let span = Span::new(
                        self.file,
                        path[0].start,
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
                    if let Some(value) = child.nodes().next() {
                        let _ = self.infer(value);
                    }
                    continue;
                }
                let (Some(&label), Some(value)) = (path.first(), child.nodes().next()) else {
                    continue;
                };
                (label, value)
            } else {
                continue;
            };
            #[cfg(feature = "ide")]
            if child.kind != K::ProjectionField {
                labels.push(self.token_span(label));
            }
            let name = label.text(self.text).to_owned();
            let ty = match expected.and_then(|row| row.get(&name)) {
                Some(ty) => {
                    let ty = ty.clone();
                    self.field_path.push(name.clone());
                    let actual = self.check_value(value, &ty);
                    self.field_path.pop();
                    self.retain_storage(&ty, [&actual])
                }
                None => self.infer(value),
            };
            if entries.iter().any(|(l, _)| *l == name) {
                self.duplicate_label(&name, self.token_span(label));
            } else {
                entries.push((Elem::Named(name), ty));
            }
        }
        if let Some(exp_row) = expected
            && exp_row.has_optional()
        {
            let mut omitted = Vec::new();
            for (label, ty) in &exp_row.entries {
                if exp_row.is_optional(label) && !entries.iter().any(|(l, _)| l == label) {
                    entries.push((label.clone(), ty.clone()));
                    omitted.push(label.to_string());
                }
            }
            if !omitted.is_empty() {
                self.typing
                    .omitted_optional_fields
                    .insert(node.range(), omitted);
            }
        }
        let record = Type::Record(Row::closed(entries));
        #[cfg(feature = "ide")]
        {
            // an editor shows the fields as the expected type declares them
            let declared = expected.map_or_else(|| record.clone(), |row| Type::Record(row.clone()));
            for span in labels {
                self.note_field(span, &declared);
            }
        }
        if expected.is_none() {
            let captures = self.captures_of(&record);
            self.data_value(&record, captures)
        } else {
            record
        }
    }
}

/// Extracts `(label, value_node)` from a statement inside a braced record
/// literal (`if cond then { a = 1; b }`): either `label = expr` (`AssignStmt`)
/// or a punned bare identifier (`NameExpr`).
pub(in crate::types) fn braced_record_entry(stmt: &Node) -> Option<(Token, &Node)> {
    match stmt.kind {
        K::AssignStmt if stmt.has_token(K::Eq) => {
            let target = stmt.nodes().next().filter(|t| {
                t.kind == K::NameExpr
                    && !t.has_token(K::Dot)
                    && t.child_tokens().filter(|t| t.kind == K::Ident).count() == 1
            })?;
            let label = target.child_tokens().find(|t| t.kind == K::Ident)?;
            let value = stmt.nodes().nth(1)?;
            Some((label, value))
        }
        K::NameExpr if !stmt.has_token(K::Dot) => {
            let mut idents = stmt.child_tokens().filter(|t| t.kind == K::Ident);
            let label = idents.next()?;
            idents.next().is_none().then_some((label, stmt))
        }
        _ => None,
    }
}

#[cfg(test)]
#[path = "optional_fields_tests.rs"]
mod optional_fields_tests;

#[cfg(test)]
#[path = "records_tests.rs"]
mod tests;
