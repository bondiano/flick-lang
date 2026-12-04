//! The row primitives of records. The compiler solves them from the
//! fields of known records; a program cannot declare instances of them.

use std::fmt::Write;

use super::solve::{Givens, Outcome};
use super::{Dict, has_metas};
use crate::types::Elem;
use crate::types::lang::Lang;
use crate::types::ty::{Row, Type};
use crate::types::{Checker, passes_dictionary};

/// What is known about the rest of a record's fields.
enum Rest {
    /// It has no other fields.
    Closed,
    /// Its other fields are not inferred yet.
    Unknown,
    /// Its other fields are a row variable.
    Open,
}

fn rest(row: &Row) -> Rest {
    match row.tail.as_deref() {
        None => Rest::Closed,
        Some(Type::Meta(_)) => Rest::Unknown,
        Some(_) => Rest::Open,
    }
}

impl Checker<'_> {
    pub(super) fn primitive(
        &mut self,
        c: &Type,
        class: Lang,
        args: &[Type],
        givens: &Givens,
        chain: &mut Vec<Type>,
    ) -> Outcome {
        match self.inference_trial(|this| {
            match this.primitive_inner(c, class, args, givens, chain) {
                Outcome::Solved(dict) => Ok(dict),
                other => Err(other),
            }
        }) {
            Ok(dict) => Outcome::Solved(dict),
            Err(outcome) => outcome,
        }
    }

    fn primitive_inner(
        &mut self,
        c: &Type,
        class: Lang,
        args: &[Type],
        givens: &Givens,
        chain: &mut Vec<Type>,
    ) -> Outcome {
        let refuse = |reason: String| Outcome::Missing(c.clone(), Some(reason));
        // the record is open: the field may be in the part nobody knows yet
        let elsewhere = |row: &Row, what: String| match rest(row) {
            Rest::Unknown => Outcome::Stuck,
            Rest::Closed => Outcome::Missing(c.clone(), Some(what)),
            Rest::Open => Outcome::Missing(
                c.clone(),
                Some(format!("{what}, and its other fields are not known")),
            ),
        };
        let solved = |this: &Self| primitive(this.show(c), Vec::new());
        match (class, args) {
            (Lang::Overlay, [left, right, out]) => self.overlay_primitive(c, left, right, out),
            (Lang::HasField, [Type::Symbol(label), Type::Record(row), field]) => {
                match row.get(label) {
                    Some(t) if self.unifies(field, t) => solved(self),
                    Some(t) => refuse(format!("field `{label}` has type `{}`", self.show(t))),
                    None => elsewhere(row, format!("the record has no field `{label}`")),
                }
            }
            (Lang::Lacks, [Type::Symbol(label), Type::Record(row)]) => {
                if row.get(label).is_some() {
                    return refuse(format!("the record already has field `{label}`"));
                }
                match rest(row) {
                    Rest::Closed => solved(self),
                    Rest::Unknown => Outcome::Stuck,
                    Rest::Open => refuse(format!(
                        "the record is open, so its other fields may include `{label}`"
                    )),
                }
            }
            (Lang::Remove, [Type::Symbol(label), Type::Record(row), out]) => {
                if row.get(label).is_none() {
                    return elsewhere(row, format!("the record has no field `{label}`"));
                }
                let entries = row
                    .entries
                    .iter()
                    .filter(|(l, _)| *l != label.as_str())
                    .cloned()
                    .collect();
                let removed = Type::Record(Row {
                    entries,
                    tail: row.tail.clone(),
                    ..Row::default()
                });
                self.result(c, out, &removed)
            }
            (Lang::Project, [Type::Record(row), Type::Record(out)]) => {
                if matches!(rest(out), Rest::Unknown) {
                    return Outcome::Stuck;
                }
                for (label, t) in &out.entries {
                    match row.get(label) {
                        Some(field) if self.unifies(t, field) => {}
                        Some(field) => {
                            let shown = self.show(field);
                            return refuse(format!("field `{label}` has type `{shown}`"));
                        }
                        None => {
                            return elsewhere(row, format!("the record has no field `{label}`"));
                        }
                    }
                }
                // shortcut: an open `out` keeps only its known fields at run time, in canonical label order
                primitive(self.show_exact(c), out.field_labels())
            }
            (Lang::UnionDisjoint, [Type::Record(a), Type::Record(b), out]) => {
                self.union_disjoint(c, (a, b), out, givens, chain)
            }
            (Lang::MapFields, [f, Type::Record(row), out]) => match rest(row) {
                Rest::Closed => {
                    let entries = row
                        .entries
                        .iter()
                        .map(|(l, t)| (l.clone(), Type::app(f.clone(), t.clone())))
                        .collect();
                    self.result(c, out, &Type::Record(Row::closed(entries)))
                }
                Rest::Unknown => Outcome::Stuck,
                Rest::Open => {
                    refuse("the record is open, so its other fields are not known".to_owned())
                }
            },
            (Lang::AllFields, [predicate, Type::Record(row)]) => match rest(row) {
                Rest::Closed => self.all_fields(predicate, row, givens, chain),
                Rest::Unknown => Outcome::Stuck,
                Rest::Open => Outcome::Missing(c.clone(), None),
            },
            (Lang::Labels, [Type::Record(row)]) => match rest(row) {
                Rest::Closed => solved(self),
                Rest::Unknown => Outcome::Stuck,
                Rest::Open => {
                    refuse("the record is open, so its other fields are not known".to_owned())
                }
            },
            (Lang::PathParams, [Type::Symbol(path), part]) => self.params_of_path(c, path, part),
            _ if has_metas(c) => Outcome::Stuck,
            _ => Outcome::Missing(c.clone(), None),
        }
    }

    /// Builds the instance for a closed shape. Its only method projects each
    /// label and applies the visitor with that field's dictionary.
    fn all_fields(
        &mut self,
        predicate: &Type,
        row: &Row,
        givens: &Givens,
        chain: &mut Vec<Type>,
    ) -> Outcome {
        let mut fields = Vec::with_capacity(row.entries.len());
        for (label, ty) in &row.entries {
            let field = self.canon(&Type::app(predicate.clone(), ty.clone()));
            match self.entail(&field, givens, chain) {
                Outcome::Solved(dict) => {
                    let argument = if passes_dictionary(&field) {
                        dict
                    } else {
                        self.erased_predicate_argument(&field)
                    };
                    fields.push((label.to_string(), argument));
                }
                Outcome::Missing(missing, reason) => {
                    let reason = reason.map_or_else(
                        || format!("field `{label}` requires this instance"),
                        |why| format!("field `{label}` requires this instance: {why}"),
                    );
                    return Outcome::Missing(missing, Some(reason));
                }
                other => return other,
            }
        }
        flick_ir::sort_by_utf16(&mut fields, |(label, _)| label.as_str());
        let (labels, args): (Vec<_>, _) = fields.into_iter().unzip();
        // Hex keeps a label that resembles a backend identifier escape from
        // colliding with an escape introduced for another shape's separators.
        let mut name = "$allFields".to_owned();
        for label in &labels {
            name.push('_');
            for byte in label.bytes() {
                write!(name, "{byte:02x}").expect("writing to a String");
            }
        }
        self.typing
            .all_fields_instances
            .entry(name.clone())
            .or_insert(labels);
        Outcome::Solved(Dict::Instance {
            module: self.env.module.clone(),
            name,
            args,
        })
    }

    /// The empty dictionary of a methodless, erased row relation at a call
    /// whose generic predicate parameter takes a runtime dictionary.
    pub(super) fn erased_predicate_argument(&self, constraint: &Type) -> Dict {
        Dict::Primitive {
            constraint: self.show_exact(constraint),
            labels: Vec::new(),
        }
    }

    fn overlay_primitive(
        &mut self,
        constraint: &Type,
        left: &Type,
        right: &Type,
        out: &Type,
    ) -> Outcome {
        for operand in [left, right] {
            if !matches!(
                self.whnf(operand),
                Type::Record(_) | Type::Meta(_) | Type::Var(_) | Type::Skolem(_) | Type::Error
            ) {
                return Outcome::Missing(
                    constraint.clone(),
                    Some(format!(
                        "record spread requires a structural record, found `{}`",
                        self.show(operand)
                    )),
                );
            }
        }
        match self.known_record_overlay(left, right) {
            Some(record) => self.result(constraint, out, &record),
            None if has_metas(constraint) => Outcome::Stuck,
            None => Outcome::Missing(constraint.clone(), None),
        }
    }

    /// `PathParams path part`: the `:name` segments of `path` are the fields
    /// of the record `part`, or there are none and `part` is no record.
    fn params_of_path(&self, c: &Type, path: &str, part: &Type) -> Outcome {
        let refuse = |reason: String| Outcome::Missing(c.clone(), Some(reason));
        let fields = match self.whnf(part) {
            Type::Record(row) => match rest(&row) {
                Rest::Closed => (row.entries.into_iter())
                    .map(|(l, _)| l.to_string())
                    .collect(),
                Rest::Unknown => return Outcome::Stuck,
                Rest::Open => {
                    return refuse(
                        "the record is open, so its other fields are not known".to_owned(),
                    );
                }
            },
            t if has_metas(&t) => return Outcome::Stuck,
            _ => Vec::new(),
        };
        match path_params(path, fields) {
            None => primitive(self.show_exact(c), Vec::new()),
            Some(why) => refuse(why),
        }
    }

    /// `UnionDisjoint a b out`: no label twice, `out` has the fields of both.
    fn union_disjoint(
        &mut self,
        c: &Type,
        (a, b): (&Row, &Row),
        out: &Type,
        givens: &Givens,
        chain: &mut Vec<Type>,
    ) -> Outcome {
        if let Some((label, _)) = a.entries.iter().find(|(l, _)| b.get(l).is_some()) {
            return Outcome::Missing(
                c.clone(),
                Some(format!(
                    "both records have field `{label}`; labels of a record are unique"
                )),
            );
        }
        let entries: Vec<(Elem, Type)> = a.entries.iter().chain(&b.entries).cloned().collect();
        match (rest(a), rest(b)) {
            (Rest::Closed, Rest::Closed) => {
                self.result(c, out, &Type::Record(Row::closed(entries)))
            }
            (Rest::Unknown, _) | (_, Rest::Unknown) => Outcome::Stuck,
            (Rest::Open, Rest::Closed) => self.disjoint_open(c, a, b, entries, out, givens, chain),
            (Rest::Closed, Rest::Open) => self.disjoint_open(c, b, a, entries, out, givens, chain),
            (Rest::Open, Rest::Open) => Outcome::Missing(
                c.clone(),
                Some("both records are open, so their other fields may share labels".to_owned()),
            ),
        }
    }

    /// An open record and a closed one are disjoint when the open one lacks
    /// every label of the other, as assumed by the signature.
    #[allow(clippy::too_many_arguments)]
    fn disjoint_open(
        &mut self,
        c: &Type,
        open: &Row,
        closed: &Row,
        mut entries: Vec<(Elem, Type)>,
        out: &Type,
        givens: &Givens,
        chain: &mut Vec<Type>,
    ) -> Outcome {
        for (label, _) in &closed.entries {
            let lacks = Type::apps(
                Type::lang(Lang::Lacks),
                [Type::Symbol(label.to_string()), Type::Record(open.clone())],
            );
            match self.entail(&lacks, givens, chain) {
                Outcome::Solved(_) => {}
                other => return other,
            }
        }
        Row::sort_entries(&mut entries);
        let union = Type::Record(Row {
            entries,
            tail: open.tail.clone(),
            ..Row::default()
        });
        self.result(c, out, &union)
    }

    /// The determined record of a primitive must be `computed`.
    fn result(&mut self, c: &Type, out: &Type, computed: &Type) -> Outcome {
        if self.unifies(out, computed) {
            return primitive(self.show_exact(c), Vec::new());
        }
        let shown = self.show(computed);
        Outcome::Missing(c.clone(), Some(format!("the result is `{shown}`")))
    }
}

/// Why the `:name` segments of `path` are not `fields`, if they are not.
fn path_params(path: &str, mut fields: Vec<String>) -> Option<String> {
    let mut params: Vec<&str> = (path.split('/'))
        .filter_map(|s| s.strip_prefix(':'))
        .collect();
    params.sort_unstable();
    fields.sort_unstable();
    if params == fields {
        return None;
    }
    let listed = |names: &[&str]| {
        if names.is_empty() {
            "none".to_owned()
        } else {
            names
                .iter()
                .map(|n| format!("`{n}`"))
                .collect::<Vec<_>>()
                .join(", ")
        }
    };
    let fields: Vec<&str> = fields.iter().map(String::as_str).collect();
    Some(format!(
        "the path `{path}` has the parameters {}, and its `path` part the fields {}",
        listed(&params),
        listed(&fields)
    ))
}

fn primitive(constraint: String, labels: Vec<String>) -> Outcome {
    Outcome::Solved(Dict::Primitive { constraint, labels })
}
