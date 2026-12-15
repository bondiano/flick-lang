//! Verification of compiler-solved row primitive witnesses (`Lacks`,
//! `UnionDisjoint`, `Remove`, `Project`, `Map`, `Labels`, `PathParams`) once
//! record types are known.

use std::collections::{BTreeMap, BTreeSet};
use std::mem;
use std::rc::Rc;

use super::{Check, Checker, error};
use crate::syntax::{Name, Path, RowPrimitive};
use crate::type_let::symbol_text;
use crate::types::{Fields, Scheme, Type, Var};

enum Shape {
    Ready(Fields),
    Waiting,
    Other,
}

impl Checker<'_> {
    pub(super) fn row_primitive_const(&mut self, prim: RowPrimitive) -> Type {
        let (module, class, arity) = match prim {
            RowPrimitive::Lacks => ("Record", "Lacks", 2),
            RowPrimitive::UnionDisjoint => ("Record", "UnionDisjoint", 3),
            RowPrimitive::Remove => ("Record", "Remove", 3),
            RowPrimitive::Project => ("Record", "Project", 2),
            RowPrimitive::Map => ("Record", "Map", 3),
            RowPrimitive::Labels => ("Record", "Labels", 1),
            RowPrimitive::PathParams => ("HttpApi.Derive", "PathParams", 2),
        };
        let args: Rc<[Type]> = (0..arity).map(|_| self.fresh()).collect();
        let dict = Type::Dict(Path::new(module, class), args);
        self.row_primitives
            .push((prim, dict.clone(), self.locals.clone()));
        dict
    }

    pub(super) fn solve_row_primitives(&mut self, finish: bool) -> Check<()> {
        if self.row_primitives.is_empty() {
            return Ok(());
        }
        loop {
            let pending = mem::take(&mut self.row_primitives);
            let mut changed = false;
            for (prim, dict, locals) in pending {
                if self.try_row_primitive(prim, &dict, &locals)? {
                    changed = true;
                } else {
                    self.row_primitives.push((prim, dict, locals));
                }
            }
            if !changed {
                break;
            }
        }
        if finish && let Some((prim, dict, _)) = self.row_primitives.first() {
            return error(
                "RowPrimitive",
                format!("cannot establish `{prim:?}` for `{}`", self.zonk(dict)),
            );
        }
        Ok(())
    }

    fn record_shape(&self, ty: &Type) -> Shape {
        match self.resolve(ty) {
            Type::Record(f) => {
                let f = self.zonk_fields(&f);
                if matches!(f.tail, Some(Var::Meta(_))) {
                    Shape::Waiting
                } else {
                    Shape::Ready(f)
                }
            }
            Type::App(head, val) => {
                if let Type::App(con, lbl) = self.resolve(&head)
                    && *con == Type::con("Record", "Field")
                {
                    let lbl_resolved = self.resolve(&lbl);
                    if let Some(label) = symbol_text(&lbl_resolved, '"') {
                        return Shape::Ready(Fields {
                            fields: BTreeMap::from([(Name::from(label.as_str()), (*val).clone())]),
                            tail: None,
                            excluded: BTreeSet::new(),
                        });
                    }
                    return if matches!(lbl_resolved, Type::Var(Var::Meta(_))) {
                        Shape::Waiting
                    } else {
                        Shape::Other
                    };
                }
                Shape::Other
            }
            Type::Var(Var::Meta(_)) => Shape::Waiting,
            _ => Shape::Other,
        }
    }

    fn has_lacks_given(&self, label: &str, open: &Fields, locals: &[(Name, Scheme)]) -> bool {
        if open.excluded.contains(label) {
            return true;
        }
        let Some(tail) = &open.tail else {
            return false;
        };
        let lacks_path = Path::new("Record", "Lacks");
        locals.iter().any(|(_, scheme)| {
            if !scheme.vars.is_empty() {
                return false;
            }
            let Type::Dict(path, args) = self.resolve(&scheme.body) else {
                return false;
            };
            if path != lacks_path {
                return false;
            }
            let [lbl, rec] = &args[..] else {
                return false;
            };
            let Some(given_label) = symbol_text(&self.resolve(lbl), '"') else {
                return false;
            };
            if given_label != label {
                return false;
            }
            match self.resolve(rec) {
                Type::Record(f) => {
                    let f = self.zonk_fields(&f);
                    f.tail.as_ref() == Some(tail) && !f.fields.contains_key(label)
                }
                Type::Var(v) => v == *tail,
                _ => false,
            }
        })
    }

    fn try_row_primitive(
        &mut self,
        prim: RowPrimitive,
        dict: &Type,
        locals: &[(Name, Scheme)],
    ) -> Check<bool> {
        let Type::Dict(_, args) = self.zonk(dict) else {
            return error("RowPrimitive", "not a row-primitive dictionary");
        };
        match (prim, &args[..]) {
            (RowPrimitive::Lacks, [label_ty, record_ty]) => {
                self.try_lacks(label_ty, record_ty, locals)
            }
            (RowPrimitive::UnionDisjoint, [a_ty, b_ty, out_ty]) => {
                self.try_union_disjoint(a_ty, b_ty, out_ty, locals)
            }
            (RowPrimitive::Remove, [label_ty, record_ty, out_ty]) => {
                self.try_remove(label_ty, record_ty, out_ty)
            }
            (RowPrimitive::Project, [record_ty, out_ty]) => self.try_project(record_ty, out_ty),
            (RowPrimitive::Map, [f_ty, record_ty, out_ty]) => self.try_map(f_ty, record_ty, out_ty),
            (RowPrimitive::Labels, [record_ty]) => match self.record_shape(record_ty) {
                Shape::Waiting => Ok(false),
                Shape::Ready(r) if r.tail.is_none() => Ok(true),
                _ => error("RowPrimitive", "expected closed record for `Labels`"),
            },
            (RowPrimitive::PathParams, [path_ty, part_ty]) => {
                self.try_path_params(path_ty, part_ty)
            }
            _ => error("RowPrimitive", format!("malformed `{prim:?}` dictionary")),
        }
    }

    fn try_lacks(
        &self,
        label_ty: &Type,
        record_ty: &Type,
        locals: &[(Name, Scheme)],
    ) -> Check<bool> {
        let label_res = self.resolve(label_ty);
        if matches!(label_res, Type::Var(Var::Meta(_))) {
            return Ok(false);
        }
        let Some(label) = symbol_text(&label_res, '"') else {
            return error(
                "RowPrimitive",
                format!("expected symbol label, got `{label_res}`"),
            );
        };
        match self.record_shape(record_ty) {
            Shape::Waiting => Ok(false),
            Shape::Ready(f) => {
                if f.fields.contains_key(label.as_str()) {
                    return error(
                        "RowPrimitive",
                        format!("record already has field `{label}`"),
                    );
                }
                if f.tail.is_none() || self.has_lacks_given(&label, &f, locals) {
                    Ok(true)
                } else {
                    error(
                        "RowPrimitive",
                        format!("open record may already contain field `{label}`"),
                    )
                }
            }
            Shape::Other => error(
                "RowPrimitive",
                format!("expected record for `Lacks`, got `{record_ty}`"),
            ),
        }
    }

    fn try_union_disjoint(
        &mut self,
        a_ty: &Type,
        b_ty: &Type,
        out_ty: &Type,
        locals: &[(Name, Scheme)],
    ) -> Check<bool> {
        let (Shape::Ready(a), Shape::Ready(b)) = (self.record_shape(a_ty), self.record_shape(b_ty))
        else {
            if matches!(self.record_shape(a_ty), Shape::Waiting)
                || matches!(self.record_shape(b_ty), Shape::Waiting)
            {
                return Ok(false);
            }
            return error(
                "RowPrimitive",
                "expected structural records for `UnionDisjoint`",
            );
        };
        if let Some(dup) = a.fields.keys().find(|k| b.fields.contains_key(*k)) {
            return error(
                "RowPrimitive",
                format!("duplicate field `{dup}` in `UnionDisjoint`"),
            );
        }
        let (tail, excluded) = match (&a.tail, &b.tail) {
            (None, None) => (None, BTreeSet::new()),
            (Some(_), None) => {
                for label in b.fields.keys() {
                    if !self.has_lacks_given(label, &a, locals) {
                        return error(
                            "RowPrimitive",
                            format!("open record may contain `{label}` in `UnionDisjoint`"),
                        );
                    }
                }
                (a.tail.clone(), a.excluded.clone())
            }
            (None, Some(_)) => {
                for label in a.fields.keys() {
                    if !self.has_lacks_given(label, &b, locals) {
                        return error(
                            "RowPrimitive",
                            format!("open record may contain `{label}` in `UnionDisjoint`"),
                        );
                    }
                }
                (b.tail.clone(), b.excluded.clone())
            }
            (Some(_), Some(_)) => {
                return error("RowPrimitive", "both records in `UnionDisjoint` are open");
            }
        };
        let mut fields = a.fields;
        fields.extend(b.fields);
        let union = Type::Record(Fields {
            fields,
            tail,
            excluded,
        });
        self.unify(out_ty, &union)?;
        Ok(true)
    }

    fn try_remove(&mut self, label_ty: &Type, record_ty: &Type, out_ty: &Type) -> Check<bool> {
        let label_res = self.resolve(label_ty);
        if matches!(label_res, Type::Var(Var::Meta(_))) {
            return Ok(false);
        }
        let Some(label) = symbol_text(&label_res, '"') else {
            return error(
                "RowPrimitive",
                format!("expected symbol label, got `{label_res}`"),
            );
        };
        match self.record_shape(record_ty) {
            Shape::Waiting => Ok(false),
            Shape::Ready(mut f) => {
                if f.fields.remove(label.as_str()).is_none() {
                    return error("RowPrimitive", format!("record has no field `{label}`"));
                }
                self.unify(out_ty, &Type::Record(f))?;
                Ok(true)
            }
            Shape::Other => error("RowPrimitive", "expected record for `Remove`"),
        }
    }

    fn try_project(&mut self, record_ty: &Type, out_ty: &Type) -> Check<bool> {
        let (Shape::Ready(r), Shape::Ready(out)) =
            (self.record_shape(record_ty), self.record_shape(out_ty))
        else {
            if matches!(self.record_shape(record_ty), Shape::Waiting)
                || matches!(self.record_shape(out_ty), Shape::Waiting)
            {
                return Ok(false);
            }
            return error("RowPrimitive", "expected records for `Project`");
        };
        for (label, req) in &out.fields {
            let Some(act) = r.fields.get(label) else {
                return error("RowPrimitive", format!("record has no field `{label}`"));
            };
            self.unify(req, act)?;
        }
        Ok(true)
    }

    fn try_map(&mut self, f_ty: &Type, record_ty: &Type, out_ty: &Type) -> Check<bool> {
        match self.record_shape(record_ty) {
            Shape::Waiting => Ok(false),
            Shape::Ready(r) if r.tail.is_none() => {
                let fields = r
                    .fields
                    .into_iter()
                    .map(|(label, slot)| {
                        let mapped = match self.resolve(&slot) {
                            Type::App(head, inner)
                                if *head == Type::con("$storage", "Mutable")
                                    || *head == Type::con("$storage", "Atomic") =>
                            {
                                Type::app(
                                    (*head).clone(),
                                    Type::app(f_ty.clone(), (*inner).clone()),
                                )
                            }
                            other => Type::app(f_ty.clone(), other),
                        };
                        (label, mapped)
                    })
                    .collect();
                let mapped = Type::Record(Fields {
                    fields,
                    tail: None,
                    excluded: BTreeSet::new(),
                });
                self.unify(out_ty, &mapped)?;
                Ok(true)
            }
            _ => error("RowPrimitive", "expected closed record for `Map`"),
        }
    }

    fn try_path_params(&self, path_ty: &Type, part_ty: &Type) -> Check<bool> {
        let path_res = self.resolve(path_ty);
        if matches!(path_res, Type::Var(Var::Meta(_))) {
            return Ok(false);
        }
        let Some(path) = symbol_text(&path_res, '"') else {
            return error(
                "RowPrimitive",
                format!("expected path symbol, got `{path_res}`"),
            );
        };
        let mut fields: Vec<String> = match self.resolve(part_ty) {
            Type::Var(Var::Meta(_)) => return Ok(false),
            Type::Record(f) => {
                let f = self.zonk_fields(&f);
                if matches!(f.tail, Some(Var::Meta(_))) {
                    return Ok(false);
                }
                if f.tail.is_some() {
                    return error("RowPrimitive", "open record in `PathParams`");
                }
                f.fields.keys().map(ToString::to_string).collect()
            }
            _ => Vec::new(),
        };
        let mut params: Vec<&str> = path
            .split('/')
            .filter_map(|seg| seg.strip_prefix(':'))
            .collect();
        params.sort_unstable();
        fields.sort_unstable();
        if params.len() == fields.len() && params.iter().zip(&fields).all(|(p, f)| *p == f.as_str())
        {
            Ok(true)
        } else {
            error(
                "RowPrimitive",
                format!("path `{path}` parameters do not match `{fields:?}`"),
            )
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::decls::Decls;
    use crate::syntax::{Const, Term};
    use crate::translate::types::Types;
    use crate::types::Kind;

    fn closed(fields: impl IntoIterator<Item = (&'static str, Type)>) -> Type {
        Type::Record(Fields {
            fields: fields
                .into_iter()
                .map(|(k, v)| (Name::from(k), v))
                .collect(),
            tail: None,
            excluded: BTreeSet::new(),
        })
    }

    #[test]
    fn lacks_rejects_present_field_and_open_record() {
        let decls = Decls::default();
        let int = Type::con("Prelude", "Int");
        let mut checker = Checker::new(&decls);
        let expected = Type::Dict(
            Path::new("Record", "Lacks"),
            Rc::from([Types::symbol("x"), closed([("x", int.clone())])]),
        );
        let witness = Term::konst(Const::RowPrimitive(RowPrimitive::Lacks));
        checker
            .check_top(&witness, &Scheme::new(Vec::new(), expected))
            .expect_err("Lacks must reject record containing the field");

        let mut checker = Checker::new(&decls);
        let open = Type::Record(Fields {
            fields: BTreeMap::new(),
            tail: Some(Var::Named("r".into())),
            excluded: BTreeSet::new(),
        });
        let expected = Type::Dict(
            Path::new("Record", "Lacks"),
            Rc::from([Types::symbol("x"), open]),
        );
        checker
            .check_top(
                &witness,
                &Scheme::new(vec![("r".into(), Kind::Fields)], expected),
            )
            .expect_err("Lacks must reject open record without a given");
    }

    #[test]
    fn union_disjoint_rejects_duplicate_field() {
        let decls = Decls::default();
        let int = Type::con("Prelude", "Int");
        let mut checker = Checker::new(&decls);
        let r = closed([("x", int.clone())]);
        let expected = Type::Dict(
            Path::new("Record", "UnionDisjoint"),
            Rc::from([r.clone(), r.clone(), r]),
        );
        let witness = Term::konst(Const::RowPrimitive(RowPrimitive::UnionDisjoint));
        checker
            .check_top(&witness, &Scheme::new(Vec::new(), expected))
            .expect_err("UnionDisjoint must reject duplicate field");
    }

    #[test]
    fn path_params_rejects_mismatched_segments() {
        let decls = Decls::default();
        let str_ty = Type::con("Prelude", "String");
        let mut checker = Checker::new(&decls);
        let expected = Type::Dict(
            Path::new("HttpApi.Derive", "PathParams"),
            Rc::from([Types::symbol("/users/:id"), closed([("name", str_ty)])]),
        );
        let witness = Term::konst(Const::RowPrimitive(RowPrimitive::PathParams));
        checker
            .check_top(&witness, &Scheme::new(Vec::new(), expected))
            .expect_err("PathParams must reject mismatched parameter names");
    }
}
