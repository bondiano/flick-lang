//! Import unresolved trace variables into a reconstruction checker's namespace.

use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

use super::super::Checker;
use crate::types::{Caps, Fields, Row, Scheme, Stage, Type, Var};

impl Checker<'_> {
    /// Keep one map for every annotation imported from the same completed trace.
    pub(crate) fn import_traced_type(
        &mut self,
        ty: &Type,
        metas: &mut HashMap<u32, Var>,
        region_metas: &BTreeSet<u32>,
    ) -> Type {
        let imported = self.import_trace_body(ty, metas);
        for original in region_metas {
            if let Some(var) = metas.get(original) {
                self.regions.kinds.insert(var.clone());
            }
        }
        imported
    }

    fn import_trace_body(&mut self, ty: &Type, metas: &mut HashMap<u32, Var>) -> Type {
        let rc = |ty| Rc::new(ty);
        match ty {
            Type::Var(var) => Type::Var(self.import_traced_var(var, metas)),
            Type::App(a, b) => Type::App(
                rc(self.import_trace_body(a, metas)),
                rc(self.import_trace_body(b, metas)),
            ),
            Type::Fun(a, stage, b) => Type::Fun(
                rc(self.import_trace_body(a, metas)),
                self.import_traced_stage(stage, metas),
                rc(self.import_trace_body(b, metas)),
            ),
            Type::Eff(r, e, t) => Type::Eff(
                self.import_traced_row(r, metas),
                self.import_traced_row(e, metas),
                rc(self.import_trace_body(t, metas)),
            ),
            Type::EffOf(r, e) => Type::EffOf(
                self.import_traced_row(r, metas),
                self.import_traced_row(e, metas),
            ),
            Type::Ref(t) => Type::Ref(rc(self.import_trace_body(t, metas))),
            Type::Layer(a, b, c) => Type::Layer(
                self.import_traced_row(a, metas),
                self.import_traced_row(b, metas),
                self.import_traced_row(c, metas),
            ),
            Type::Record(fields) => Type::Record(Fields {
                fields: fields
                    .fields
                    .iter()
                    .map(|(name, ty)| (name.clone(), self.import_trace_body(ty, metas)))
                    .collect(),
                tail: fields
                    .tail
                    .as_ref()
                    .map(|var| self.import_traced_var(var, metas)),
                excluded: fields.excluded.clone(),
            }),
            Type::Tuple(types) => Type::Tuple(
                types
                    .iter()
                    .map(|ty| self.import_trace_body(ty, metas))
                    .collect(),
            ),
            Type::Errors(row) => Type::Errors(self.import_traced_row(row, metas)),
            Type::Caps(caps) => Type::Caps(self.import_traced_caps(caps, metas)),
            Type::Impl(ri, row) => Type::Impl(
                self.import_traced_row(ri, metas),
                self.import_traced_row(row, metas),
            ),
            Type::Tag(row) => Type::Tag(self.import_traced_row(row, metas)),
            Type::Env(row) => Type::Env(self.import_traced_row(row, metas)),
            Type::Dict(path, types) => Type::Dict(
                path.clone(),
                types
                    .iter()
                    .map(|ty| self.import_trace_body(ty, metas))
                    .collect(),
            ),
            Type::Stuck(fun, types) => Type::Stuck(
                fun.map_env(|ty| self.import_trace_body(ty, metas)),
                types
                    .iter()
                    .map(|ty| self.import_trace_body(ty, metas))
                    .collect(),
            ),
            Type::Forall(scheme) => Type::Forall(Rc::new(self.import_traced_scheme(scheme, metas))),
            Type::Exists(name, path, ty) => Type::Exists(
                name.clone(),
                path.clone(),
                rc(self.import_trace_body(ty, metas)),
            ),
            Type::OpenedExists(path, id, ty) => {
                Type::OpenedExists(path.clone(), *id, rc(self.import_trace_body(ty, metas)))
            }
            Type::Captured(ty, caps) => Type::Captured(
                rc(self.import_trace_body(ty, metas)),
                self.import_traced_caps(caps, metas),
            ),
            Type::Bounded(ty, caps) => Type::Bounded(
                rc(self.import_trace_body(ty, metas)),
                self.import_traced_caps(caps, metas),
            ),
            Type::Con(_) | Type::Module(_) | Type::OpenedModule(..) => ty.clone(),
        }
    }

    fn import_traced_var(&mut self, var: &Var, metas: &mut HashMap<u32, Var>) -> Var {
        match var {
            Var::Named(_) => var.clone(),
            Var::Meta(id) => metas
                .entry(*id)
                .or_insert_with(|| Var::Meta(self.meta()))
                .clone(),
        }
    }

    fn import_traced_caps(&mut self, caps: &Caps, metas: &mut HashMap<u32, Var>) -> Caps {
        Caps {
            atoms: caps
                .atoms
                .iter()
                .map(|var| self.import_traced_var(var, metas))
                .collect(),
            vars: caps
                .vars
                .iter()
                .map(|var| self.import_traced_var(var, metas))
                .collect(),
            owner: caps.owner,
        }
    }

    fn import_traced_row(&mut self, row: &Row, metas: &mut HashMap<u32, Var>) -> Row {
        Row {
            elems: row
                .elems
                .iter()
                .map(|(path, types)| {
                    (
                        path.clone(),
                        types
                            .iter()
                            .map(|ty| self.import_trace_body(ty, metas))
                            .collect(),
                    )
                })
                .collect(),
            vars: row
                .vars
                .iter()
                .map(|var| self.import_traced_var(var, metas))
                .collect(),
            less: row
                .less
                .iter()
                .map(|(var, path)| (self.import_traced_var(var, metas), path.clone()))
                .collect(),
        }
    }

    fn import_traced_stage(&mut self, stage: &Stage, metas: &mut HashMap<u32, Var>) -> Stage {
        match stage {
            Stage::Pure => Stage::Pure,
            Stage::Runtime(a, b) => Stage::Runtime(
                self.import_traced_row(a, metas),
                self.import_traced_row(b, metas),
            ),
        }
    }

    fn import_traced_scheme(&mut self, scheme: &Scheme, metas: &mut HashMap<u32, Var>) -> Scheme {
        Scheme {
            vars: scheme.vars.clone(),
            body: self.import_trace_body(&scheme.body, metas),
            outlives: scheme
                .outlives
                .iter()
                .map(|(caps, ty)| {
                    (
                        self.import_traced_caps(caps, metas),
                        self.import_trace_body(ty, metas),
                    )
                })
                .collect(),
            premises: scheme
                .premises
                .iter()
                .map(|p| p.map(|ty| self.import_trace_body(ty, metas)))
                .collect(),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::{BTreeMap, BTreeSet};

    use super::*;
    use crate::decls::Decls;
    use crate::syntax::Path;
    use crate::types::Premise;

    fn id(var: &Var) -> u32 {
        let Var::Meta(id) = var else {
            panic!("fresh imported variable")
        };
        *id
    }

    #[test]
    fn imports_preserve_shared_type_error_and_capture_variables() {
        let decls = Decls::default();
        let mut checker = Checker::new(&decls);
        let existing = checker.fresh();
        let errors = Row::var(Var::Meta(41));
        let source = Type::Tuple(Rc::from([
            Type::fun(
                Type::Var(Var::Meta(40)),
                Stage::Runtime(Row::none(), errors.clone()),
                Type::Captured(Rc::new(Type::Var(Var::Meta(40))), Caps::var(Var::Meta(42))),
            ),
            Type::Errors(errors),
        ]));
        let mut metas = HashMap::new();
        let imported = checker.import_traced_type(&source, &mut metas, &BTreeSet::new());
        assert_eq!(
            imported,
            checker.import_traced_type(&source, &mut metas, &BTreeSet::new())
        );
        assert_eq!(metas.len(), 3);
        let int = Type::con("Prelude", "Int");
        let error = Row::one(Path::new("Test", "Error"));
        let captures = Caps::atom(Var::Named("region".into()));
        checker
            .unify(&Type::Var(metas[&40].clone()), &int)
            .expect("type instance");
        checker
            .bind_row(id(&metas[&41]), error.clone())
            .expect("error row instance");
        checker
            .bind_caps(id(&metas[&42]), captures.clone())
            .expect("capture row instance");
        assert_eq!(
            checker.zonk(&existing),
            existing,
            "imported variables must not alias an existing slot"
        );
        assert_eq!(
            checker.zonk(&imported),
            Type::Tuple(Rc::from([
                Type::fun(
                    int.clone(),
                    Stage::Runtime(Row::none(), error.clone()),
                    Type::Captured(Rc::new(int), captures)
                ),
                Type::Errors(error),
            ]))
        );
    }

    #[test]
    fn imports_preserve_field_tail_exclusions_and_scheme_premises() {
        let decls = Decls::default();
        let mut checker = Checker::new(&decls);
        let source = Type::Forall(Rc::new(Scheme {
            vars: Vec::new(),
            body: Type::Record(Fields {
                fields: BTreeMap::new(),
                tail: Some(Var::Meta(70)),
                excluded: BTreeSet::from(["removed".into()]),
            }),
            outlives: vec![(Caps::var(Var::Meta(71)), Type::Var(Var::Meta(72)))],
            premises: vec![Premise::Overlay(Box::new([
                Type::Var(Var::Meta(72)),
                Type::Var(Var::Meta(72)),
                Type::Var(Var::Meta(72)),
            ]))],
        }));
        let mut metas = HashMap::new();
        let Type::Forall(imported) =
            checker.import_traced_type(&source, &mut metas, &BTreeSet::new())
        else {
            panic!("scheme")
        };
        assert_eq!(
            imported.outlives[0],
            (Caps::var(metas[&71].clone()), Type::Var(metas[&72].clone()))
        );
        assert_eq!(
            imported.premises[0],
            Premise::Overlay(Box::new([
                Type::Var(metas[&72].clone()),
                Type::Var(metas[&72].clone()),
                Type::Var(metas[&72].clone())
            ]))
        );
        let tail = Type::Record(Fields {
            fields: BTreeMap::new(),
            tail: Some(metas[&70].clone()),
            excluded: BTreeSet::new(),
        });
        let actual = Type::Record(Fields {
            fields: BTreeMap::from([
                ("kept".into(), Type::con("Prelude", "Bool")),
                ("removed".into(), Type::con("Prelude", "Int")),
            ]),
            tail: None,
            excluded: BTreeSet::new(),
        });
        checker.unify(&tail, &actual).expect("record row instance");
        let Type::Record(fields) = checker.zonk(&imported.body) else {
            panic!("record")
        };
        assert_eq!(
            fields.fields,
            BTreeMap::from([("kept".into(), Type::con("Prelude", "Bool"))])
        );
        assert!(fields.tail.is_none());
    }
    #[test]
    fn imports_preserve_region_kind_from_the_original_trace() {
        use crate::check::Inst;
        use crate::check::trace::{Node, Trace};
        use crate::types::Kind;

        let mut decls = Decls::default();
        decls.claim_send(Path::new("Opaque", "Handle"));
        let mut original = Checker::new(&decls);
        let Inst::Type(region) = original.fresh_inst(&Kind::Region) else {
            panic!("region")
        };
        let bounded = Type::Bounded(
            Rc::new(Type::app(Type::con("Opaque", "Handle"), region)),
            Caps::default(),
        );
        let trace = original.zonk_trace(&Trace::from([(
            0,
            Node {
                inferred: Some(bounded),
                ..Node::default()
            },
        )]));
        let node = &trace[&0];
        let mut target = Checker::new(&decls);
        let mut metas = HashMap::new();
        let imported = target.import_traced_type(
            node.inferred.as_ref().expect("type"),
            &mut metas,
            &node.region_metas,
        );
        let variable = metas.values().next().expect("region meta");
        assert!(target.is_region(variable));
        assert_eq!(
            target.reach(&imported),
            Caps::atom(variable.clone()),
            "a region remains reachable through a value bound"
        );
    }
}
