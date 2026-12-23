//! Erased premises for right-biased structural record union.

use std::collections::BTreeMap;
use std::mem;

use super::{Check, Checker, PremiseNeed, error};
use crate::types::{Fields, Premise, Type};

impl Checker<'_> {
    pub(super) fn need_overlay(&mut self, relation: [Type; 3]) {
        self.need_premise(Premise::Overlay(Box::new(relation)));
    }

    /// Records a premise of an instance, decided once its types are known.
    pub(super) fn need_premise(&mut self, premise: Premise) {
        self.premises.push(PremiseNeed {
            premise,
            givens: self.premise_givens.clone(),
            learned: self.branch_givens(),
        });
    }

    pub(super) fn solve_overlays(&mut self, finish: bool) -> Check<()> {
        loop {
            let pending = mem::take(&mut self.premises);
            let mut changed = false;
            for need in pending {
                if let Premise::Overlay(relation) = &need.premise
                    && self.solve_overlay(relation, &need.givens)?
                {
                    changed = true;
                } else {
                    self.premises.push(need);
                }
            }
            if !changed {
                break;
            }
        }
        if finish
            && let Some([a, b, out]) = self.premises.iter().find_map(|need| match &need.premise {
                Premise::Overlay(relation) => Some(&**relation),
                Premise::Holds(..) | Premise::ErrorsHold(..) => None,
            })
        {
            return error(
                "Overlay",
                format!(
                    "cannot establish record overlay `{}` `{}` -> `{}`",
                    self.zonk(a),
                    self.zonk(b),
                    self.zonk(out)
                ),
            );
        }
        Ok(())
    }

    fn solve_overlay(&mut self, [a, b, out]: &[Type; 3], givens: &[Premise]) -> Check<bool> {
        let left = self.resolve(a);
        let right = self.resolve(b);
        for given in givens {
            let Premise::Overlay(relation) = given else {
                continue;
            };
            let [ga, gb, result] = &**relation;
            if self.resolve(ga) == left && self.resolve(gb) == right {
                self.unify(out, result)?;
                return Ok(true);
            }
        }
        let shape = |ty: &Type| -> Check<Option<Fields>> {
            match ty {
                Type::Record(fields) => Ok(Some(fields.clone())),
                Type::Var(_) => Ok(None),
                _ => error(
                    "Overlay",
                    format!("record spread needs a structural record, got `{ty}`"),
                ),
            }
        };
        let (Some(left), Some(right)) = (shape(&left)?, shape(&right)?) else {
            return Ok(false);
        };
        let (left, right) = (self.zonk_fields(&left), self.zonk_fields(&right));
        if left.tail.is_none() && left.fields.is_empty() {
            self.unify(out, b)?;
            return Ok(true);
        }
        if right.tail.is_none() && right.fields.is_empty() {
            self.unify(out, a)?;
            return Ok(true);
        }
        // An unknown right tail can replace any known left field.
        if right.tail.is_some() {
            return Ok(false);
        }
        let mut excluded = left.excluded;
        if left.tail.is_some() {
            excluded.extend(right.fields.keys().cloned());
        }
        let mut fields = left
            .fields
            .into_iter()
            .map(|(label, field)| (label, self.project_part(a, field)))
            .collect::<BTreeMap<_, _>>();
        for (label, field) in right.fields {
            fields.insert(label, self.project_part(b, field));
        }
        let open = left.tail.is_some();
        let result = Type::Record(Fields {
            fields,
            tail: left.tail,
            excluded,
        });
        // Unknown retained fields carry the whole operand's storage bound too.
        let result = if open {
            self.project_part(a, result)
        } else {
            result
        };
        self.unify(out, &result)?;
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::decls::Decls;
    use crate::syntax::{Name, Path, Term};
    use crate::types::{Caps, Scheme, Var};
    use std::collections::{BTreeMap, BTreeSet};
    use std::rc::Rc;

    fn record(fields: impl IntoIterator<Item = (&'static str, Type)>) -> Type {
        Type::Record(Fields {
            fields: fields
                .into_iter()
                .map(|(label, ty)| (Name::from(label), ty))
                .collect(),
            tail: None,
            excluded: BTreeSet::new(),
        })
    }

    #[test]
    fn resolved_tail_cannot_replace_the_overlay_winner() {
        let decls = Decls::default();
        let mut checker = Checker::new(&decls);
        let variable = Var::Meta(checker.meta());
        let int = Type::con("Prelude", "Int");
        let string = Type::con("Prelude", "String");
        let open = Type::Record(Fields {
            fields: BTreeMap::new(),
            tail: Some(variable),
            excluded: BTreeSet::new(),
        });
        let result = checker.fresh();
        checker.need_overlay([
            open.clone(),
            record([("old", string.clone())]),
            result.clone(),
        ]);
        checker
            .solve_overlays(true)
            .expect("known-right overlay solves with an open left");
        checker
            .unify(
                &open,
                &record([("old", int.clone()), ("kept", int.clone())]),
            )
            .expect("instantiate input");
        let expected = record([("old", string), ("kept", int)]);
        checker
            .unify(&result, &expected)
            .expect("overwritten tail field keeps its replacement type");
    }

    #[test]
    fn surviving_fields_preserve_capture_bounds_from_either_operand() {
        let decls = Decls::default();
        let mut checker = Checker::new(&decls);
        let hidden = Type::Con(Path::new("Opaque", "Value"));
        let cap = Caps::atom(Var::Named("region".into()));
        let bounded = Type::Bounded(Rc::new(record([("item", hidden.clone())])), cap.clone());
        let other = record([("scalar", Type::con("Prelude", "Int"))]);
        for (left, right) in [(bounded.clone(), other.clone()), (other, bounded)] {
            let result = checker.fresh();
            checker.need_overlay([left, right, result.clone()]);
            checker.solve_overlays(true).expect("closed overlay");
            let Type::Record(fields) = checker.resolve(&result) else {
                panic!("record result")
            };
            assert_eq!(
                fields.fields["item"],
                Type::Bounded(Rc::new(hidden.clone()), cap.clone())
            );
        }
    }
    #[test]
    fn open_retained_tail_preserves_the_whole_record_bound() {
        let decls = Decls::default();
        let mut checker = Checker::new(&decls);
        let cap = Caps::atom(Var::Named("region".into()));
        let left = Type::Bounded(
            Rc::new(Type::Record(Fields {
                fields: BTreeMap::from([("old".into(), Type::con("Prelude", "Int"))]),
                tail: Some(Var::Named("rest".into())),
                excluded: BTreeSet::new(),
            })),
            cap.clone(),
        );
        let result = checker.fresh();
        checker.need_overlay([
            left.clone(),
            record([("old", Type::con("Prelude", "String"))]),
            result.clone(),
        ]);
        checker
            .solve_overlays(true)
            .expect("open left with closed right solves");
        assert!(matches!(checker.zonk(&result), Type::Bounded(_, bound) if bound == cap));
        assert_eq!(checker.reach(&result), cap);
        for (a, b) in [(record([]), left.clone()), (left.clone(), record([]))] {
            let result = checker.fresh();
            checker.need_overlay([a, b, result.clone()]);
            checker
                .solve_overlays(true)
                .expect("empty operand is an identity");
            assert_eq!(checker.zonk(&result), left);
        }
    }
    #[test]
    fn retained_open_tail_cannot_escape_its_scope_but_overwritten_closed_storage_can() {
        let decls = Decls::default();
        let cap = Caps::atom(Var::Named("region".into()));
        for open in [true, false] {
            let mut checker = Checker::new(&decls);
            let left = Type::Bounded(
                Rc::new(Type::Record(Fields {
                    fields: BTreeMap::from([("old".into(), Type::con("Opaque", "Value"))]),
                    tail: open.then(|| Var::Named("rest".into())),
                    excluded: BTreeSet::new(),
                })),
                cap.clone(),
            );
            checker
                .locals
                .push(("source".into(), Scheme::new(Vec::new(), left)));
            let body = Term::Overlay(
                Rc::new(Term::Var("source".into())),
                Rc::new(Term::Record(Rc::from([(
                    "old".into(),
                    Term::string("safe"),
                )]))),
            );
            let result = checker.scope(&"region".into(), &body, None);
            if open {
                assert_eq!(
                    result
                        .expect_err("retained unknown storage must not escape")
                        .rule,
                    "Scope"
                );
            } else {
                let result = result.expect("all captured storage was overwritten");
                assert!(checker.reach(&result).is_empty());
            }
        }
    }
    #[test]
    fn conditional_overlay_refines_its_shared_tail_without_a_cycle() {
        let decls = Decls::default();
        for reverse in [false, true] {
            let mut checker = Checker::new(&decls);
            let tail = Var::Meta(checker.meta());
            let original = Type::Record(Fields {
                fields: BTreeMap::from([("title".into(), Type::con("Prelude", "String"))]),
                tail: Some(tail.clone()),
                excluded: BTreeSet::new(),
            });
            let updated = Type::Record(Fields {
                fields: BTreeMap::from([
                    ("title".into(), Type::con("Prelude", "String")),
                    ("read".into(), Type::con("Prelude", "Bool")),
                ]),
                tail: Some(tail),
                excluded: BTreeSet::from(["read".into(), "forbidden".into()]),
            });
            let (a, b) = if reverse {
                (&original, &updated)
            } else {
                (&updated, &original)
            };
            checker
                .unify(a, b)
                .expect("conditional refines the input row");
            let wrong = record([
                ("title", Type::con("Prelude", "String")),
                ("read", Type::con("Prelude", "String")),
            ]);
            assert!(
                checker.unify(&original, &wrong).is_err(),
                "refinement keeps the replacement type"
            );
            let forbidden = record([
                ("title", Type::con("Prelude", "String")),
                ("read", Type::con("Prelude", "Bool")),
                ("forbidden", Type::con("Prelude", "Bool")),
            ]);
            assert!(
                checker.unify(&original, &forbidden).is_err(),
                "other omitted labels stay absent"
            );
        }
    }
}
