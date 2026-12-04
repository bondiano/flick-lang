//! Translation preserves union laws independently of operand order.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

use flick_core::types as fc;

use super::Types;
use crate::syntax::Path;
use crate::types::{Row, Type, Var};

#[test]
fn unrestricted_row_union_clears_exclusions_in_both_orders() {
    let params = HashMap::new();
    let types = Types::new(&params);
    let row = |ty: &fc::Type| types.row(ty);
    let variable = fc::Type::Var("e".into());
    let label = Path::new("Test", "Missing");
    let excluded = fc::Type::Without {
        row: Box::new(variable.clone()),
        gone: vec![fc::Elem::named("Test.Missing")],
    };
    let var = Var::Named("e".into());
    assert_eq!(
        row(&excluded).less,
        BTreeSet::from([(var.clone(), label.clone())])
    );
    let named = fc::Type::Row(fc::Row {
        entries: vec![(
            fc::Elem::named("Test.Missing"),
            fc::Type::app(
                fc::Type::con("Test", "Missing"),
                fc::Type::con("Prelude", "Int"),
            ),
        )],
        tail: Some(Box::new(excluded.clone())),
        ..fc::Row::default()
    });
    for (restricted, expected_elems) in [
        (excluded, BTreeMap::new()),
        (
            named,
            [(label, Rc::from([Type::con("Prelude", "Int")]))].into(),
        ),
    ] {
        let expected = Row {
            elems: expected_elems,
            ..Row::var(var.clone())
        };
        for (left, right) in [
            (restricted.clone(), variable.clone()),
            (variable.clone(), restricted.clone()),
        ] {
            assert_eq!(
                row(&fc::Type::Union(Box::new(left), Box::new(right))),
                expected
            );
        }
    }
}

#[test]
fn record_tail_subtraction_retains_the_tail_and_removed_labels() {
    let params = HashMap::new();
    let types = Types::new(&params);
    let row = fc::Row {
        entries: vec![(fc::Elem::named("old"), fc::Type::con("Prelude", "String"))],
        tail: Some(Box::new(fc::Type::Without {
            row: Box::new(fc::Type::Var("r".into())),
            gone: vec![fc::Elem::named("old"), fc::Elem::named("removed")],
        })),
        ..fc::Row::default()
    };
    let translated = types.fields(&row);
    assert_eq!(translated.tail, Some(Var::Named("r".into())));
    assert_eq!(
        translated.excluded,
        BTreeSet::from(["old".into(), "removed".into()])
    );
    assert_eq!(translated.fields["old"], Type::con("Prelude", "String"));
}

#[test]
fn predicate_parameter_keeps_its_field_type() {
    let params = HashMap::new();
    let types = Types::new(&params);
    let constraint = fc::Type::app(fc::Type::Var("p".into()), fc::Type::con("Prelude", "Int"));
    assert_eq!(
        types.constraint(&constraint),
        Type::app(
            Type::Var(Var::Named("p".into())),
            Type::con("Prelude", "Int")
        )
    );
}

#[test]
fn lookup_and_has_key_use_only_the_matching_unshadowed_lacks() {
    use flick_core::types::lang::Lang;

    let params = HashMap::new();
    let outer = Types::new(&params);
    let call = |op, args| {
        fc::Type::Index(Box::new(fc::Index::Apply {
            fun: fc::Fun::Builtin(fc::Builtin::Row(op)),
            args,
        }))
    };
    let query = |item, label: &str, record: &fc::Type| {
        let args = vec![fc::Type::Symbol(label.into()), record.clone()];
        if item == Lang::Lacks {
            fc::Type::apps(fc::Type::lang(item), args)
        } else {
            call(item, args)
        }
    };
    let record = |name: &str, tail: &str| {
        fc::Type::Record(fc::Row {
            entries: vec![(fc::Elem::named(name), fc::Type::con("Prelude", "Int"))],
            tail: Some(Box::new(fc::Type::Var(tail.into()))),
            ..fc::Row::default()
        })
    };
    let computed = |tail: &str| {
        call(
            Lang::RowMapTypes,
            vec![
                fc::Type::con("Prelude", "Option"),
                fc::Type::Var(tail.into()),
            ],
        )
    };
    let computed_given = outer.under(&[], &[query(Lang::Lacks, "id", &computed("r"))]);
    let r = record("name", "r");
    let given = outer.under(&[], &[query(Lang::Lacks, "id", &r)]);
    let shadowed = given.under(
        &[fc::Binder {
            name: "r".into(),
            kind: fc::Kind::Row(Box::new(fc::Kind::Type)),
        }],
        &[],
    );
    for (op, missing, present) in [
        (
            Lang::RowLookup,
            Lang::RowNone,
            fc::Type::app(
                fc::Type::lang(Lang::RowSome),
                fc::Type::con("Prelude", "Int"),
            ),
        ),
        (Lang::RowHasKey, Lang::RowNo, fc::Type::lang(Lang::RowYes)),
    ] {
        let none = outer.ty(&fc::Type::lang(missing));
        let id = query(op, "id", &r);
        assert_eq!(given.ty(&id), none);
        assert_eq!(computed_given.ty(&query(op, "id", &computed("r"))), none);
        assert_ne!(computed_given.ty(&query(op, "id", &computed("s"))), none);
        assert_ne!(computed_given.ty(&id), none);
        assert_eq!(given.ty(&query(op, "id", &record("value", "r"))), none);
        assert_ne!(outer.ty(&id), none);
        assert_eq!(shadowed.ty(&id), outer.ty(&id));
        for unknown in [
            query(op, "other", &r),
            query(op, "id", &record("name", "s")),
        ] {
            assert_eq!(given.ty(&unknown), outer.ty(&unknown));
            assert_ne!(given.ty(&unknown), none);
        }
        assert_eq!(
            given.ty(&query(op, "id", &record("id", "r"))),
            outer.ty(&present)
        );
    }
}
