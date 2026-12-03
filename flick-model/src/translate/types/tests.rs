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
