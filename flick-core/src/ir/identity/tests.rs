use std::collections::BTreeMap;

use super::canonical_body;
use crate::ir::tests::lower_text;

#[test]
fn shadowed_and_pattern_binders_hash_by_position() {
    fn bodies(source: &str) -> Vec<super::CanonicalBody> {
        let module = lower_text("Scope", source).expect("checked definitions");
        let origins = BTreeMap::from([
            ("Prelude".to_owned(), "std".to_owned()),
            ("Scope".to_owned(), "workspace:scope".to_owned()),
        ]);
        module
            .items
            .iter()
            .filter_map(|item| canonical_body(item, &origins))
            .collect()
    }
    let source = "module Scope exposing (first, second)\n\
        first : Int -> (Int, Int) -> Int\n\
        let first x = fun (x, y) -> x\n\
        second : Int -> (Int, Int) -> Int\n\
        let second outer = fun (inner, spare) -> inner\n";
    let same = bodies(source);
    assert_eq!(same.len(), 2);
    assert_eq!(same[0].bytes(), same[1].bytes());
    assert_eq!(same[0].hash(), same[1].hash());
    let captured = bodies(&source.replace(" -> inner", " -> outer"));
    assert_ne!(same[0].hash(), captured[1].hash());
}
