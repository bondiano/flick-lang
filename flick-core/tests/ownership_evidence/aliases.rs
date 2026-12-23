//! Which record updates may write into the record they start from.

use std::collections::BTreeSet;

use super::*;

#[test]
fn constructors_retain_record_arguments_before_later_updates() {
    let source = "\
module App.Main exposing (separate, together)

type alias Point = { x : Int }
type Shape = Box Point | Both Point Point

separate : Int -> List Shape
let separate n =
  let r = { x = n }
  [Box r, Box { ...r; x = n + 1 }]

together : Int -> Shape
let together n =
  let r = { x = n }
  Both r { ...r; x = n + 1 }
";
    let (compilation, _) = compile_modules(&[("App/Main.fl", source)]);
    let module = &compilation.modules[0].ir;
    let plan = ModuleOwnershipPlan::for_module(module, &|_, _| None);
    assert_eq!(plan.stats.exclusive_updates, 0, "{:?}", plan.stats);
    assert_eq!(plan.stats.declined_shared, 2, "{:?}", plan.stats);
}

/// The fixture runs on every target; here, which record each update reuses.
#[test]
fn an_update_reuses_only_a_record_nothing_refers_to() {
    let source = include_str!("../../../tests/run/codegen/record_update_alias.fl");
    let (compilation, _) = compile_modules(&[("App/Main.fl", source)]);
    let module = &compilation.modules[0].ir;
    let plan = ModuleOwnershipPlan::for_module(module, &|_, _| None);
    let reused: BTreeSet<(&str, &str)> = plan
        .evidence
        .iter()
        .filter_map(|claim| match &claim.site {
            OwnershipSite::RecordUpdate { binding, .. } => Some((claim.item.as_str(), &**binding)),
            _ => None,
        })
        .collect();
    let expected = [
        ("alone", "b"),
        ("alone", "c"),
        ("nested", "base"),
        ("returned", "b"),
        ("swapped", "b"),
        ("unpacked", "b"),
    ];
    assert_eq!(reused, BTreeSet::from(expected));
}
