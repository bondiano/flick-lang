//! Tests proving runtime code SCCs stay decoupled from type-inference groups and propagate
//! dictionary/instance method edits (`Dict::Instance`, superclasses, defaults, explicit dicts).

use super::{assert_all_groups_round_trip, close_single_module};
use crate::ir::identity::{CodeMemberId, CodeTarget};

/// Single `rec { ... }` type-inference group whose runtime call graph splits into three distinct
/// code SCCs: `{even, odd}` (mutual), `{helper}` (self-recursive), and `{wrapper}` (acyclic caller).
const SPLIT_REC_SOURCE: &str = "\
module SplitRec exposing (helper, even, odd, wrapper)

rec {
  helper : Int -> Int
  let helper n = if n <= 0 then 0 else helper (n - 1)

  even : Int -> Bool
  let even n = if n == 0 then true else odd (n - 1)

  odd : Int -> Bool
  let odd n = if n == 0 then false else even (n - 1)

  wrapper : Int -> Bool
  let wrapper n = even (helper n)
}
";

#[test]
fn coarser_inference_rec_group_splits_into_exact_runtime_code_sccs_with_precise_invalidation() {
    let base = close_single_module("SplitRec", "workspace:split", SPLIT_REC_SOURCE);
    assert_all_groups_round_trip(&base);

    let helper = CodeMemberId::value("workspace:split", "SplitRec", "helper");
    let even = CodeMemberId::value("workspace:split", "SplitRec", "even");
    let odd = CodeMemberId::value("workspace:split", "SplitRec", "odd");
    let wrapper = CodeMemberId::value("workspace:split", "SplitRec", "wrapper");

    // Exact SCC membership and deterministic emission order: G0 = {even, odd}, G1 = {helper}, G2 = {wrapper}.
    assert_eq!(base.groups().len(), 3);
    let helper_ref = base.get(&helper).expect("helper");
    let even_ref = base.get(&even).expect("even");
    let odd_ref = base.get(&odd).expect("odd");
    let wrapper_ref = base.get(&wrapper).expect("wrapper");
    assert_eq!(base.groups()[0].hash(), even_ref.group);
    assert_eq!(base.groups()[1].hash(), helper_ref.group);
    assert_eq!(base.groups()[2].hash(), wrapper_ref.group);

    assert_eq!(even_ref.group, odd_ref.group);
    assert_ne!(helper_ref.group, even_ref.group);
    assert_ne!(wrapper_ref.group, even_ref.group);
    assert_ne!(wrapper_ref.group, helper_ref.group);

    // Exact member indices inside each SCC.
    assert_eq!(helper_ref.member, 0);
    assert_eq!((even_ref.member, odd_ref.member), (0, 1));
    assert_eq!(wrapper_ref.member, 0);

    // Exact internal/external targets.
    assert_eq!(
        base.group(helper_ref.group)
            .expect("helper group")
            .members()[0]
            .targets,
        vec![CodeTarget::Internal { member: 0 }]
    );
    let mutual = base.group(even_ref.group).expect("even/odd group");
    assert_eq!(
        mutual.members()[0].targets,
        vec![CodeTarget::Internal { member: 1 }]
    );
    assert_eq!(
        mutual.members()[1].targets,
        vec![CodeTarget::Internal { member: 0 }]
    );
    assert_eq!(
        base.group(wrapper_ref.group)
            .expect("wrapper group")
            .members()[0]
            .targets,
        vec![
            CodeTarget::External(even_ref),
            CodeTarget::External(helper_ref),
        ]
    );

    // Edit 1: editing `wrapper` invalidates ONLY `wrapper`, leaving `{helper}` and `{even, odd}` untouched.
    let edit_wrapper = close_single_module(
        "SplitRec",
        "workspace:split",
        &SPLIT_REC_SOURCE.replace("even (helper n)", "even (helper (n + 1))"),
    );
    assert_ne!(base.get(&wrapper), edit_wrapper.get(&wrapper));
    assert_eq!(base.get(&helper), edit_wrapper.get(&helper));
    assert_eq!(base.get(&even), edit_wrapper.get(&even));
    assert_eq!(base.get(&odd), edit_wrapper.get(&odd));

    // Edit 2: editing `helper` invalidates `helper` and `wrapper` (preserving wrapper's BodyHash),
    // while `{even, odd}` stays completely untouched despite sharing the same `rec { ... }` block.
    let edit_helper = close_single_module(
        "SplitRec",
        "workspace:split",
        &SPLIT_REC_SOURCE.replace("then 0 else helper", "then 1 else helper"),
    );
    assert_ne!(base.body_hash(&helper), edit_helper.body_hash(&helper));
    assert_ne!(base.get(&helper), edit_helper.get(&helper));
    assert_eq!(base.body_hash(&wrapper), edit_helper.body_hash(&wrapper));
    assert_ne!(base.get(&wrapper), edit_helper.get(&wrapper));
    assert_eq!(base.get(&even), edit_helper.get(&even));
    assert_eq!(base.get(&odd), edit_helper.get(&odd));

    // Edit 3: editing `odd` invalidates `{even, odd}` and `wrapper` (preserving `even` & `wrapper`
    // BodyHashes), while `{helper}` stays completely untouched.
    let edit_odd = close_single_module(
        "SplitRec",
        "workspace:split",
        &SPLIT_REC_SOURCE.replace("then false else even", "then true else even"),
    );
    assert_ne!(base.body_hash(&odd), edit_odd.body_hash(&odd));
    assert_eq!(base.body_hash(&even), edit_odd.body_hash(&even));
    assert_eq!(base.body_hash(&wrapper), edit_odd.body_hash(&wrapper));
    assert_ne!(base.get(&even), edit_odd.get(&even));
    assert_ne!(base.get(&odd), edit_odd.get(&odd));
    assert_ne!(base.get(&wrapper), edit_odd.get(&wrapper));
    assert_eq!(base.get(&helper), edit_odd.get(&helper));
}

#[test]
fn separate_inference_phases_function_and_instance_merge_into_one_runtime_scc() {
    let base_src = "\
module InstCycle exposing (Step(..), bump, run)

class Step a =
  step : a -> Int

instance Step Int =
  let step n = if n <= 0 then 0 else bump (n - 1)

bump : Int -> Int
let bump n = if n <= 0 then 1 else step (n - 1)

run : Int -> Int
let run n = bump (n + 2)
";
    let edited_src = base_src.replace("then 0 else bump", "then 9 else bump");

    let before = close_single_module("InstCycle", "workspace:instcycle", base_src);
    let after = close_single_module("InstCycle", "workspace:instcycle", &edited_src);
    assert_all_groups_round_trip(&before);
    assert_all_groups_round_trip(&after);

    let bump = CodeMemberId::value("workspace:instcycle", "InstCycle", "bump");
    let step_inst = CodeMemberId::instance("workspace:instcycle", "InstCycle", "Step Int");
    let run = CodeMemberId::value("workspace:instcycle", "InstCycle", "run");

    // `bump` and `instance Step Int` were checked in separate compiler phases (no `rec` group),
    // yet condense into one 2-member runtime SCC (`Value` at slot 0, `Instance` at slot 1).
    let bump_ref = before.get(&bump).expect("bump");
    let inst_ref = before.get(&step_inst).expect("Step Int");
    let run_ref = before.get(&run).expect("run");
    assert_eq!(bump_ref.group, inst_ref.group);
    assert_eq!((bump_ref.member, inst_ref.member), (0, 1));
    assert_ne!(run_ref.group, bump_ref.group);

    let cycle_group = before.group(bump_ref.group).expect("cycle group");
    assert_eq!(
        cycle_group.members()[0].targets,
        vec![CodeTarget::Internal { member: 1 }]
    );
    assert_eq!(
        cycle_group.members()[1].targets,
        vec![CodeTarget::Internal { member: 0 }]
    );

    // Editing `instance Step Int`'s method body preserves `bump` and `run` BodyHashes while
    // updating `Step Int`'s InstanceHash and the closed CodeHash of `Step Int`, `bump`, and `run`.
    assert_eq!(before.body_hash(&bump), after.body_hash(&bump));
    assert_eq!(before.body_hash(&run), after.body_hash(&run));
    assert_ne!(
        before.instance_hash(&step_inst),
        after.instance_hash(&step_inst)
    );
    assert_ne!(before.get(&step_inst), after.get(&step_inst));
    assert_ne!(before.get(&bump), after.get(&bump));
    assert_ne!(before.get(&run), after.get(&run));
}

const DICT_REF_SOURCE: &str = "\
module DictRef exposing (..)

class Tag a =
  tag : a -> String
  banner : a -> String
  let banner x = \"[\" ++ tag x ++ \"]\"

class Tag a => RichTag a =
  rich : a -> String

instance Tag Int =
  let tag _ = \"int\"

instance Tag a => Tag (Option a) =
  let tag opt =
    match opt with
    | Some x -> tag x
    | None -> \"none\"

instance RichTag Int =
  let rich n = banner n

custom_tag : Tag.Dict Int
let custom_tag = Tag.dictionary { tag = fun _ -> \"custom\"; banner = fun _ -> \"[custom]\" }

use_int : Int -> String
let use_int n = tag n

use_opt : Option Int -> String
let use_opt o = tag o

use_rich : Int -> String
let use_rich n = rich n

use_any : Tag a => a -> String
let use_any x = tag x

use_custom : Tag.Dict Int
let use_custom = custom_tag
";

#[test]
fn dictionary_and_instance_method_edits_update_caller_code_hash_preserving_body_hash() {
    let base = close_single_module("DictRef", "workspace:dictref", DICT_REF_SOURCE);
    assert_all_groups_round_trip(&base);

    let tag_int = CodeMemberId::instance("workspace:dictref", "DictRef", "Tag Int");
    let tag_opt = CodeMemberId::instance("workspace:dictref", "DictRef", "Tag (Option a)");
    let rich_int = CodeMemberId::instance("workspace:dictref", "DictRef", "RichTag Int");
    let default_banner = CodeMemberId::value("workspace:dictref", "DictRef", "$default_Tag_banner");
    let use_int = CodeMemberId::value("workspace:dictref", "DictRef", "use_int");
    let use_opt = CodeMemberId::value("workspace:dictref", "DictRef", "use_opt");
    let use_rich = CodeMemberId::value("workspace:dictref", "DictRef", "use_rich");
    let use_any = CodeMemberId::value("workspace:dictref", "DictRef", "use_any");
    let use_custom = CodeMemberId::value("workspace:dictref", "DictRef", "use_custom");
    let custom_tag = CodeMemberId::value("workspace:dictref", "DictRef", "custom_tag");

    for id in [
        &tag_int,
        &tag_opt,
        &rich_int,
        &default_banner,
        &custom_tag,
        &use_int,
        &use_opt,
        &use_rich,
        &use_any,
        &use_custom,
    ] {
        assert!(base.get(id).is_some(), "expected closed CodeRef for {id:?}");
    }

    // 1. Edit `instance Tag Int` method body -> propagates to `use_int`, `use_opt`, and `use_rich`
    //    (via superclass `Tag Int`), while all callers keep identical BodyHash and `use_custom` /
    //    `use_any` remain unchanged!
    let edit_inst = close_single_module(
        "DictRef",
        "workspace:dictref",
        &DICT_REF_SOURCE.replace("let tag _ = \"int\"", "let tag _ = \"integer\""),
    );
    assert_ne!(
        base.instance_hash(&tag_int),
        edit_inst.instance_hash(&tag_int)
    );
    assert_ne!(base.get(&tag_int), edit_inst.get(&tag_int));
    assert_ne!(base.get(&use_int), edit_inst.get(&use_int));
    assert_ne!(base.get(&use_opt), edit_inst.get(&use_opt));
    assert_ne!(base.get(&rich_int), edit_inst.get(&rich_int));
    assert_ne!(base.get(&use_rich), edit_inst.get(&use_rich));
    assert_eq!(base.body_hash(&use_int), edit_inst.body_hash(&use_int));
    assert_eq!(base.body_hash(&use_opt), edit_inst.body_hash(&use_opt));
    assert_eq!(base.body_hash(&use_rich), edit_inst.body_hash(&use_rich));
    assert_eq!(base.get(&use_custom), edit_inst.get(&use_custom));
    assert_eq!(base.get(&use_any), edit_inst.get(&use_any));

    // 2. Edit class default method `banner` -> propagates through `$default_Tag_banner` to
    //    `Tag Int` (which uses the default) and `use_rich`, preserving callers' BodyHashes!
    let edit_default = close_single_module(
        "DictRef",
        "workspace:dictref",
        &DICT_REF_SOURCE.replace("\"[\" ++ tag x ++ \"]\"", "\"<\" ++ tag x ++ \">\""),
    );
    assert_ne!(
        base.body_hash(&default_banner),
        edit_default.body_hash(&default_banner)
    );
    assert_ne!(base.get(&tag_int), edit_default.get(&tag_int));
    assert_ne!(base.get(&use_rich), edit_default.get(&use_rich));
    assert_eq!(base.body_hash(&use_rich), edit_default.body_hash(&use_rich));
    assert_eq!(base.get(&use_custom), edit_default.get(&use_custom));

    // 3. Edit explicit dictionary `custom_tag` -> updates `use_custom`'s CodeHash while
    //    preserving `use_custom`'s BodyHash and leaving `use_int` untouched!
    let edit_custom = close_single_module(
        "DictRef",
        "workspace:dictref",
        &DICT_REF_SOURCE.replace("\"custom\"", "\"custom-v2\""),
    );
    assert_ne!(
        base.body_hash(&custom_tag),
        edit_custom.body_hash(&custom_tag)
    );
    assert_eq!(
        base.body_hash(&use_custom),
        edit_custom.body_hash(&use_custom)
    );
    assert_ne!(base.get(&use_custom), edit_custom.get(&use_custom));
    assert_eq!(base.get(&use_int), edit_custom.get(&use_int));
}
