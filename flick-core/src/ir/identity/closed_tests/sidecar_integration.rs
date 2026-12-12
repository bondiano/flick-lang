//! End-to-end `SemanticSidecar`, `Compilation::close_code_groups`, `Dict::Value`,
//! multi-module import-level decoupling, facade re-export, and generative functor site tests.

use std::path::Path;

use super::{assert_all_groups_round_trip, materialize_fixture};
use crate::ir::identity::{
    ClosedCode, CodeMemberId, DefId, InstanceId, ModuleId, ModuleIdentity, PackageOrigins,
    SidecarError, close_program_with_sidecar,
};

const BASE_MOD: &str = "\
module App.Base exposing (used, unused)

used : Int -> Int
let used x = x * 2 + 10

unused : Int -> Int
let unused x = x * 2 + 99
";

const FACADE_MOD: &str = "\
module App.Facade exposing (used)

import App.Base exposing (used)
";

const SIG_MOD: &str = "\
module App.Sig exposing (Cfg)

type module Cfg =
  bias : Int
";

const TEMPLATE_MOD: &str = "\
module App.Make(C : App.Sig.Cfg) : Out

import App.Sig

type module Out =
  shift : Int -> Int
  double_shift : Int -> Int

shift : Int -> Int
let shift x = x * 2 + C.bias

double_shift : Int -> Int
let double_shift x = shift (shift x)
";

const ARG_A_MOD: &str = "\
module App.ArgA exposing (bias)

bias : Int
let bias = 1
";

const ARG_B_MOD: &str = "\
module App.ArgB exposing (bias)

bias : Int
let bias = 2
";

const MAIN_MOD: &str = "\
module App.Main exposing (SiteA, SiteB, via_facade, via_sites, independent)

import App.Facade exposing (used)
import App.Make
import App.ArgA
import App.ArgB

module SiteA = App.Make(App.ArgA)
module SiteB = App.Make(App.ArgB)

via_facade : Int -> Int
let via_facade x = used (x + 1)

via_sites : Int -> Int
let via_sites x = SiteA.double_shift x + SiteB.double_shift x

independent : Int -> Int
let independent x = x * 5 + 1
";

fn multi_module_files(base: &str) -> [(&'static str, &str); 7] {
    [
        ("src/App/Base.fl", base),
        ("src/App/Facade.fl", FACADE_MOD),
        ("src/App/Sig.fl", SIG_MOD),
        ("src/App/Make.fl", TEMPLATE_MOD),
        ("src/App/ArgA.fl", ARG_A_MOD),
        ("src/App/ArgB.fl", ARG_B_MOD),
        ("src/App/Main.fl", MAIN_MOD),
    ]
}

#[test]
fn named_dictionary_dict_value_edit_updates_caller_code_hash_preserving_body_hash() {
    let classes_mod = "\
module App.Classes exposing (..)

class Label a =
  label : a -> String

type module CustomLabel =
  type Item
  dict : Label.Dict Item
  instance Label Item from dict
";
    let provider_v1 = "\
module App.Provider exposing (..)

import App.Classes exposing (..)

type alias Item = Int

dict : Label.Dict Item
let dict = Label.dictionary { label = fun _ -> \"v1\" }
";
    let provider_v2 = provider_v1.replace("\"v1\"", "\"v2\"");
    let worker_mod = "\
module App.Worker(L : App.Classes.CustomLabel) : Out

import App.Classes exposing (..)

type module Out =
  render : L.Item -> String

render : L.Item -> String
let render x = \"[\" ++ label x ++ \"]\"
";
    let main_mod = "\
module App.DictMain exposing (Applied, call_render)

import App.Classes exposing (CustomLabel)
import App.Provider
import App.Worker

module Applied = App.Worker(App.Provider)

call_render : Int -> String
let call_render n = Applied.render (n + 1)
";
    let close_for = |provider: &str| {
        let (_, _, prog, sidecar) = materialize_fixture(
            Path::new("/workspace/dictval"),
            "workspace:dictval",
            &[
                ("src/App/Classes.fl", classes_mod),
                ("src/App/Provider.fl", provider),
                ("src/App/Worker.fl", worker_mod),
                ("src/App/DictMain.fl", main_mod),
            ],
            &["src/App/DictMain.fl"],
        );
        close_program_with_sidecar(&prog, &sidecar).expect("dict_value sidecar closure")
    };

    let c1 = close_for(provider_v1);
    let c2 = close_for(&provider_v2);
    assert_all_groups_round_trip(&c1);
    assert_all_groups_round_trip(&c2);

    let dict_id = CodeMemberId::value("workspace:dictval", "App.Provider", "dict");
    let render_id = CodeMemberId::value_at(
        "workspace:dictval",
        "App.Worker",
        "render",
        Some(ModuleId::try_new("workspace:dictval", "App.DictMain.Applied").expect("Applied")),
    );
    let call_render_id = CodeMemberId::value("workspace:dictval", "App.DictMain", "call_render");

    // `dict` body changed; `Applied.render` (which dispatches via `Dict::Value`) and `call_render`
    // both retain their exact local `BodyHash` while receiving updated closed `CodeHash`es.
    assert_ne!(c1.body_hash(&dict_id), c2.body_hash(&dict_id));
    assert_eq!(c1.body_hash(&render_id), c2.body_hash(&render_id));
    assert_eq!(c1.body_hash(&call_render_id), c2.body_hash(&call_render_id));
    assert_ne!(c1.get(&dict_id), c2.get(&dict_id));
    assert_ne!(c1.get(&render_id), c2.get(&render_id));
    assert_ne!(c1.get(&call_render_id), c2.get(&call_render_id));
}

fn assert_import_level_decoupling(
    baseline: &ClosedCode,
    via_facade_def: &DefId,
    independent_def: &DefId,
) {
    let entries = ["src/App/Main.fl"];

    let unused_edited = BASE_MOD.replace("x * 2 + 99", "x * 2 + 100");
    let (_, _, prog_unused, sidecar_unused) = materialize_fixture(
        Path::new("/checkout-one/repo"),
        "workspace:proj",
        &multi_module_files(&unused_edited),
        &entries,
    );
    let closed_unused =
        close_program_with_sidecar(&prog_unused, &sidecar_unused).expect("unused edit closure");
    assert_eq!(
        baseline.get_def(via_facade_def),
        closed_unused.get_def(via_facade_def)
    );
    assert_eq!(
        baseline.get_def(independent_def),
        closed_unused.get_def(independent_def)
    );

    let used_edited = BASE_MOD.replace("x * 2 + 10", "x * 2 + 11");
    let (_, _, prog_used, sidecar_used) = materialize_fixture(
        Path::new("/checkout-one/repo"),
        "workspace:proj",
        &multi_module_files(&used_edited),
        &entries,
    );
    let closed_used =
        close_program_with_sidecar(&prog_used, &sidecar_used).expect("used edit closure");
    let via_facade_id = CodeMemberId::from_def_id(via_facade_def).expect("value id");
    assert_eq!(
        baseline.body_hash(&via_facade_id),
        closed_used.body_hash(&via_facade_id)
    );
    assert_ne!(
        baseline.get_def(via_facade_def),
        closed_used.get_def(via_facade_def)
    );
    assert_eq!(
        baseline.get_def(independent_def),
        closed_used.get_def(independent_def)
    );
}

#[test]
fn sidecar_compilation_multi_module_functor_sites_and_facade_close_deterministically() {
    let entries = ["src/App/Main.fl"];
    let files = multi_module_files(BASE_MOD);
    let (_, comp_a, prog_a, sidecar_a) = materialize_fixture(
        Path::new("/checkout-one/repo"),
        "workspace:proj",
        &files,
        &entries,
    );
    let (_, comp_b, _, _) = materialize_fixture(
        Path::new("/var/ci/checkout-two"),
        "workspace:proj",
        &files,
        &entries,
    );

    let origins = PackageOrigins::new("workspace:proj")
        .expect("origin")
        .with_builtins();
    let closed_sidecar = close_program_with_sidecar(&prog_a, &sidecar_a).expect("sidecar closure");
    let closed_comp_a = comp_a.close_code_groups(&origins).expect("comp closure a");
    let closed_comp_b = comp_b.close_code_groups(&origins).expect("comp closure b");
    assert_all_groups_round_trip(&closed_sidecar);

    // Checkout relocation produces byte-identical CodeGroups and CodeRefs.
    assert_eq!(closed_sidecar, closed_comp_a);
    assert_eq!(closed_comp_a, closed_comp_b);

    // Generative module applications retain distinct application-site CodeMemberIds.
    let first_site_shift = CodeMemberId::value_at(
        "workspace:proj",
        "App.Make",
        "shift",
        Some(ModuleId::try_new("workspace:proj", "App.Main.SiteA").expect("SiteA")),
    );
    let second_site_shift = CodeMemberId::value_at(
        "workspace:proj",
        "App.Make",
        "shift",
        Some(ModuleId::try_new("workspace:proj", "App.Main.SiteB").expect("SiteB")),
    );
    let ref_a = closed_sidecar.get(&first_site_shift).expect("SiteA.shift");
    let ref_b = closed_sidecar.get(&second_site_shift).expect("SiteB.shift");
    assert_ne!(ref_a.group, ref_b.group);

    let main_contracts = sidecar_a
        .contracts()
        .module("App.Main")
        .expect("App.Main contracts");
    let via_facade_def = &main_contracts
        .declaration_by_name("via_facade")
        .expect("via_facade")
        .def_id;
    let via_sites_def = &main_contracts
        .declaration_by_name("via_sites")
        .expect("via_sites")
        .def_id;
    let independent_def = &main_contracts
        .declaration_by_name("independent")
        .expect("independent")
        .def_id;
    assert!(closed_sidecar.get_def(via_facade_def).is_some());
    assert!(closed_sidecar.get_def(via_sites_def).is_some());
    assert!(closed_sidecar.get_def(independent_def).is_some());

    assert_import_level_decoupling(&closed_sidecar, via_facade_def, independent_def);
}

#[test]
fn sidecar_closure_rejects_tampering_and_resolves_instance_ids() {
    let inst_src = "\
module App.InstOnly exposing (Show1(..), show_int)
class Show1 a =
  show1 : a -> String
instance Show1 Int =
  let show1 _ = \"one\"
show_int : Int -> String
let show_int n = show1 (n + 1)
";
    let (_, _, inst_prog, inst_sidecar) = materialize_fixture(
        Path::new("/checkout-one/repo"),
        "workspace:instonly",
        &[("src/App/InstOnly.fl", inst_src)],
        &["src/App/InstOnly.fl"],
    );
    let closed_inst =
        close_program_with_sidecar(&inst_prog, &inst_sidecar).expect("inst sidecar closure");
    assert_all_groups_round_trip(&closed_inst);
    let inst_id = InstanceId::try_new(
        ModuleIdentity::Source(
            ModuleId::try_new("workspace:instonly", "App.InstOnly").expect("mod"),
        ),
        "Show1 Int",
    )
    .expect("instance id");
    assert!(closed_inst.get_instance(&inst_id).is_some());

    let mut bad_sidecar = inst_sidecar;
    bad_sidecar.ir_version = "0.0.0-tampered".into();
    assert!(matches!(
        close_program_with_sidecar(&inst_prog, &bad_sidecar),
        Err(SidecarError::IrVersionMismatch { .. })
    ));
}

#[test]
fn sidecar_closure_tracks_quantified_superclass_lambda_and_apply_instance_refs() {
    let make_src = |id_tag: &str, wrap_tag: &str| {
        format!(
            "\
module App.QuantScc exposing (Boxed(..), WrapTrans(..), Id(..), Wrap(..), use_wrap_id, run_wrap, independent)
class Boxed f =
  describe : f Int -> String
class (forall m. Boxed m => Boxed (t m)) => WrapTrans (t : (Type -> Type) -> Type -> Type) =
  wrap_id : Id Int -> t Id Int
type Id a = Id a
type Wrap m a = Wrap (m a)
instance Boxed Id =
  let describe (Id _) = \"{id_tag}\"
instance Boxed m => Boxed (Wrap m) =
  let describe (Wrap inner) = \"{wrap_tag}:\" ++ describe inner
instance WrapTrans Wrap =
  let wrap_id inner = Wrap inner
use_wrap_id : forall t. WrapTrans t => t Id Int -> String
let use_wrap_id x = describe x
run_wrap : Int -> String
let run_wrap n = use_wrap_id (Wrap (Id n))
independent : Int -> Int
let independent x = x + 1
"
        )
    };
    let (_, _, prog_a, sidecar_a) = materialize_fixture(
        Path::new("/checkout-one/repo"),
        "workspace:quantscc",
        &[("src/App/QuantScc.fl", &make_src("id1", "w1"))],
        &["src/App/QuantScc.fl"],
    );
    let (_, _, prog_b, sidecar_b) = materialize_fixture(
        Path::new("/checkout-one/repo"),
        "workspace:quantscc",
        &[("src/App/QuantScc.fl", &make_src("id1", "w2"))],
        &["src/App/QuantScc.fl"],
    );
    let (_, _, prog_c, sidecar_c) = materialize_fixture(
        Path::new("/checkout-one/repo"),
        "workspace:quantscc",
        &[("src/App/QuantScc.fl", &make_src("id2", "w1"))],
        &["src/App/QuantScc.fl"],
    );

    let closed_a = close_program_with_sidecar(&prog_a, &sidecar_a).expect("quant closure a");
    let closed_b = close_program_with_sidecar(&prog_b, &sidecar_b).expect("quant closure b");
    let closed_c = close_program_with_sidecar(&prog_c, &sidecar_c).expect("quant closure c");
    assert_all_groups_round_trip(&closed_a);
    assert_all_groups_round_trip(&closed_b);
    assert_all_groups_round_trip(&closed_c);

    let mod_id =
        ModuleIdentity::Source(ModuleId::try_new("workspace:quantscc", "App.QuantScc").expect("m"));
    let boxed_wrap = InstanceId::try_new(mod_id.clone(), "Boxed (Wrap m)").expect("boxed wrap");
    let wrap_trans = InstanceId::try_new(mod_id, "WrapTrans Wrap").expect("wrap trans");
    let use_wrap_id = CodeMemberId::value("workspace:quantscc", "App.QuantScc", "use_wrap_id");
    let run_wrap = CodeMemberId::value("workspace:quantscc", "App.QuantScc", "run_wrap");
    let independent = CodeMemberId::value("workspace:quantscc", "App.QuantScc", "independent");

    // 1. Editing `Boxed (Wrap m)` propagates through `WrapTrans Wrap`'s quantified superclass
    //    `Dict::Lambda` and on to `run_wrap`, leaving polymorphic `use_wrap_id` and `independent`
    //    unchanged.
    assert_ne!(
        closed_a.get_instance(&boxed_wrap).expect("bw a"),
        closed_b.get_instance(&boxed_wrap).expect("bw b")
    );
    assert_ne!(
        closed_a.get_instance(&wrap_trans).expect("wt a"),
        closed_b.get_instance(&wrap_trans).expect("wt b")
    );
    assert_ne!(
        closed_a.get(&run_wrap).expect("rw a"),
        closed_b.get(&run_wrap).expect("rw b")
    );
    assert_eq!(
        closed_a.get(&use_wrap_id).expect("uw a"),
        closed_b.get(&use_wrap_id).expect("uw b")
    );
    assert_eq!(
        closed_a.get(&independent).expect("ind a"),
        closed_b.get(&independent).expect("ind b")
    );

    // 2. Editing `Boxed Id` propagates through `use_wrap_id`'s `Dict::Apply` argument
    //    (`Dict::Instance("Boxed Id")` recorded by `body_dict::encode_apply_dict_for_body`),
    //    while leaving `independent` unchanged.
    assert_ne!(
        closed_a.get(&use_wrap_id).expect("uw a"),
        closed_c.get(&use_wrap_id).expect("uw c")
    );
    assert_ne!(
        closed_a.get(&run_wrap).expect("rw a"),
        closed_c.get(&run_wrap).expect("rw c")
    );
    assert_eq!(
        closed_a.get(&independent).expect("ind a"),
        closed_c.get(&independent).expect("ind c")
    );
}
