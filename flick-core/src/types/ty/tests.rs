use crate::types::Elided;
use std::hash::{DefaultHasher, Hash, Hasher};

use super::{ArrowStage, Effects, Lang, Stage, Type};

#[test]
fn direct_changes_the_stage_and_not_the_type() {
    let plain = Effects::new(Type::empty_row(), Type::empty_row());
    let direct = Effects {
        direct: true,
        ..plain.clone()
    };
    let hash = |e: &Effects| {
        let mut hasher = DefaultHasher::new();
        e.hash(&mut hasher);
        hasher.finish()
    };
    assert_eq!(plain, direct);
    assert_eq!(hash(&plain), hash(&direct));
    assert_eq!(plain.stage(), Stage::Runtime);
    assert_eq!(direct.stage(), Stage::Sync);
    // an interface of the default mode does not change
    let json = |e: &Effects| serde_json::to_string(e).expect("serializes");
    assert!(!json(&plain).contains("direct"));
    assert!(json(&direct).contains("\"direct\":true"));
    let read: Effects = serde_json::from_str(&json(&direct)).expect("reads");
    assert!(read.direct);
}

#[test]
fn provides_does_not_affect_effects_equality_and_serializes_when_present() {
    let plain = Effects::new(Type::empty_row(), Type::empty_row());
    let providing = Effects {
        provides: Some(Type::con("App", "Greeter")),
        ..plain.clone()
    };
    let hash = |e: &Effects| {
        let mut hasher = DefaultHasher::new();
        e.hash(&mut hasher);
        hasher.finish()
    };
    assert_eq!(plain, providing);
    assert_eq!(hash(&plain), hash(&providing));
    let json = |e: &Effects| serde_json::to_string(e).expect("serializes");
    assert!(!json(&plain).contains("provides"));
    assert!(json(&providing).contains("\"provides\""));
    let read: Effects = serde_json::from_str(&json(&providing)).expect("reads");
    assert_eq!(read.provides, Some(Type::con("App", "Greeter")));
}

#[test]
fn substitution_preserves_capture_qualification_kind() {
    for value in [false, true] {
        let ty = Type::Captured {
            ty: Box::new(Type::Var("a".into())),
            captures: Box::new(Type::Var("c".into())),
            value,
            elided: Elided::default(),
        };
        let substituted = ty.substitute(&[
            ("a".into(), Type::lang(Lang::Float)),
            ("c".into(), Type::empty_row()),
        ]);
        assert_eq!(
            substituted,
            Type::Captured {
                ty: Box::new(Type::lang(Lang::Float)),
                captures: Box::new(Type::empty_row()),
                value,
                elided: Elided::default(),
            }
        );
    }
}

#[test]
fn solved_pure_arrows_have_one_canonical_form_with_stage_preserved() {
    use crate::iface::Namespace;
    use crate::ir::tests::check_text;
    use crate::types::builtins;
    use crate::types::env::Form;

    let src = "\
module PureCanonical exposing (..)

service Clock =
  tick : Unit ->{} Int

type alias Empty = {}

empty_alias : Unit ->{...Empty} Int
let empty_alias () = 1

make : forall r e. (Int ->{r; e} Int) -> List (Int ->{r; e} Int)
let make f = [f]

use_list : List (Int -> Int) -> Int
let use_list xs = match xs with
  | [f] -> f 1
  | _ -> 0

call_list : Int
let call_list = use_list (make (+ 1))
";
    let (ir_mod, iface) = check_text("PureCanonical", src).expect("module checks");

    // `Clock.tick` has canonical `effects: None` with `ArrowStage::Runtime`,
    // and compares equal to `Unit -> Int` under plain `==`.
    let clock_def = iface
        .find(Namespace::Type, "Clock")
        .and_then(|e| e.definition.as_ref())
        .expect("Clock service");
    let Form::Service { operations, .. } = &clock_def.form else {
        panic!("expected Service form");
    };
    let tick_ty = &operations[0].ty;
    assert_eq!(
        tick_ty,
        &Type::pure_fun(Type::lang(Lang::Unit), Type::lang(Lang::Int))
    );
    assert!(
        matches!(
            tick_ty,
            Type::Fun {
                effects: None,
                stage: ArrowStage::Runtime,
                ..
            }
        ),
        "expected canonical pure arrow with Runtime stage, got {tick_ty:?}"
    );

    // Every exported type (including `Clock.tick`, `empty_alias`, and builtins)
    // has zero unnormalized pure arrows and zero unsettled `Widened` stages.
    let assert_canonical = |ty: &Type, label: &str| {
        assert!(
            !ty.has_unnormalized_pure_arrow(),
            "{label} has an unnormalized pure arrow: {ty:?}"
        );
        assert!(
            !ty.contains(&mut |t| matches!(
                t,
                Type::Fun {
                    stage: ArrowStage::Widened(_),
                    ..
                }
            )),
            "{label} has an unsettled Widened stage: {ty:?}"
        );
    };
    for export in &iface.exports {
        if let Some(ty) = &export.scheme {
            assert_canonical(ty, &export.entity.name);
        }
        if let Some(def) = &export.definition {
            match &def.form {
                Form::Alias { body, .. } => assert_canonical(body, &export.entity.name),
                Form::Service { operations, .. } => {
                    for op in operations {
                        assert_canonical(&op.ty, &op.name);
                    }
                }
                _ => {}
            }
        }
    }
    for builtin in builtins() {
        for export in &builtin.exports {
            if let Some(ty) = &export.scheme {
                assert_canonical(ty, &format!("{}.{}", builtin.module, export.entity.name));
            }
        }
    }

    // `use_list (make (fun x -> x))` instantiates `List (Int ->{r; e} Int)` at
    // empty rows (`effects: None, stage: ArrowStage::Runtime`) and still lowers
    // a container lift (`Lift { from: Runtime, to: Pure }`) inside `call_list`.
    let call_list = ir_mod
        .items
        .iter()
        .find(|item| matches!(&item.kind, flick_ir::ItemKind::Value { name, .. } if name == "call_list"))
        .expect("call_list item");
    let rendered = format!("{call_list:?}");
    assert!(
        rendered.contains("Lift") && rendered.contains("Runtime") && rendered.contains("Pure"),
        "expected List Runtime->Pure stage lift in lowered call_list IR, got {rendered}"
    );
}
