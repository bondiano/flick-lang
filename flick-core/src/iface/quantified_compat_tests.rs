//! Pinned compatibility, roundtrip, and contract tests for quantified
//! superclasses in `.iface` files.

use std::collections::BTreeMap;
use std::slice::from_ref;

use super::*;
use crate::api_diff::{self, Bump};
use crate::build;
use crate::resolve::{self, Module};
use crate::source::SourceMap;
use crate::types::{
    self, ForeignBackendSpec, Form, Kind, ModuleNominalKind, ModuleRequirement, Ownership, Type,
    check_module_contract,
};
use crate::{ir, syntax};

const QUANT_PRODUCER: &str = "\
module Compat.Quant exposing (MonadTrans(..), ReaderT(..), run_reader, Inspect(..), LinWrap(..), LinBox(..), CapTag(..), CapLift(..), TransContract)

/// A transformer lifting any monad into a monad stack.
class (forall m. Monad m => Monad (t m)) => MonadTrans (t : (Type -> Type) -> Type -> Type) =
  lift : forall c m a. Monad m => (m a)^c -> (t m a)^c

type ReaderT r m a = ReaderT (r -> m a)

run_reader : (ReaderT r m a)^c -> r^d -> (m a)^(c + d)
let run_reader (ReaderT f) r = f r

instance Functor m => Functor (ReaderT r m) =
  let map f (ReaderT g) = ReaderT (fun r -> map f (g r))

instance Applicative m => Applicative (ReaderT r m) =
  let pure x = ReaderT (fun _ -> pure x)
  let map2 f (ReaderT ga) (ReaderT gb) = ReaderT (fun r -> map2 f (ga r) (gb r))

instance Monad m => Monad (ReaderT r m) =
  let flat_map f (ReaderT g) = ReaderT (fun r -> flat_map (fun a -> run_reader (f a) r) (g r))

instance MonadTrans (ReaderT r) =
  let lift ma = ReaderT (fun _ -> ma)

class Inspect (linear a) =
  inspect_tag : a -> String

class (forall (linear a). Inspect a => Inspect (f a)) => LinWrap (linear f : Type -> Type) =
  lin_mark : forall (linear a). Inspect a => f a -> String

linear type LinBox a = LinBox a

instance Inspect Int =
  let inspect_tag _ = \"int\"

instance Inspect a => Inspect (LinBox a) =
  let inspect_tag (LinBox x) = inspect_tag x

instance LinWrap LinBox =
  let lin_mark box = inspect_tag box

class CapTag a =
  cap_tag : a -> Int

class (forall s a. CapTag a => CapTag ((a -> Int)^{s})) => CapLift (f : Type -> Type) =
  cap_lift : forall c a. CapTag a => a^c -> (f a)^c

type module TransContract =
  class (forall m. Monad m => Monad (t m)) => MonadTrans (t : (Type -> Type) -> Type -> Type) =
    lift : forall c m a. Monad m => (m a)^c -> (t m a)^c
";

const QUANT_CONSUMER: &str = "\
module Compat.Use exposing (lifted_double, lin_check, run_example)
import Compat.Quant exposing (MonadTrans(..), ReaderT(..), run_reader, Inspect(..), LinWrap(..), LinBox(..))

lifted_double : (MonadTrans t, MonadTrans u, Monad m) => Int -> (m Int)^c -> (t (u m) Int)^c
let lifted_double delta ma = map (+ delta) (lift (lift ma))

run_example : Int -> Option Int
let run_example x = run_reader (run_reader (lifted_double 5 (Some x)) 10) 20

lin_check : Int -> String
let lin_check n = lin_mark (LinBox n)
";

pub(super) fn check_and_lower(
    name: &str,
    text: &str,
    imports: &BTreeMap<String, Interface>,
) -> (Interface, ir::Module) {
    let mut sources = SourceMap::default();
    let file = sources.add(format!("{name}.fl"), text);
    let parse = syntax::parse(text, file);
    assert!(
        parse.diagnostics.is_empty(),
        "parse {name}: {:?}",
        parse.diagnostics
    );
    let syntax = resolve::module_syntax(&parse.tree, text, file);
    let module = Module {
        name,
        file,
        text,
        tree: &parse.tree,
        syntax: &syntax,
        generated: resolve::NO_GENERATED,
    };
    let lookup = |m: &str| imports.get(m).cloned();
    let (mut interface, mut diagnostics) = resolve::resolve(&module, &lookup);
    let local = |m: &str| m == name;
    let options = types::Options {
        local: &local,
        limits: types::Limits::default(),
        no_let_assert: false,
        thresholds: types::Thresholds::default(),
        watched: types::Watched::none(),
        stages_by_class: false,
        foreign_backend: ForeignBackendSpec::default_js(),
        validate_foreign_metadata: true,
        native_overrides: None,
        plugin_attributes: &[],
    };
    let (type_diags, typing) =
        types::check_typed(&module, &lookup, types::builtins(), options, &mut interface);
    diagnostics.extend(type_diags);
    diagnostics.retain(|d| !d.unnecessary());
    assert!(diagnostics.is_empty(), "check {name}: {diagnostics:?}");
    let lowered = ir::lower(&module, &typing).expect("lower module");
    let published = build::interface(&lowered, &interface, None, &[], &lookup)
        .expect("published ABI interface");
    (published, lowered)
}

#[test]
fn quantified_superclass_iface_roundtrip_and_separate_module_check() {
    let (producer, lowered) = check_and_lower("Compat.Quant", QUANT_PRODUCER, &BTreeMap::new());
    let wire = write(&producer).expect("serialize Compat.Quant .iface");
    let decoded = read(wire.as_bytes(), "Compat.Quant").expect("decode Compat.Quant .iface");
    assert_eq!(decoded, producer);

    // Higher-kinded quantified superclass, binder kind, and capture-polymorphic method survive.
    let trans_def = decoded
        .find(Namespace::Type, "MonadTrans")
        .and_then(|e| e.definition.as_ref())
        .expect("MonadTrans definition");
    let monad_kind = Kind::arrow(Kind::Type, Kind::Type);
    assert_eq!(
        trans_def.kind,
        Kind::arrow(
            Kind::arrow(monad_kind.clone(), monad_kind.clone()),
            Kind::Constraint
        )
    );
    assert!(matches!(
        &trans_def.form,
        Form::Class { supers, .. }
            if supers.len() == 1
                && matches!(
                    &supers[0],
                    Type::Forall { vars, constraints, .. }
                        if vars.len() == 1
                            && vars[0].kind == monad_kind
                            && constraints.len() == 1
                )
    ));

    // Ownership-qualified quantified superclass preserves both class param and binder ownership.
    let lin_def = decoded
        .find(Namespace::Type, "LinWrap")
        .and_then(|e| e.definition.as_ref())
        .expect("LinWrap definition");
    assert!(matches!(
        &lin_def.form,
        Form::Class { param_ownership, supers, .. }
            if param_ownership == &[Ownership::Linear]
                && supers.len() == 1
                && matches!(
                    &supers[0],
                    Type::Forall { vars, .. }
                        if vars.len() == 1 && vars[0].ownership == Ownership::Linear
                )
    ));

    // Capture-qualified quantified superclass preserves Region binder and capture row.
    let cap_def = decoded
        .find(Namespace::Type, "CapLift")
        .and_then(|e| e.definition.as_ref())
        .expect("CapLift definition");
    assert!(matches!(
        &cap_def.form,
        Form::Class { supers, .. }
            if supers.len() == 1
                && matches!(
                    &supers[0],
                    Type::Forall { vars, .. }
                        if vars.iter().any(|v| v.kind == Kind::Region)
                )
    ));

    // Dictionary ABI records superclass slots for quantified superclass instances.
    let abi = decoded.abi.as_ref().expect("populated ABI");
    assert!(
        abi.dictionaries.iter().any(|d| {
            d.instance.contains("MonadTrans") && d.supers.iter().any(|s| s == "Monad")
        }),
        "expected Monad superclass slot in ABI: {:?}",
        abi.dictionaries
    );

    // Lowered IR uses Dict::Lambda in instance supers.
    assert!(
        lowered.items.iter().any(|item| matches!(
            &item.kind,
            flick_ir::ItemKind::Instance { info, .. }
                if info.supers.iter().any(|(_, d)| matches!(d, flick_ir::Dict::Lambda { .. }))
        )),
        "expected Dict::Lambda in MonadTrans instance supers"
    );

    // Type-module class contract roundtrips and matches the deserialized producer interface.
    let contract_def = decoded
        .find(Namespace::Type, "TransContract")
        .and_then(|e| e.definition.as_ref())
        .expect("TransContract definition");
    assert!(matches!(
        &contract_def.form,
        Form::ModuleContract { requirements }
            if requirements.iter().any(|r| matches!(
                r,
                ModuleRequirement::Nominal {
                    name,
                    category: ModuleNominalKind::Class,
                    definition: Some(_),
                    ..
                } if name == "MonadTrans"
            ))
    ));
    assert_eq!(check_module_contract(contract_def, &decoded), []);

    // Separate-module check using ONLY the deserialized .iface (no producer source).
    let imports = BTreeMap::from([("Compat.Quant".to_owned(), decoded)]);
    let (_consumer, consumer_ir) = check_and_lower("Compat.Use", QUANT_CONSUMER, &imports);
    let consumer_json = serde_json::to_string(&consumer_ir).expect("consumer IR json");
    assert!(
        consumer_json.contains("\"Apply\""),
        "consumer IR must apply quantified superclass dictionary lambda"
    );
}

#[test]
fn quantified_superclass_edit_sensitivity_matrix() {
    let (base, _) = check_and_lower("Compat.Quant", QUANT_PRODUCER, &BTreeMap::new());
    let base_fp = fingerprint(&base).expect("base fingerprint");

    // Edit 1a: comment-only edit preserves fingerprint and produces Bump::Patch.
    let comment_src = QUANT_PRODUCER.replace(
        "/// A transformer lifting any monad into a monad stack.",
        "/// Updated doc comment only.",
    );
    let (commented, _) = check_and_lower("Compat.Quant", &comment_src, &BTreeMap::new());
    assert_eq!(fingerprint(&commented).expect("comment fp"), base_fp);
    assert_eq!(
        api_diff::bump(&api_diff::diff(from_ref(&base), from_ref(&commented))),
        Bump::Patch
    );

    // Edit 1b: quantified binder alpha-rename (`m -> n`) is API-compatible (Bump::Patch)
    // while intentionally updating the exact .iface fingerprint because source binder names
    // remain persisted for diagnostics and re-export fidelity.
    let alpha_src = QUANT_PRODUCER.replace(
        "class (forall m. Monad m => Monad (t m)) => MonadTrans",
        "class (forall n. Monad n => Monad (t n)) => MonadTrans",
    );
    let (alpha, _) = check_and_lower("Compat.Quant", &alpha_src, &BTreeMap::new());
    assert_eq!(
        api_diff::bump(&api_diff::diff(from_ref(&base), from_ref(&alpha))),
        Bump::Patch
    );
    assert_ne!(fingerprint(&alpha).expect("alpha fp"), base_fp);

    // Edit 2a: quantified head change (`Monad (t m)` -> `Functor (t m)`) changes fingerprint and is Major.
    let head_src = QUANT_PRODUCER.replace(
        "class (forall m. Monad m => Monad (t m)) => MonadTrans",
        "class (forall m. Monad m => Functor (t m)) => MonadTrans",
    );
    let (head_changed, _) = check_and_lower("Compat.Quant", &head_src, &BTreeMap::new());
    assert_ne!(fingerprint(&head_changed).expect("head fp"), base_fp);
    assert_eq!(
        api_diff::bump(&api_diff::diff(from_ref(&base), from_ref(&head_changed))),
        Bump::Major
    );

    // Edit 2b: quantified premise change (`CapTag a` -> `Eq a`) changes fingerprint and is Major.
    let premise_src = QUANT_PRODUCER.replace(
        "class (forall s a. CapTag a => CapTag ((a -> Int)^{s})) => CapLift",
        "class (forall s a. Eq a => CapTag ((a -> Int)^{s})) => CapLift",
    );
    let (premise_changed, _) = check_and_lower("Compat.Quant", &premise_src, &BTreeMap::new());
    assert_ne!(fingerprint(&premise_changed).expect("premise fp"), base_fp);
    assert_eq!(
        api_diff::bump(&api_diff::diff(from_ref(&base), from_ref(&premise_changed))),
        Bump::Major
    );

    // Edit 2c: capture-row contract change (`{s}` -> `{}`) changes fingerprint and is Major.
    let capture_src = QUANT_PRODUCER.replace(
        "class (forall s a. CapTag a => CapTag ((a -> Int)^{s})) => CapLift",
        "class (forall a. CapTag a => CapTag (a -> Int)) => CapLift",
    );
    let (capture_changed, _) = check_and_lower("Compat.Quant", &capture_src, &BTreeMap::new());
    assert_ne!(fingerprint(&capture_changed).expect("capture fp"), base_fp);
    assert_eq!(
        api_diff::bump(&api_diff::diff(from_ref(&base), from_ref(&capture_changed))),
        Bump::Major
    );

    // Edit 2d: ownership relaxation change on LinWrap changes fingerprint and is Major.
    let own_src = QUANT_PRODUCER.replace(
        "class (forall (linear a). Inspect a => Inspect (f a)) => LinWrap (linear f : Type -> Type) =",
        "class (forall (linear a). Inspect a => Inspect (f a)) => LinWrap (f : Type -> Type) =",
    );
    let (own_changed, _) = check_and_lower("Compat.Quant", &own_src, &BTreeMap::new());
    assert_ne!(fingerprint(&own_changed).expect("own fp"), base_fp);
    assert_eq!(
        api_diff::bump(&api_diff::diff(from_ref(&base), from_ref(&own_changed))),
        Bump::Major
    );
}

#[test]
fn pinned_quantified_iface_compat_fixtures_match_expected_matrix() {
    use std::fs;
    use std::path::Path;

    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/compat/quantified");
    let v62_path = dir.join("iface_v62_quantified.json");

    // Legacy pre-#1965 and #1965 v51 fixtures through v61 fail cleanly by version.
    for (fixture, module, version) in [
        ("iface_v51_pre1965_plain.json", "Compat.Plain", 51),
        ("iface_v51_1965_quantified.json", "Compat.Trans1965", 51),
        ("iface_v52_quantified.json", "Compat.Quant", 52),
        ("iface_v53_quantified.json", "Compat.Quant", 53),
        ("iface_v54_quantified.json", "Compat.Quant", 54),
        ("iface_v55_quantified.json", "Compat.Quant", 55),
        ("iface_v56_quantified.json", "Compat.Quant", 56),
        ("iface_v57_quantified.json", "Compat.Quant", 57),
        ("iface_v58_quantified.json", "Compat.Quant", 58),
        ("iface_v59_quantified.json", "Compat.Quant", 59),
        ("iface_v60_quantified.json", "Compat.Quant", 60),
        ("iface_v61_quantified.json", "Compat.Quant", 61),
    ] {
        let bytes = fs::read(dir.join(fixture)).unwrap_or_else(|e| panic!("read {fixture}: {e}"));
        let err = read(&bytes, module).expect_err("an older version must be rejected");
        assert!(
            err.contains(&format!("`iface-version` {version}")),
            "{fixture}: expected version mismatch, got {err}"
        );
    }

    // Future v63 fixture with unknown Form variant fails cleanly by version (not serde error).
    let v63_bytes = fs::read(dir.join("iface_v63_future_unknown_form.json")).expect("read v63");
    let v63_err = read(&v63_bytes, "Compat.Future").expect_err("v63 must be rejected");
    assert!(
        v63_err.contains("`iface-version` 63"),
        "expected version mismatch for v63, got {v63_err}"
    );

    // Current pinned v62 fixture decodes, roundtrips, matches fresh compilation, and checks Compat.Use.
    let v62_text = fs::read_to_string(&v62_path).expect("read v62");
    let decoded = read(v62_text.as_bytes(), "Compat.Quant").expect("read pinned v62");
    assert_eq!(write(&decoded).expect("re-serialize v62"), v62_text);
    let (fresh, _) = check_and_lower("Compat.Quant", QUANT_PRODUCER, &BTreeMap::new());
    assert_eq!(
        decoded, fresh,
        "pinned v62 fixture must match fresh compilation"
    );

    let imports = BTreeMap::from([("Compat.Quant".to_owned(), decoded.clone())]);
    let _ = check_and_lower("Compat.Use", QUANT_CONSUMER, &imports);

    // Type-module class contract checks against alpha-renamed class parameter and binder.
    let contract_def = decoded
        .find(Namespace::Type, "TransContract")
        .and_then(|e| e.definition.as_ref())
        .expect("TransContract");
    let renamed_src = QUANT_PRODUCER
        .replace(
            "class (forall m. Monad m => Monad (t m)) => MonadTrans (t : (Type -> Type) -> Type -> Type) =\n  lift : forall c m a. Monad m => (m a)^c -> (t m a)^c",
            "class (forall n. Monad n => Monad (u n)) => MonadTrans (u : (Type -> Type) -> Type -> Type) =\n  lift : forall c n a. Monad n => (n a)^c -> (u n a)^c",
        );
    let (renamed_iface, _) = check_and_lower("Compat.Quant", &renamed_src, &BTreeMap::new());
    assert_eq!(
        check_module_contract(contract_def, &renamed_iface),
        [],
        "alpha-renamed class parameter and quantified binder must satisfy type module contract"
    );

    // Wrong quantified superclass head fails type module contract cleanly.
    let wrong_head_src = QUANT_PRODUCER.replace(
        "class (forall m. Monad m => Monad (t m)) => MonadTrans",
        "class (forall m. Monad m => Functor (t m)) => MonadTrans",
    );
    let (wrong_head_iface, _) = check_and_lower("Compat.Quant", &wrong_head_src, &BTreeMap::new());
    assert!(
        !check_module_contract(contract_def, &wrong_head_iface).is_empty(),
        "mismatched quantified superclass head must fail type module contract"
    );

    // Compiler mismatch on v62 reports compiler error, and malformed v62 fails without panicking.
    let wrong_compiler = v62_text.replace(
        &format!("\"compiler\": \"{}\"", crate::VERSION),
        "\"compiler\": \"0.0.1\"",
    );
    let compiler_err =
        read(wrong_compiler.as_bytes(), "Compat.Quant").expect_err("wrong compiler must fail");
    assert!(
        compiler_err.contains("written by flick 0.0.1"),
        "unexpected compiler error: {compiler_err}"
    );
    let malformed = format!(
        "{{\"iface-version\": {IFACE_VERSION}, \"compiler\": \"{}\", \"module\": \"Compat.Quant\", \"exports\": [{{\"definition\": {{\"form\": \"unknown-form\"}}}}]}}",
        crate::VERSION
    );
    assert!(read(malformed.as_bytes(), "Compat.Quant").is_err());
}
