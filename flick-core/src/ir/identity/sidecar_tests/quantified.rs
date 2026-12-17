//! Quantified-superclass `SemanticSidecar` roundtrip, alpha-invariance, and
//! edit-discrimination tests.

use std::path::Path;

use super::{check_fixture_errors, materialize_fixture};
use crate::diagnostics::codes;
use crate::ir::identity::{
    DecodeLimits, EvidenceMode, InstanceEvidenceKind, SemanticSidecar, close_program_with_sidecar,
    decode_canonical, encode_canonical, validate_sidecar,
};

const QUANT_PRODUCER: &str = "\
module App.Trans exposing (MonadTrans(..), ReaderT(..), run_reader)

/// Quantified transformer class.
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
";

const QUANT_CONSUMER: &str = "\
module App.Use exposing (lifted_add, run_it)
import App.Trans exposing (MonadTrans(..), ReaderT(..), run_reader)

lifted_add : (MonadTrans t, MonadTrans u, Monad m) => Int -> (m Int)^c -> (t (u m) Int)^c
let lifted_add delta ma = map (+ delta) (lift (lift ma))

run_it : Int -> Option Int
let run_it x = run_reader (run_reader (lifted_add 7 (Some x)) 1) 2
";

fn materialize_quant(producer: &str) -> (flick_ir::Program, SemanticSidecar) {
    let root = Path::new("/checkout-quant/project");
    let (_, _, program, sidecar) = materialize_fixture(
        root,
        "workspace:quant",
        &[
            ("src/App/Trans.fl", producer),
            ("src/App/Use.fl", QUANT_CONSUMER),
        ],
        &["src/App/Trans.fl", "src/App/Use.fl"],
    );
    (program, sidecar)
}

#[test]
fn quantified_superclass_sidecar_roundtrips_and_is_alpha_invariant() {
    let (program, base_sidecar) = materialize_quant(QUANT_PRODUCER);

    let bytes = base_sidecar.encode_canonical().expect("encode sidecar");
    let raw = decode_canonical(&bytes, DecodeLimits::DEFAULT).expect("decode raw CBOR");
    assert_eq!(encode_canonical(&raw), bytes);
    let decoded = SemanticSidecar::decode_canonical(&bytes, DecodeLimits::DEFAULT)
        .expect("decode SemanticSidecar");
    assert_eq!(decoded, base_sidecar);
    validate_sidecar(&program, &decoded).expect("validate quantified sidecar");
    let closed = close_program_with_sidecar(&program, &decoded)
        .expect("close quantified program with polymorphic instance methods");
    assert!(!closed.groups().is_empty());

    assert!(
        decoded
            .evidence()
            .instances
            .iter()
            .any(|inst| matches!(inst.kind, InstanceEvidenceKind::Declared { .. })),
        "expected declared instance evidence in App.Trans"
    );
    let use_contracts = decoded
        .contracts()
        .module("App.Use")
        .expect("App.Use contracts");
    let lifted_add_def = &use_contracts
        .declaration_by_name("lifted_add")
        .expect("lifted_add contract")
        .def_id;
    let dynamic_sites: Vec<_> = decoded.evidence().sites_for_owner(lifted_add_def).collect();
    assert!(
        dynamic_sites
            .iter()
            .any(|s| s.mode == EvidenceMode::Dynamic),
        "lifted_add must record dynamic quantified superclass dictionary application site"
    );

    let base_contracts = decoded.contracts().fact_hash().expect("base contracts");
    let base_evidence = decoded.evidence().fact_hash().expect("base evidence");
    let base_bodies = decoded.bodies().fact_hash().expect("base bodies");
    let base_trans_iface = decoded
        .contracts()
        .module("App.Trans")
        .expect("App.Trans contracts")
        .exposed_interface_hash;

    // Edit 1a (comments) and Edit 1b (quantified binder alpha-rename `m -> n`) both preserve
    // exposed InterfaceHash, contracts, evidence, and body semantic hashes.
    let edits = [
        QUANT_PRODUCER.replace(
            "/// Quantified transformer class.",
            "/// Updated doc comment for transformer class.",
        ),
        QUANT_PRODUCER.replace(
            "class (forall m. Monad m => Monad (t m)) => MonadTrans",
            "class (forall n. Monad n => Monad (t n)) => MonadTrans",
        ),
    ];
    for edited in edits {
        let (_, sidecar) = materialize_quant(&edited);
        assert_eq!(
            sidecar
                .contracts()
                .module("App.Trans")
                .expect("App.Trans")
                .exposed_interface_hash,
            base_trans_iface
        );
        assert_eq!(
            sidecar.contracts().fact_hash().expect("contracts"),
            base_contracts
        );
        assert_eq!(
            sidecar.evidence().fact_hash().expect("evidence"),
            base_evidence
        );
        assert_eq!(sidecar.bodies().fact_hash().expect("bodies"), base_bodies);
    }
}

#[test]
fn quantified_superclass_sidecar_discriminates_head_and_body_edits() {
    let root = Path::new("/checkout-quant/project");
    let (base_prog, base_sidecar) = materialize_quant(QUANT_PRODUCER);
    let base_closed = close_program_with_sidecar(&base_prog, &base_sidecar).expect("base closure");
    let base_contracts = base_sidecar
        .contracts()
        .fact_hash()
        .expect("base contracts");
    let base_evidence = base_sidecar.evidence().fact_hash().expect("base evidence");
    let base_trans_iface = base_sidecar
        .contracts()
        .module("App.Trans")
        .expect("App.Trans contracts")
        .exposed_interface_hash;

    // Edit 2: changing quantified superclass head breaks consumer with FLICK-C001 and changes
    // `App.Trans`'s `exposed_interface_hash` and contracts fact hash.
    let head_producer = QUANT_PRODUCER.replace(
        "class (forall m. Monad m => Monad (t m)) => MonadTrans",
        "class (forall m. Monad m => Functor (t m)) => MonadTrans",
    );
    let broken_errors = check_fixture_errors(
        root,
        &[
            ("src/App/Trans.fl", &head_producer),
            ("src/App/Use.fl", QUANT_CONSUMER),
        ],
        &["src/App/Trans.fl", "src/App/Use.fl"],
    );
    assert!(
        broken_errors.contains(&codes::C001),
        "weakening quantified superclass head must break consumer with C001: {broken_errors:?}"
    );
    let (_, _, head_prog, head_sidecar) = materialize_fixture(
        root,
        "workspace:quant",
        &[("src/App/Trans.fl", &head_producer)],
        &["src/App/Trans.fl"],
    );
    validate_sidecar(&head_prog, &head_sidecar).expect("head-changed producer sidecar validates");
    assert_ne!(
        head_sidecar
            .contracts()
            .module("App.Trans")
            .expect("App.Trans")
            .exposed_interface_hash,
        base_trans_iface
    );
    assert_ne!(
        head_sidecar
            .contracts()
            .fact_hash()
            .expect("head contracts"),
        base_contracts
    );

    // Edit 3b: changing selected instance method body preserves exposed_interface_hash while
    // updating instance evidence and closed code groups.
    let body_producer = QUANT_PRODUCER.replace(
        "let lift ma = ReaderT (fun _ -> ma)",
        "let lift ma = ReaderT (fun _ -> flat_map pure ma)",
    );
    let (body_prog, body_sidecar) = materialize_quant(&body_producer);
    validate_sidecar(&body_prog, &body_sidecar).expect("body-edited sidecar validates");
    assert_eq!(
        body_sidecar
            .contracts()
            .module("App.Trans")
            .expect("App.Trans")
            .exposed_interface_hash,
        base_trans_iface
    );
    assert_ne!(
        body_sidecar.evidence().fact_hash().expect("body evidence"),
        base_evidence
    );
    let body_closed =
        close_program_with_sidecar(&body_prog, &body_sidecar).expect("body-edited closure");
    assert_ne!(body_closed.groups(), base_closed.groups());
}
