//! Agreement tests between `dict_norm` and `#1517` canonical dictionary identity.

use flick_ir::Dict;

use super::{assert_evidence_round_trip, std_provenance};
use crate::ir::identity::{EvidenceMode, EvidenceScope, canonical_dict_evidence};

#[test]
fn normalized_quantified_dicts_agree_with_identity_encoding_and_preserve_dynamic_identities() {
    use flick_backend_support::dict_norm::{
        NoInstanceLookup, NormLimits, SitePolicy, is_closed_dict, normalize_dict,
    };

    let provenance = std_provenance(&[("App.Trans", "workspace:quant")]);
    let scope = EvidenceScope::new()
        .with_givens(["QuantTrans t0"])
        .with_locals(["gadt_d0", "gadt_d1"]);

    let base = Dict::Instance {
        module: "App.Trans".into(),
        name: "Monad Identity".into(),
        args: vec![],
    };
    let redex = Dict::Apply {
        func: Box::new(Dict::Lambda {
            params: vec!["$q0".into()],
            body: Box::new(Dict::Instance {
                module: "App.Trans".into(),
                name: "Monad (ReaderT r m)".into(),
                args: vec![Dict::Given("$q0".into())],
            }),
        }),
        args: vec![base.clone()],
    };
    let normalized = normalize_dict(&redex, &NoInstanceLookup, NormLimits::default());
    assert!(normalized.changed);
    assert!(is_closed_dict(&normalized.dict, SitePolicy::DisallowSite));

    let ev_redex = canonical_dict_evidence(&redex, &scope, &provenance).expect("redex evidence");
    let ev_norm =
        canonical_dict_evidence(&normalized.dict, &scope, &provenance).expect("norm evidence");
    assert_evidence_round_trip(&ev_redex);
    assert_evidence_round_trip(&ev_norm);
    assert!(ev_redex.is_fully_static() && ev_norm.is_fully_static());

    // Alpha-equivalent closed Dict::Lambdas agree identically under #1517 De Bruijn encoding,
    // while non-equivalent parameter positions stay distinct.
    let lam_a = Dict::Lambda {
        params: vec!["a".into(), "b".into()],
        body: Box::new(Dict::Instance {
            module: "App.Trans".into(),
            name: "Monad (ReaderT r m)".into(),
            args: vec![Dict::Given("a".into())],
        }),
    };
    let lam_x = Dict::Lambda {
        params: vec!["x".into(), "y".into()],
        body: Box::new(Dict::Instance {
            module: "App.Trans".into(),
            name: "Monad (ReaderT r m)".into(),
            args: vec![Dict::Given("x".into())],
        }),
    };
    let lam_y = Dict::Lambda {
        params: vec!["x".into(), "y".into()],
        body: Box::new(Dict::Instance {
            module: "App.Trans".into(),
            name: "Monad (ReaderT r m)".into(),
            args: vec![Dict::Given("y".into())],
        }),
    };
    let ev_a = canonical_dict_evidence(&lam_a, &scope, &provenance).expect("lam_a");
    let ev_x = canonical_dict_evidence(&lam_x, &scope, &provenance).expect("lam_x");
    let ev_y = canonical_dict_evidence(&lam_y, &scope, &provenance).expect("lam_y");
    assert_eq!(ev_a.hash(), ev_x.hash());
    assert_ne!(ev_a.hash(), ev_y.hash());

    // Distinct dynamic witnesses remain non-closed for normalization and distinct under #1517.
    let dyn_0 = Dict::Apply {
        func: Box::new(Dict::Super {
            dict: Box::new(Dict::Field("gadt_d0".into())),
            class: "Monad".into(),
        }),
        args: vec![base.clone()],
    };
    let dyn_1 = Dict::Apply {
        func: Box::new(Dict::Super {
            dict: Box::new(Dict::Field("gadt_d1".into())),
            class: "Monad".into(),
        }),
        args: vec![base],
    };
    assert!(!is_closed_dict(&dyn_0, SitePolicy::AllowSite));
    assert!(!is_closed_dict(&dyn_1, SitePolicy::AllowSite));
    let ev_d0 = canonical_dict_evidence(&dyn_0, &scope, &provenance).expect("dyn_0");
    let ev_d1 = canonical_dict_evidence(&dyn_1, &scope, &provenance).expect("dyn_1");
    assert_eq!(ev_d0.mode(), EvidenceMode::Parameterized);
    assert_eq!(ev_d1.mode(), EvidenceMode::Parameterized);
    assert!(!ev_d0.is_fully_static() && !ev_d1.is_fully_static());
    assert_ne!(ev_d0.hash(), ev_d1.hash());
}
