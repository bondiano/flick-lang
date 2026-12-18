use std::collections::{BTreeMap, BTreeSet};

use super::*;
use flick_ir::{Expr, FileId, Lit, Span};

fn test_span() -> Span {
    Span::new(FileId::new(0), 0, 0)
}

struct MapLookup {
    instances: BTreeMap<(String, String), InstanceSummary>,
    reachable_values: BTreeSet<(String, String)>,
    restrict_values: bool,
}

impl MapLookup {
    fn new() -> Self {
        Self {
            instances: BTreeMap::new(),
            reachable_values: BTreeSet::new(),
            restrict_values: false,
        }
    }

    fn with_instance(
        mut self,
        module: &str,
        name: &str,
        context: Vec<&str>,
        supers: Vec<(&str, Dict)>,
        construction_pure: bool,
    ) -> Self {
        self.instances.insert(
            (module.to_owned(), name.to_owned()),
            InstanceSummary {
                context: context.into_iter().map(str::to_owned).collect(),
                supers: supers.into_iter().map(|(c, d)| (c.to_owned(), d)).collect(),
                construction_pure,
            },
        );
        self
    }
}

impl InstanceLookup for MapLookup {
    fn lookup_instance(&self, module: &str, name: &str) -> Option<InstanceSummary> {
        self.instances
            .get(&(module.to_owned(), name.to_owned()))
            .cloned()
    }

    fn is_value_reachable(&self, module: &str, name: &str) -> bool {
        !self.restrict_values
            || self
                .reachable_values
                .contains(&(module.to_owned(), name.to_owned()))
    }
}

fn inst(module: &str, name: &str, args: Vec<Dict>) -> Dict {
    Dict::Instance {
        module: module.to_owned(),
        name: name.to_owned(),
        args,
    }
}

fn given(name: &str) -> Dict {
    Dict::Given(name.to_owned())
}

fn lam(params: Vec<&str>, body: Dict) -> Dict {
    Dict::Lambda {
        params: params.into_iter().map(str::to_owned).collect(),
        body: Box::new(body),
    }
}

fn apply(func: Dict, args: Vec<Dict>) -> Dict {
    Dict::Apply {
        func: Box::new(func),
        args,
    }
}

fn sup(dict: Dict, class: &str) -> Dict {
    Dict::Super {
        dict: Box::new(dict),
        class: class.to_owned(),
    }
}

#[test]
fn beta_reduces_quantified_lambda_apply() {
    let base = inst("Bench.Trans", "Monad Identity", vec![]);
    let redex = apply(
        lam(
            vec!["$q0"],
            inst("Bench.Trans", "Monad (ReaderT r m)", vec![given("$q0")]),
        ),
        vec![base.clone()],
    );
    let res = normalize_dict(&redex, &NoInstanceLookup, NormLimits::default());
    assert!(res.changed);
    assert!(!res.exhausted);
    assert_eq!(res.steps, 1);
    assert_eq!(
        res.dict,
        inst("Bench.Trans", "Monad (ReaderT r m)", vec![base])
    );
    // Idempotent.
    let again = normalize_dict(&res.dict, &NoInstanceLookup, NormLimits::default());
    assert!(!again.changed);
    assert_eq!(again.dict, res.dict);
}

#[test]
fn projects_transformer_super_and_reduces_nested_stack() {
    let lookup = MapLookup::new()
        .with_instance(
            "Bench.Trans",
            "QuantTrans (ReaderT r)",
            vec![],
            vec![(
                "Monad",
                lam(
                    vec!["$q0"],
                    inst("Bench.Trans", "Monad (ReaderT r m)", vec![given("$q0")]),
                ),
            )],
            true,
        )
        .with_instance(
            "Bench.Trans",
            "QuantTrans (ExceptT e)",
            vec![],
            vec![(
                "Monad",
                lam(
                    vec!["$q0"],
                    inst("Bench.Trans", "Monad (ExceptT e m)", vec![given("$q0")]),
                ),
            )],
            true,
        )
        .with_instance(
            "Bench.Trans",
            "Monad (ReaderT r m)",
            vec!["Monad m"],
            vec![(
                "Applicative",
                inst(
                    "Bench.Trans",
                    "Applicative (ReaderT r m)",
                    vec![sup(given("Monad m"), "Applicative")],
                ),
            )],
            true,
        )
        .with_instance(
            "Bench.Trans",
            "Monad (ExceptT e m)",
            vec!["Monad m"],
            vec![(
                "Applicative",
                inst(
                    "Bench.Trans",
                    "Applicative (ExceptT e m)",
                    vec![given("Monad m")],
                ),
            )],
            true,
        )
        .with_instance("Bench.Trans", "Monad Identity", vec![], vec![], true);

    let stack = sup(
        apply(
            sup(
                inst("Bench.Trans", "QuantTrans (ReaderT r)", vec![]),
                "Monad",
            ),
            vec![apply(
                sup(
                    inst("Bench.Trans", "QuantTrans (ExceptT e)", vec![]),
                    "Monad",
                ),
                vec![inst("Bench.Trans", "Monad Identity", vec![])],
            )],
        ),
        "Applicative",
    );

    let res = normalize_dict(&stack, &lookup, NormLimits::default());
    assert!(res.changed);
    assert!(!res.exhausted);
    assert_eq!(
        res.dict,
        inst(
            "Bench.Trans",
            "Applicative (ReaderT r m)",
            vec![inst(
                "Bench.Trans",
                "Applicative (ExceptT e m)",
                vec![inst("Bench.Trans", "Monad Identity", vec![])],
            )],
        )
    );
}

#[test]
fn subst_avoids_variable_capture_and_respects_shadowing() {
    // (\($q0) -> Inst($q0, c)) [c := $q0] must rename inner $q0 to $q0$1.
    let inner = lam(vec!["$q0"], inst("M", "F", vec![given("$q0"), given("c")]));
    let mut env = BTreeMap::new();
    env.insert("c".to_owned(), given("$q0"));
    let out = subst_dict_hygienic(&inner, &env);
    assert_eq!(
        out,
        lam(
            vec!["$q0$1"],
            inst("M", "F", vec![given("$q0$1"), given("$q0")]),
        )
    );
    // Free givens must now contain the outer $q0, NOT $q0$1.
    assert_eq!(free_givens(&out), BTreeSet::from(["$q0".to_owned()]));

    // Shadowed outer binding must not be substituted inside inner binder.
    let shadowed = lam(vec!["$q0"], inst("M", "G", vec![given("$q0")]));
    let mut shadow_env = BTreeMap::new();
    shadow_env.insert("$q0".to_owned(), inst("M", "K", vec![]));
    assert_eq!(subst_dict_hygienic(&shadowed, &shadow_env), shadowed);
}

#[test]
fn duplicate_lambda_params_bind_rightmost_and_preserve_impure_args() {
    // Rightmost param wins for pure args.
    let dup = apply(
        lam(vec!["$q0", "$q0"], inst("M", "F", vec![given("$q0")])),
        vec![inst("M", "A", vec![]), inst("M", "B", vec![])],
    );
    let res = normalize_dict(&dup, &NoInstanceLookup, NormLimits::default());
    assert!(res.changed);
    assert_eq!(res.dict, inst("M", "F", vec![inst("M", "B", vec![])]));

    // Impure shadowed first arg must NOT be dropped.
    let impure_first = apply(
        lam(vec!["$q0", "$q0"], inst("M", "F", vec![given("$q0")])),
        vec![apply(given("boom"), vec![]), inst("M", "B", vec![])],
    );
    let res = normalize_dict(&impure_first, &NoInstanceLookup, NormLimits::default());
    assert!(!res.changed);
    assert_eq!(res.dict, impure_first);
}

#[test]
fn preserves_eval_order_multiplicity_and_delay_for_impure_args() {
    let boom1 = apply(given("f"), vec![]);
    let boom2 = apply(given("g"), vec![]);

    // Unused impure arg: must NOT drop.
    let unused = apply(lam(vec!["x"], inst("M", "C", vec![])), vec![boom1.clone()]);
    assert!(!normalize_dict(&unused, &NoInstanceLookup, NormLimits::default()).changed);

    // Duplicated impure arg: must NOT duplicate.
    let dup = apply(
        lam(vec!["x"], inst("M", "P", vec![given("x"), given("x")])),
        vec![boom1.clone()],
    );
    assert!(!normalize_dict(&dup, &NoInstanceLookup, NormLimits::default()).changed);

    // Impure arg moved under nested Lambda: must NOT delay.
    let delayed = apply(
        lam(
            vec!["x"],
            lam(vec!["y"], inst("M", "P", vec![given("x"), given("y")])),
        ),
        vec![boom1.clone()],
    );
    assert!(!normalize_dict(&delayed, &NoInstanceLookup, NormLimits::default()).changed);

    // Reordered impure args: must NOT swap evaluation order.
    let swapped = apply(
        lam(
            vec!["x", "y"],
            Dict::Structural {
                class: "Eq".into(),
                fields: vec![given("y"), given("x")],
            },
        ),
        vec![boom1.clone(), boom2.clone()],
    );
    assert!(!normalize_dict(&swapped, &NoInstanceLookup, NormLimits::default()).changed);

    // Impure body op before impure arg: must NOT reorder.
    let body_impure_first = apply(
        lam(
            vec!["x"],
            Dict::Structural {
                class: "Eq".into(),
                fields: vec![sup(given("d"), "S"), given("x")],
            },
        ),
        vec![boom1.clone()],
    );
    assert!(!normalize_dict(&body_impure_first, &NoInstanceLookup, NormLimits::default()).changed);

    // Linear, in-order, first-evaluated impure arg: SAFE to reduce.
    let linear = apply(
        lam(vec!["x"], sup(given("x"), "Applicative")),
        vec![boom1.clone()],
    );
    let res = normalize_dict(&linear, &NoInstanceLookup, NormLimits::default());
    assert!(res.changed);
    assert_eq!(res.dict, sup(boom1, "Applicative"));
}

#[test]
fn rejects_non_pure_instance_and_unreachable_value_projection() {
    let mut lookup = MapLookup::new()
        .with_instance("M", "Impure", vec!["C a"], vec![("S", given("C a"))], false)
        .with_instance(
            "M",
            "PrivateSuper",
            vec![],
            vec![(
                "S",
                Dict::Value {
                    module: "M".into(),
                    name: "hidden_dict".into(),
                },
            )],
            true,
        );
    lookup.restrict_values = true;

    let impure_proj = sup(inst("M", "Impure", vec![inst("M", "C Int", vec![])]), "S");
    assert!(!normalize_dict(&impure_proj, &lookup, NormLimits::default()).changed);

    let hidden_proj = sup(inst("M", "PrivateSuper", vec![]), "S");
    assert!(!normalize_dict(&hidden_proj, &lookup, NormLimits::default()).changed);

    lookup
        .reachable_values
        .insert(("M".to_owned(), "hidden_dict".to_owned()));
    let ok = normalize_dict(&hidden_proj, &lookup, NormLimits::default());
    assert!(ok.changed);
    assert_eq!(
        ok.dict,
        Dict::Value {
            module: "M".into(),
            name: "hidden_dict".into(),
        }
    );
}

#[test]
fn closed_analysis_respects_lexical_lambda_and_dynamic_evidence() {
    let closed_lam = lam(vec!["$q0"], inst("M", "Monad ReaderT", vec![given("$q0")]));
    assert!(is_closed_dict(&closed_lam, SitePolicy::DisallowSite));
    assert!(free_givens(&closed_lam).is_empty());

    let open_lam = lam(
        vec!["$q0"],
        inst("M", "Monad ReaderT", vec![given("$q0"), given("outer")]),
    );
    assert!(!is_closed_dict(&open_lam, SitePolicy::AllowSite));
    assert_eq!(free_givens(&open_lam), BTreeSet::from(["outer".to_owned()]));

    // Dynamic evidence is never closed, even inside a Lambda.
    for dyn_dict in [
        Dict::Value {
            module: "M".into(),
            name: "d".into(),
        },
        Dict::Field("$f0".into()),
        Dict::Opened {
            binder: "m".into(),
            field: "d".into(),
        },
        Dict::Error,
    ] {
        assert!(!is_closed_dict(&dyn_dict, SitePolicy::AllowSite));
        assert!(!is_closed_dict(
            &lam(vec!["$q0"], dyn_dict),
            SitePolicy::AllowSite
        ));
    }

    let site = Dict::Site {
        place: "a:1".into(),
        definition: "f".into(),
    };
    assert!(is_closed_dict(&site, SitePolicy::AllowSite));
    assert!(!is_closed_dict(&site, SitePolicy::DisallowSite));
}

#[test]
fn bounded_fallback_on_divergent_omega_and_growth_caps() {
    // Untyped (\x -> x x)(\x -> x x) must terminate cleanly at step limit.
    let half = lam(vec!["x"], apply(given("x"), vec![given("x")]));
    let omega = apply(half.clone(), vec![half]);
    let limits = NormLimits {
        max_steps: 12,
        max_nodes: 64,
        max_depth: 32,
    };
    let res = normalize_dict(&omega, &NoInstanceLookup, limits);
    assert!(res.exhausted);
    assert!(res.steps <= limits.max_steps);

    // Exponential duplication stops cleanly at node cap.
    let double = lam(
        vec!["x"],
        Dict::Structural {
            class: "Eq".into(),
            fields: vec![given("x"), given("x")],
        },
    );
    let mut nested = inst("M", "Base", vec![]);
    for _ in 0..8 {
        nested = apply(double.clone(), vec![nested]);
    }
    let tight = NormLimits {
        max_steps: 256,
        max_nodes: 20,
        max_depth: 64,
    };
    let res = normalize_dict(&nested, &NoInstanceLookup, tight);
    assert!(res.exhausted);
}

#[test]
fn instance_construction_purity_rejects_effectful_method_body() {
    let info = InstanceInfo {
        module: "M".into(),
        name: "C (T a)".into(),
        class: ("M".into(), "C".into()),
        span: (0, 0),
        context: vec!["C a".into()],
        supers: vec![],
        derived: None,
        defaults: vec![],
        generic: None,
        enumerates: None,
    };
    let pure_lam = Expr::new(
        ExprKind::Lambda {
            params: vec![],
            body: Box::new(Expr::new(ExprKind::Lit(Lit::Int(1)), test_span())),
        },
        test_span(),
    );
    assert!(is_instance_construction_pure(
        &info,
        &[("m".into(), pure_lam.clone())]
    ));

    let effectful_call = Expr::new(
        ExprKind::App {
            func: Box::new(Expr::new(
                ExprKind::Global {
                    module: "M".into(),
                    name: "panic".into(),
                    type_args: vec![],
                },
                test_span(),
            )),
            arg: Box::new(Expr::new(ExprKind::Lit(Lit::Unit), test_span())),
            stage: flick_ir::Stage::Runtime,
            arg_first: false,
        },
        test_span(),
    );
    assert!(!is_instance_construction_pure(
        &info,
        &[("m".into(), effectful_call)]
    ));
}

#[test]
fn nested_multi_binder_capture_avoidance_preserves_scope() {
    let nested = lam(
        vec!["$q0"],
        lam(
            vec!["$q1"],
            inst("M", "Triple", vec![given("$q0"), given("$q1"), given("c")]),
        ),
    );
    let mut env = BTreeMap::new();
    env.insert(
        "c".to_owned(),
        inst("M", "Pair", vec![given("$q0"), given("$q1")]),
    );
    let out = subst_dict_hygienic(&nested, &env);
    assert_eq!(
        out,
        lam(
            vec!["$q0$1"],
            lam(
                vec!["$q1$1"],
                inst(
                    "M",
                    "Triple",
                    vec![
                        given("$q0$1"),
                        given("$q1$1"),
                        inst("M", "Pair", vec![given("$q0"), given("$q1")]),
                    ],
                ),
            ),
        )
    );
    assert_eq!(
        free_givens(&out),
        BTreeSet::from(["$q0".to_owned(), "$q1".to_owned()])
    );
}
