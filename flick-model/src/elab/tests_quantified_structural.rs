use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use super::tests::{add_instance, base_decls, cap_fn, data, fn_pure, fn_rt, p, ty, var};
use super::*;
use crate::check::Checker;
use crate::decls::Class;
use crate::types::{Fields, Kind, Row, Scheme, Stage, Type, Var};

fn pre(name: &str) -> Path {
    Path::new("Prelude", name)
}

fn pre_dict(class: &str, args: Vec<Type>) -> Type {
    Type::Dict(pre(class), Rc::from(args))
}

fn closed_rec(k: Type, v: Type) -> Type {
    Type::Record(Fields {
        fields: BTreeMap::from([(Name::from("k"), k), (Name::from("v"), v)]),
        tail: None,
        excluded: BTreeSet::new(),
    })
}

fn add_carrier(d: &mut Decls, name: &str, sup: Type) {
    d.params.insert(p(name), vec![Kind::Type]);
    d.classes.insert(
        p(name),
        Class {
            params: vec![Name::from("m")],
            supers: vec![sup],
            fundeps: vec![],
            methods: vec![],
        },
    );
}

fn add_prelude_eq_ord(d: &mut Decls) {
    d.params.insert(pre("Eq"), vec![Kind::Type]);
    d.classes.insert(
        pre("Eq"),
        Class {
            params: vec![Name::from("a")],
            supers: vec![],
            fundeps: vec![],
            methods: vec![Name::from("eq")],
        },
    );
    d.values.insert(
        pre("eq"),
        Scheme::new(
            vec![(Name::from("a"), Kind::Type)],
            Type::fun(
                pre_dict("Eq", vec![var("a")]),
                Stage::Pure,
                Type::fun(
                    var("a"),
                    Stage::Pure,
                    Type::fun(var("a"), Stage::Pure, ty("Bool")),
                ),
            ),
        ),
    );
    d.params.insert(pre("Ord"), vec![Kind::Type]);
    d.classes.insert(
        pre("Ord"),
        Class {
            params: vec![Name::from("a")],
            supers: vec![pre_dict("Eq", vec![var("a")])],
            fundeps: vec![],
            methods: vec![Name::from("compare")],
        },
    );
    d.values.insert(
        pre("compare"),
        Scheme::new(
            vec![(Name::from("a"), Kind::Type)],
            Type::fun(
                pre_dict("Ord", vec![var("a")]),
                Stage::Pure,
                Type::fun(
                    var("a"),
                    Stage::Pure,
                    Type::fun(var("a"), Stage::Pure, ty("Int")),
                ),
            ),
        ),
    );
    for (inst, t) in [
        ("inst_eq_string", ty("String")),
        ("inst_eq_int", ty("Int")),
        ("inst_eq_bool", ty("Bool")),
    ] {
        add_instance(d, inst, &[], vec![], Constraint::new(pre("Eq"), vec![t]));
    }
    add_instance(
        d,
        "inst_eq_box",
        &[("a", Kind::Type)],
        vec![],
        Constraint::new(pre("Eq"), vec![data("Box", vec![var("a")])]),
    );
}

fn quant_structural_decls() -> Decls {
    let mut d = base_decls();
    add_prelude_eq_ord(&mut d);

    let eq_quant = |head_arg: Type| {
        Type::Forall(Rc::new(Scheme::new(
            vec![(Name::from("a"), Kind::Type)],
            Type::fun(
                pre_dict("Eq", vec![var("a")]),
                Stage::Pure,
                pre_dict("Eq", vec![head_arg]),
            ),
        )))
    };
    add_carrier(
        &mut d,
        "PairIntEq",
        eq_quant(Type::Tuple(Rc::from([var("a"), ty("Int")]))),
    );
    add_carrier(
        &mut d,
        "IntPairEq",
        eq_quant(Type::Tuple(Rc::from([ty("Int"), var("a")]))),
    );
    add_carrier(
        &mut d,
        "PairSameEq",
        eq_quant(Type::Tuple(Rc::from([var("a"), var("a")]))),
    );
    add_carrier(
        &mut d,
        "RecIntEq",
        eq_quant(closed_rec(var("a"), ty("Int"))),
    );
    add_carrier(
        &mut d,
        "VarBoxEq",
        eq_quant(Type::Tuple(Rc::from([
            var("a"),
            data("Box", vec![fn_rt("Async")]),
        ]))),
    );
    add_carrier(
        &mut d,
        "PairIntOrd",
        Type::Forall(Rc::new(Scheme::new(
            vec![(Name::from("a"), Kind::Type)],
            Type::fun(
                pre_dict("Ord", vec![var("a")]),
                Stage::Pure,
                pre_dict("Ord", vec![Type::Tuple(Rc::from([var("a"), ty("Int")]))]),
            ),
        ))),
    );
    d.finish();
    d
}

#[test]
fn quantified_vs_structural_tuple_record_and_match_no() {
    let d = quant_structural_decls();
    let meta_b = Type::Var(Var::Meta(0));
    let tuple_q =
        |rhs: Type| Constraint::new(pre("Eq"), vec![Type::Tuple(Rc::from([ty("String"), rhs]))]);
    let rec_q = |rhs: Type| Constraint::new(pre("Eq"), vec![closed_rec(ty("String"), rhs)]);

    // Tuple `Eq (String, ?b)` with `PairIntEq` + `Eq ?b` in both given orders.
    for givens in [
        vec![
            (
                Name::from("d_pair"),
                Constraint::new(p("PairIntEq"), vec![ty("Unit")]),
            ),
            (
                Name::from("d_eq_b"),
                Constraint::new(pre("Eq"), vec![meta_b.clone()]),
            ),
        ],
        vec![
            (
                Name::from("d_eq_b"),
                Constraint::new(pre("Eq"), vec![meta_b.clone()]),
            ),
            (
                Name::from("d_pair"),
                Constraint::new(p("PairIntEq"), vec![ty("Unit")]),
            ),
        ],
    ] {
        assert!(matches!(
            entail(&d, &givens, &tuple_q(meta_b.clone())),
            Err(ElabError::Stuck(_))
        ));
    }
    let pair_only = vec![(
        Name::from("d_pair"),
        Constraint::new(p("PairIntEq"), vec![ty("Unit")]),
    )];
    let err_int = entail(&d, &pair_only, &tuple_q(ty("Int")))
        .expect_err("refined Int must conflict with PairIntEq");
    assert!(matches!(err_int, ElabError::Ambiguous(_, ref cs) if cs.len() == 2));

    let struct_bool = entail(&d, &pair_only, &tuple_q(ty("Bool")))
        .expect("disjoint Bool must resolve structurally");
    assert!(
        matches!(struct_bool, Term::Structural(ref c, ref fs) if &**c == "Eq" && fs.len() == 2)
    );
    Checker::new(&d)
        .check_top(
            &struct_bool,
            &Scheme::new(vec![], tuple_q(ty("Bool")).to_dict_type()),
        )
        .expect("structural tuple dictionary must type-check");

    // Match::No (`IntPairEq`) resolves structurally immediately without deferring.
    let int_pair_givens = vec![
        (
            Name::from("d_int_pair"),
            Constraint::new(p("IntPairEq"), vec![ty("Unit")]),
        ),
        (
            Name::from("d_eq_b"),
            Constraint::new(pre("Eq"), vec![meta_b.clone()]),
        ),
    ];
    let immediate = entail(&d, &int_pair_givens, &tuple_q(meta_b.clone()))
        .expect("Match::No must not defer or conflict");
    assert!(matches!(immediate, Term::Structural(ref c, ref fs) if &**c == "Eq" && fs.len() == 2));

    // Closed record: Stuck -> Ambiguous (Int) / Structural (Bool).
    let rec_givens = vec![
        (
            Name::from("d_rec"),
            Constraint::new(p("RecIntEq"), vec![ty("Unit")]),
        ),
        (
            Name::from("d_eq_b"),
            Constraint::new(pre("Eq"), vec![meta_b.clone()]),
        ),
    ];
    assert!(matches!(
        entail(&d, &rec_givens, &rec_q(meta_b)),
        Err(ElabError::Stuck(_))
    ));
    assert!(matches!(
        entail(&d, &rec_givens[..1], &rec_q(ty("Int"))),
        Err(ElabError::Ambiguous(_, ref cs)) if cs.len() == 2
    ));
    let rec_bool = entail(&d, &rec_givens[..1], &rec_q(ty("Bool")))
        .expect("disjoint closed record must resolve structurally");
    Checker::new(&d)
        .check_top(
            &rec_bool,
            &Scheme::new(vec![], rec_q(ty("Bool")).to_dict_type()),
        )
        .expect("structural record dictionary must type-check");
}

#[test]
fn quantified_vs_structural_variance_heads() {
    let d = quant_structural_decls();
    let meta_b = Type::Var(Var::Meta(0));
    let tuple_q =
        |rhs: Type| Constraint::new(pre("Eq"), vec![Type::Tuple(Rc::from([ty("String"), rhs]))]);
    let var_givens = vec![(
        Name::from("d_var"),
        Constraint::new(p("VarBoxEq"), vec![ty("Unit")]),
    )];
    assert!(matches!(
        entail(&d, &var_givens, &tuple_q(data("Box", vec![meta_b]))),
        Err(ElabError::Stuck(_))
    ));
    let open_eff_fn = Type::fun(
        ty("Unit"),
        Stage::Runtime(
            Row {
                elems: BTreeMap::new(),
                vars: BTreeSet::from([Var::Meta(1)]),
                less: BTreeSet::new(),
            },
            Row::none(),
        ),
        ty("Unit"),
    );
    assert!(matches!(
        entail(&d, &var_givens, &tuple_q(data("Box", vec![open_eff_fn]))),
        Err(ElabError::Stuck(_))
    ));
    assert!(matches!(
        entail(&d, &var_givens, &tuple_q(data("Box", vec![fn_pure()]))),
        Err(ElabError::Ambiguous(_, ref cs)) if cs.len() == 2
    ));
    assert!(entail(&d, &var_givens, &tuple_q(data("Box", vec![fn_rt("IO")]))).is_ok());
    assert!(entail(&d, &var_givens, &tuple_q(data("Box", vec![ty("Int")]))).is_ok());
    assert!(
        entail(
            &d,
            &var_givens,
            &tuple_q(data("Box", vec![cap_fn(fn_pure(), "s")])),
        )
        .is_ok()
    );
}

#[test]
fn quantified_vs_structural_ordinary_given_repeated_var_and_transitive_ord() {
    let d = quant_structural_decls();
    let meta_b = Type::Var(Var::Meta(0));
    let tuple_q =
        |rhs: Type| Constraint::new(pre("Eq"), vec![Type::Tuple(Rc::from([ty("String"), rhs]))]);

    // Ordinary-given precedence in both constraint orders.
    for givens in [
        vec![
            (
                Name::from("d_pair"),
                Constraint::new(p("PairIntEq"), vec![ty("Unit")]),
            ),
            (Name::from("d_exact"), tuple_q(ty("Int"))),
            (
                Name::from("d_eq_b"),
                Constraint::new(pre("Eq"), vec![meta_b.clone()]),
            ),
        ],
        vec![
            (Name::from("d_exact"), tuple_q(ty("Int"))),
            (
                Name::from("d_pair"),
                Constraint::new(p("PairIntEq"), vec![ty("Unit")]),
            ),
            (
                Name::from("d_eq_b"),
                Constraint::new(pre("Eq"), vec![meta_b.clone()]),
            ),
        ],
    ] {
        assert!(matches!(
            entail(&d, &givens, &tuple_q(meta_b.clone())),
            Err(ElabError::Stuck(_))
        ));
        let exact = entail(&d, &givens, &tuple_q(ty("Int")))
            .expect("ordinary given must win over quantified + structural");
        assert!(matches!(exact, Term::Var(ref x) if &**x == "d_exact"));
        let disjoint = entail(&d, &givens, &tuple_q(ty("Bool")))
            .expect("disjoint refinement retains structural Eq");
        assert!(matches!(disjoint, Term::Structural(ref c, _) if &**c == "Eq"));
    }

    // Repeated head variable `Eq (a, a)` and transitive `Ord (a, Int)` -> `Eq (a, Int)`.
    for (carrier, match_ty) in [("PairSameEq", ty("String")), ("PairIntOrd", ty("Int"))] {
        let givens = vec![
            (
                Name::from("d_q"),
                Constraint::new(p(carrier), vec![ty("Unit")]),
            ),
            (
                Name::from("d_eq_b"),
                Constraint::new(pre("Eq"), vec![meta_b.clone()]),
            ),
        ];
        assert!(matches!(
            entail(&d, &givens, &tuple_q(meta_b.clone())),
            Err(ElabError::Stuck(_))
        ));
        assert!(matches!(
            entail(&d, &givens[..1], &tuple_q(match_ty)),
            Err(ElabError::Ambiguous(_, _))
        ));
        assert!(entail(&d, &givens[..1], &tuple_q(ty("Bool"))).is_ok());
    }
}
