use super::{canonicalize_quant_rule, freshen_quant_vars, rename_quant_type};
use crate::types::elem::{Atom, Elem};
use crate::types::kinds::Kind;
use crate::types::ty::{Binder, Elided, Ownership, Row, Type};

fn app(cls: &str, args: &[Type]) -> Type {
    Type::apps(Type::con("Test", cls), args.iter().cloned())
}

fn var(name: &str) -> Type {
    Type::Var(name.to_owned())
}

fn binder(name: &str) -> Binder {
    Binder::new(name.to_owned(), Kind::Type)
}

#[test]
fn canonicalization_avoids_capturing_free_qvar0() {
    let free_q0 = canonicalize_quant_rule(
        &[binder("a")],
        &[app("P", &[var("a")])],
        &app("R", &[Type::Tuple(vec![var("$qvar0"), var("a")])]),
    );
    let free_q0_renamed = canonicalize_quant_rule(
        &[binder("b")],
        &[app("P", &[var("b")])],
        &app("R", &[Type::Tuple(vec![var("$qvar0"), var("b")])]),
    );
    let bound_diag = canonicalize_quant_rule(
        &[binder("a")],
        &[app("P", &[var("a")])],
        &app("R", &[Type::Tuple(vec![var("a"), var("a")])]),
    );
    assert_eq!(free_q0.obligation, free_q0_renamed.obligation);
    assert_ne!(
        free_q0.obligation, bound_diag.obligation,
        "free $qvar0 must never be captured into bound $qvar0"
    );
}

#[test]
fn canonicalization_respects_nested_forall_shadowing_and_alpha_renaming() {
    let inner_uses_outer = |outer: &str, inner: &str| Type::Forall {
        vars: vec![binder(inner)],
        constraints: vec![],
        body: Box::new(Type::pure_fun(var(inner), var(outer))),
    };
    let inner_shadows = |inner: &str| Type::Forall {
        vars: vec![binder(inner)],
        constraints: vec![],
        body: Box::new(Type::pure_fun(var(inner), var(inner))),
    };
    let r1 = canonicalize_quant_rule(
        &[binder("a")],
        &[app("P", &[inner_uses_outer("a", "x")])],
        &app("R", &[var("a")]),
    );
    let r2 = canonicalize_quant_rule(
        &[binder("b")],
        &[app("P", &[inner_uses_outer("b", "y")])],
        &app("R", &[var("b")]),
    );
    let shadowed = canonicalize_quant_rule(
        &[binder("a")],
        &[app("P", &[inner_shadows("a")])],
        &app("R", &[var("a")]),
    );
    let shadowed_renamed = canonicalize_quant_rule(
        &[binder("b")],
        &[app("P", &[inner_shadows("z")])],
        &app("R", &[var("b")]),
    );
    assert_eq!(r1.obligation, r2.obligation);
    assert_eq!(shadowed.obligation, shadowed_renamed.obligation);
    assert_ne!(
        r1.obligation, shadowed.obligation,
        "shadowed inner binder must not collide with captured outer binder"
    );
}

#[test]
fn canonicalization_handles_capture_row_atom_vars_without_name_bias() {
    let make = |first: &str, second: &str| {
        let cap_row = Type::Row(Row::closed(vec![
            (Elem::Capture(Atom::Var(first.to_owned())), var(first)),
            (Elem::Capture(Atom::Var(second.to_owned())), var(second)),
        ]));
        let captured = Type::Captured {
            ty: Box::new(Type::con("Prelude", "Int")),
            captures: Box::new(cap_row),
            value: false,
            elided: Elided(false),
        };
        canonicalize_quant_rule(
            &[
                Binder::new(first.to_owned(), Kind::Region),
                Binder::new(second.to_owned(), Kind::Region),
            ],
            &[app("P", &[var(first)])],
            &app("Q", &[Type::Tuple(vec![captured, var(first)])]),
        )
    };
    let az = make("a", "z");
    let za = make("z", "a");
    assert_eq!(
        az.obligation, za.obligation,
        "swapping bound capture-row variable names must preserve canonical obligation"
    );
}

#[test]
fn canonicalization_sorts_premises_and_handles_fd_only_tie_breaking() {
    let pq = canonicalize_quant_rule(
        &[binder("a")],
        &[app("P", &[var("a")]), app("Q", &[var("a")])],
        &app("R", &[Type::app(var("t"), var("a"))]),
    );
    let qp = canonicalize_quant_rule(
        &[binder("b")],
        &[app("Q", &[var("b")]), app("P", &[var("b")])],
        &app("R", &[Type::app(var("t"), var("b"))]),
    );
    assert_eq!(pq.obligation, qp.obligation);
    assert_eq!(pq.canon_to_orig, vec![0, 1]);
    assert_eq!(qp.canon_to_orig, vec![1, 0]);
    assert_eq!(qp.orig_to_canon, vec![1, 0]);

    let dup = canonicalize_quant_rule(
        &[binder("a")],
        &[app("P", &[var("a")]), app("P", &[var("a")])],
        &app("R", &[Type::app(var("t"), var("a"))]),
    );
    let single = canonicalize_quant_rule(
        &[binder("a")],
        &[app("P", &[var("a")])],
        &app("R", &[Type::app(var("t"), var("a"))]),
    );
    assert_ne!(dup.obligation, single.obligation);

    let fd1 = canonicalize_quant_rule(
        &[binder("a"), binder("b"), binder("c")],
        &[
            app("Rel", &[var("a"), var("b")]),
            app("Rel", &[var("a"), var("c")]),
            app("P", &[var("b")]),
            app("Q", &[var("c")]),
        ],
        &app("R", &[Type::app(var("t"), var("a"))]),
    );
    let fd2 = canonicalize_quant_rule(
        &[binder("x"), binder("z"), binder("y")],
        &[
            app("Q", &[var("z")]),
            app("Rel", &[var("x"), var("z")]),
            app("P", &[var("y")]),
            app("Rel", &[var("x"), var("y")]),
        ],
        &app("R", &[Type::app(var("t"), var("x"))]),
    );
    assert_eq!(fd1.obligation, fd2.obligation);
}

#[test]
fn canonicalization_preserves_unused_binders_kinds_ownership_and_free_vars() {
    let base = canonicalize_quant_rule(
        &[binder("a"), binder("u")],
        &[app("P", &[var("a")])],
        &app("R", &[var("a"), var("free_x")]),
    );
    let renamed = canonicalize_quant_rule(
        &[binder("b"), binder("v")],
        &[app("P", &[var("b")])],
        &app("R", &[var("b"), var("free_x")]),
    );
    let no_unused = canonicalize_quant_rule(
        &[binder("a")],
        &[app("P", &[var("a")])],
        &app("R", &[var("a"), var("free_x")]),
    );
    let diff_kind = canonicalize_quant_rule(
        &[
            binder("a"),
            Binder::new("u".into(), Kind::arrow(Kind::Type, Kind::Type)),
        ],
        &[app("P", &[var("a")])],
        &app("R", &[var("a"), var("free_x")]),
    );
    let diff_own = canonicalize_quant_rule(
        &[
            binder("a"),
            Binder::with_ownership("u".into(), Kind::Type, Ownership::Linear),
        ],
        &[app("P", &[var("a")])],
        &app("R", &[var("a"), var("free_x")]),
    );
    let diff_free = canonicalize_quant_rule(
        &[binder("a"), binder("u")],
        &[app("P", &[var("a")])],
        &app("R", &[var("a"), var("free_y")]),
    );
    assert_eq!(base.obligation, renamed.obligation);
    assert_ne!(base.obligation, no_unused.obligation);
    assert_ne!(base.obligation, diff_kind.obligation);
    assert_ne!(base.obligation, diff_own.obligation);
    assert_ne!(base.obligation, diff_free.obligation);
}

#[test]
fn freshen_quant_vars_avoids_capturing_free_vars_in_inner_body() {
    let outer_vars = vec![binder("a")];
    let outer_premises = vec![app("P", &[var("a")])];
    let outer_head = app("Outer", &[var("a")]);
    let inner_vars = vec![binder("a")];
    let inner_premises = vec![app("Q", &[var("a")])];
    let inner_head = app("Inner", &[var("a"), var("a1")]);

    let (fresh_vars, rename) = freshen_quant_vars(
        &outer_vars,
        &outer_premises,
        &outer_head,
        &inner_vars,
        &inner_premises,
        &inner_head,
    );
    assert_ne!(fresh_vars[0].name, "a");
    assert_ne!(
        fresh_vars[0].name, "a1",
        "freshening inner `a` must skip free `a1`"
    );
    let renamed_head = rename_quant_type(&inner_head, &rename);
    assert_eq!(
        renamed_head,
        app("Inner", &[var(&fresh_vars[0].name), var("a1")])
    );
}
