//! Certificates of the unchanged project with one part changed.

use super::Project;
use crate::logic::contract::{LeafCert, PathCert, RangeCert};
use crate::logic::omega::Proof;

/// A certificate the kernel refuses, one change away from one it accepts.
pub(super) struct Forgery {
    pub(super) name: &'static str,
    pub(super) why: &'static str,
    pub(super) function: &'static str,
    pub(super) cert: PathCert,
}

/// The first node of the tree that `change` replaces, replaced.
fn change(cert: &PathCert, change: &dyn Fn(&PathCert) -> Option<PathCert>) -> PathCert {
    fn go(
        cert: &PathCert,
        done: &mut bool,
        change: &dyn Fn(&PathCert) -> Option<PathCert>,
    ) -> PathCert {
        if *done {
            return cert.clone();
        }
        if let Some(new) = change(cert) {
            *done = true;
            return new;
        }
        let mut next = |c: &PathCert| Box::new(go(c, done, change));
        match cert {
            PathCert::Range { cert, next: rest } => PathCert::Range {
                cert: cert.clone(),
                next: next(rest),
            },
            PathCert::Call { callee, pre, post } => PathCert::Call {
                callee: callee.clone(),
                pre: next(pre),
                post: next(post),
            },
            PathCert::Branch {
                then_branch,
                else_branch,
            } => PathCert::Branch {
                then_branch: next(then_branch),
                else_branch: next(else_branch),
            },
            PathCert::MatchData { branches } => PathCert::MatchData {
                branches: (branches.iter())
                    .map(|(name, c)| (name.clone(), *next(c)))
                    .collect(),
            },
            PathCert::And(parts) => PathCert::And(parts.iter().map(|c| *next(c)).collect()),
            PathCert::Dead(_) | PathCert::Leaf(_) => cert.clone(),
        }
    }
    let mut done = false;
    let new = go(cert, &mut done, change);
    assert!(done, "nothing to change");
    new
}

pub(super) fn forgeries(shop: &Project) -> Vec<Forgery> {
    let mut all = omitted(shop);
    all.extend(claimed(shop));
    all
}

fn forged(
    shop: &Project,
    name: &'static str,
    why: &'static str,
    function: &'static str,
    f: &dyn Fn(&PathCert) -> Option<PathCert>,
) -> Forgery {
    Forgery {
        name,
        why,
        function,
        cert: change(&shop.cert(function), f),
    }
}

/// A part of the certificate is not there.
fn omitted(shop: &Project) -> Vec<Forgery> {
    vec![
        forged(
            shop,
            "missing_branch",
            "the first `if` has the certificate of one branch",
            "take",
            &|c| match c {
                PathCert::Branch { then_branch, .. } => Some(then_branch.as_ref().clone()),
                _ => None,
            },
        ),
        forged(
            shop,
            "missing_constructor",
            "the last constructor of the first `match` has no certificate",
            "step",
            &|c| match c {
                PathCert::MatchData { branches } => Some(PathCert::MatchData {
                    branches: branches[..branches.len() - 1].to_vec(),
                }),
                _ => None,
            },
        ),
        forged(
            shop,
            "omitted_range",
            "nothing shows that `available - used` is an `Int`",
            "consume",
            &|c| match c {
                PathCert::Range { next, .. } => Some(next.as_ref().clone()),
                _ => None,
            },
        ),
        forged(
            shop,
            "omitted_argument",
            "nothing shows that the clause passes an `Int` to `bounded`",
            "within",
            &|c| match c {
                PathCert::Call { callee, pre, post } => match pre.as_ref() {
                    PathCert::Range { next, .. } => Some(PathCert::Call {
                        callee: callee.clone(),
                        pre: next.clone(),
                        post: post.clone(),
                    }),
                    _ => None,
                },
                _ => None,
            },
        ),
        forged(
            shop,
            "omitted_call",
            "the call of `consume` has no certificate",
            "take",
            &|c| match c {
                PathCert::Call { post, .. } => Some(post.as_ref().clone()),
                _ => None,
            },
        ),
        forged(
            shop,
            "omitted_postcondition",
            "one `ensure` of two has a certificate",
            "step",
            &|c| match c {
                PathCert::And(parts) if parts.len() == 2 => {
                    Some(PathCert::And(parts[..1].to_vec()))
                }
                _ => None,
            },
        ),
    ]
}

/// A part of the certificate claims what is not shown.
fn claimed(shop: &Project) -> Vec<Forgery> {
    vec![
        Forgery {
            name: "method_arithmetic",
            why: "`n + n` of a class method is taken for the clause's own, as in `own_sum`",
            function: "of_method",
            cert: shop.cert("own_sum"),
        },
        forged(
            shop,
            "invented_assumption",
            "a goal is closed by a fact that the path does not have",
            "take",
            &|c| match c {
                PathCert::Leaf(LeafCert::Omega(_)) => {
                    Some(PathCert::Leaf(LeafCert::Omega(Proof::Absurd(1000))))
                }
                _ => None,
            },
        ),
        forged(
            shop,
            "impossible_path",
            "the path to a goal is claimed as impossible",
            "take",
            &|c| match c {
                PathCert::Leaf(proof @ LeafCert::Omega(_)) => Some(PathCert::Dead(proof.clone())),
                _ => None,
            },
        ),
        forged(
            shop,
            "invented_bound",
            "the range of `x + 1` is claimed without the fact that rules the largest `x` out",
            "next",
            &|c| match c {
                PathCert::Range { cert, next } => Some(PathCert::Range {
                    cert: RangeCert {
                        lower: cert.lower.clone(),
                        upper: cert.lower.clone(),
                    },
                    next: next.clone(),
                }),
                _ => None,
            },
        ),
        forged(
            shop,
            "invented_precondition",
            "the `require` of `take` is claimed as evident",
            "step",
            &|c| match c {
                PathCert::Call { callee, post, .. } => Some(PathCert::Call {
                    callee: callee.clone(),
                    pre: Box::new(PathCert::Leaf(LeafCert::Trivial)),
                    post: post.clone(),
                }),
                _ => None,
            },
        ),
        forged(
            shop,
            "other_callee",
            "the call of `consume` is certified as one of `next`",
            "take",
            &|c| match c {
                PathCert::Call { pre, post, .. } => Some(PathCert::Call {
                    callee: "next".to_owned(),
                    pre: pre.clone(),
                    post: post.clone(),
                }),
                _ => None,
            },
        ),
    ]
}
