//! Certificates of arithmetic as Lean source, for the replays of `just formal-proofs`.

use super::state::EvalMode;
use super::{LeafCert, RangeCert};
use crate::ir::lang_types;
use crate::logic::Def;
use crate::logic::omega::{Linear, Proof, Step};

/// Whether a clause that names `def` keeps its own arithmetic there.
pub(crate) fn is_operator(def: &Def) -> bool {
    EvalMode::Spec.of_def(def, &lang_types()) == EvalMode::Spec
}

pub(crate) fn range(cert: &RangeCert) -> String {
    format!("⟨{}, {}⟩", leaf(&cert.lower), leaf(&cert.upper))
}

pub(crate) fn leaf(leaf: &LeafCert) -> String {
    match leaf {
        LeafCert::Trivial => ".trivial".to_owned(),
        LeafCert::Omega(proof) => format!("(.omega {})", proof_of(proof)),
    }
}

pub(crate) fn proof_of(proof: &Proof) -> String {
    match proof {
        Proof::Absurd(i) => format!("(.absurd {i})"),
        Proof::Derive(steps, rest) => format!("(.derive {} {})", list(steps, step), proof_of(rest)),
        Proof::Split(form, left, right) => format!(
            "(.split {} {} {})",
            linear(form),
            proof_of(left),
            proof_of(right)
        ),
    }
}

fn step(step: &Step) -> String {
    match step {
        Step::Comb(parts) => format!(
            ".comb {}",
            list(parts, |(i, c)| format!("({i}, {})", int(*c)))
        ),
        Step::Tighten(i, d) => format!(".tighten {i} {}", int(*d)),
        Step::Fresh { eq, neg, m, form } => {
            format!(".fresh {eq} {neg} {} {}", int(*m), linear(form))
        }
    }
}

pub(crate) fn linear(f: &Linear) -> String {
    format!(
        "⟨{}, {}⟩",
        terms_of(&f.coeffs),
        int(f.constant).trim_matches(['(', ')'])
    )
}

pub(crate) fn terms_of(terms: &[(usize, i128)]) -> String {
    list(terms, |(x, a)| format!("({x}, {a})"))
}

pub(crate) fn int(n: i128) -> String {
    if n < 0 {
        format!("({n})")
    } else {
        n.to_string()
    }
}

pub(crate) fn list<T>(items: &[T], show: impl Fn(&T) -> String) -> String {
    format!(
        "[{}]",
        items.iter().map(show).collect::<Vec<_>>().join(", ")
    )
}
