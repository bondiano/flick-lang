//! Lean certificates of the programs of the generator
//! (`docs/formal/certificates.md`): a program the model accepts, with what
//! the check typed each subterm at (`check::trace`), as a proof of
//! `Typ S [] Facts.none [] ⟦e⟧ (.ex ⟦τ⟧ .pure)` in the core of
//! `formal/Formal/Rules.lean`, which `lake build` checks. A certificate
//! writes the instance of every variable and the arrow of every λ and call;
//! Lean infers the contexts and stages from them, and the tactics of
//! `formal/FormalCert/Tactics.lean` close the side conditions. A form the
//! certificates do not write yet is `Unsupported`, with its reason.

mod bind;
mod cell;
mod field;
mod list;
mod pat;
mod provide;
mod raise;
mod scope;
pub mod sig;
mod sig_lean;
mod spread;
mod term;

use std::fmt::Write;

use self::sig::Sig;
use crate::check::Checker;
use crate::check::trace::Trace;
use crate::generate::Program;
use crate::subst;
use crate::syntax::Term;
use crate::translate::lean::elide::{Env, ty};

/// Why a program has no certificate yet.
pub type Unsupported = String;

/// The certificate of `p`, named `name`, from the trace of its check.
pub fn certificate(
    name: &str,
    p: &Program,
    trace: &Trace,
    sig: &Sig,
) -> Result<String, Unsupported> {
    if subst::any(&p.term, &|term| matches!(term, Term::Overlay(..))) {
        let mut checker = Checker::new(&sig.decls);
        let expanded = spread::elaborate(p, trace, &mut checker)?;
        let reconstructed = checker
            .check_top_traced(&expanded.term, &expanded.scheme)
            .map_err(|error| format!("record spread elaboration: {error:?}"))?;
        return certificate_core(name, &expanded, &reconstructed, sig);
    }
    certificate_core(name, p, trace, sig)
}

fn certificate_core(
    name: &str,
    p: &Program,
    trace: &Trace,
    sig: &Sig,
) -> Result<String, Unsupported> {
    if !p.scheme.overlays.is_empty() {
        return Err("a polymorphic record-overlay premise".into());
    }
    if !p.scheme.vars.is_empty() {
        return Err("a polymorphic program".into());
    }
    let mut cx = term::Cx::new(trace, sig);
    let proof = cx.typing(&p.term, &p.scheme.body, 2)?;
    let tm = term::tm(&p.term, &[], sig)?;
    let t = ty(&p.scheme.body, &Env::default())?;
    let hs = if proof.contains("hS") { "hS" } else { "_" };
    let mut out = String::new();
    let _ = write!(
        out,
        "theorem {name} (S : Sig) ({hs} : GenSig S) :\n    Typ S [] Facts.none [] {tm}\n      (.ex {t} .pure) :=\n  {proof}\n"
    );
    Ok(out)
}
