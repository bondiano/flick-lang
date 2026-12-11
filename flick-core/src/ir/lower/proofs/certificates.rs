//! A proof a module contract asks for, checked again where the contract is
//! used: at the application of a parameterized module and at `pack`. The
//! bundle is replayed against the definitions of the module that declares
//! it, after the proofs before it, so no success is read from an interface.

use super::{Modules, Run, bundles, class_laws, imported_lemmas, prove_each};
use crate::diagnostics::{Diagnostic, codes};
use crate::source::Span;
use crate::types::GoalType;

/// What fails of each proof `uses` names: where a contract asks for it, the
/// module that declares it and its name.
pub fn replay_certificates(uses: &[(Span, String, String)], run: &Run) -> Vec<Diagnostic> {
    (uses.iter())
        .filter_map(|(at, module, proof)| {
            let why = replay(module, proof, run).err()?;
            Some(Diagnostic::error(
                codes::T083,
                format!(
                    "the proof `{proof}` of `{module}` that the contract asks for does not \
                     check again: {why}"
                ),
                *at,
            ))
        })
        .collect()
}

fn replay(module: &str, proof: &str, run: &Run) -> Result<(), String> {
    let (Some(proofs), Some(ir)) = ((run.proven)(module), (run.project)(module)) else {
        return Err("the proofs of its module are not checked in this run".into());
    };
    let found = (proofs.iter()).position(|(_, info)| {
        info.class.is_none() && info.name == proof && matches!(info.goal, GoalType::Lawful(_))
    });
    let Some(at) = found else {
        return Err(format!("`{module}` declares no bundle `{proof}`"));
    };
    let GoalType::Lawful(bundle) = &proofs[at].1.goal else {
        unreachable!("found as a bundle");
    };
    let program = Modules {
        reads: None,
        own: Some(ir),
        project: run.project,
        builtins: (run.builtins)(),
    };
    let mut lemmas = imported_lemmas(&proofs[..=at], run, 1);
    // the proofs before it are its lemmas; their own failures are their
    // module's to report
    let _ = prove_each(
        &proofs[..at],
        &program,
        &mut lemmas,
        None,
        #[cfg(not(target_arch = "wasm32"))]
        None,
        #[cfg(not(target_arch = "wasm32"))]
        None,
    );
    let laws = |m: &str, c: &str| class_laws(run, module, proofs, m, c);
    let failed = bundles::check_bundle(
        &proofs[at],
        bundle,
        &laws,
        &program,
        &lemmas,
        #[cfg(not(target_arch = "wasm32"))]
        None,
        #[cfg(not(target_arch = "wasm32"))]
        None,
    );
    failed.first().map_or(Ok(()), |d| Err(d.message.clone()))
}
