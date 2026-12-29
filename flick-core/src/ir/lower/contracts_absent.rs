//! What a build without the `contracts` capability has of contract
//! verification: nothing. Its only caller is `flick prove`, which such a
//! build does not have either, so no contract is ever verified here.

use super::proofs::Run;
use crate::diagnostics::Diagnostic;
use crate::resolve;
use crate::source::Span;
use crate::types::Typing;

/// A contract with its verdict. A build without the capability that proves
/// contracts checks none, so this type has no values.
#[derive(Debug, Clone)]
pub enum CheckedContract {}

impl CheckedContract {
    pub fn diagnostic(&self) -> Option<Diagnostic> {
        match *self {}
    }

    pub(crate) fn each_span_mut(&mut self, _: &mut dyn FnMut(&mut Span)) {
        match *self {}
    }
}

/// Verifies no contract: this build carries no contract verification.
pub fn check_contracts(
    module: &resolve::Module,
    typing: &Typing,
    run: &Run,
    verify: bool,
) -> Vec<CheckedContract> {
    let _ = (module, typing, run, verify);
    Vec::new()
}
