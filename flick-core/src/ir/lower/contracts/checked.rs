//! What verifying the contract of one function came to.

use super::LoweredContract;
use crate::diagnostics::Diagnostic;
use crate::logic::contract::ContractFailure;
use crate::source::Span;
use crate::types::ContractInfo;

/// The contract of a function, with no clause if it declares none. It can be
/// sent to other threads, so modules checked in later parallel levels can
/// assume a verified one without unfolding the body.
#[derive(Debug, Clone)]
pub struct CheckedContract {
    pub module: String,
    pub contract: LoweredContract,
    pub info: ContractInfo,
    /// Whether the kernel accepted a certificate, with the warning about it.
    /// `None` when this run did not verify it: no root selects its module, or
    /// it has no contract.
    pub verdict: Option<Result<Option<Diagnostic>, ContractFailure>>,
}

impl CheckedContract {
    /// What `flick prove` reports of it.
    pub fn diagnostic(&self) -> Option<Diagnostic> {
        match self.verdict.as_ref()? {
            Ok(warning) => warning.clone(),
            Err(failure) => Some(failure.diagnostic(&self.info.name)),
        }
    }

    pub(crate) fn each_span_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        let contract = &mut self.contract;
        f(&mut contract.decl_span);
        f(&mut contract.contract_span);
        contract.unsupported_param.iter_mut().for_each(&mut *f);
        for (clause, span) in contract.requires.iter_mut().chain(&mut contract.ensures) {
            clause.each_span_mut(f);
            f(span);
        }
        match &mut self.verdict {
            None | Some(Ok(None)) => {}
            Some(Ok(Some(warning))) => {
                warning.span.iter_mut().for_each(&mut *f);
                warning.related.iter_mut().for_each(|r| f(&mut r.span));
            }
            Some(Err(failure)) => failure.each_span_mut(f),
        }
    }
}
